import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

namespace B013Frame

def stepState {α : Type} : SvmStep α → SvmState
  | .ok _ s => s
  | .err _ s => s

/-- A computation frames the byte at `addr` (outside the 72-byte span at `base`)
    on every outcome, and any successful value satisfies `P`. -/
def FrameP {α : Type} (_base addr : UInt64) (P : α → Prop) (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (r : SvmStep α), m s = r →
    (stepState r).readU8 addr = s.readU8 addr ∧ ∀ a s', r = .ok a s' → P a

theorem frame_bind {α β : Type} {base addr : UInt64} {P : α → Prop} {Q : β → Prop}
    {m : SolanaM α} {f : α → SolanaM β}
    (hm : FrameP base addr P m) (hf : ∀ a, P a → FrameP base addr Q (f a)) :
    FrameP base addr Q (m >>= f) := by
  intro s r h
  change SolanaM.bind m f s = r at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err c s1 =>
    rw [hm_eq] at h
    obtain ⟨hframe, _⟩ := hm s (.err c s1) hm_eq
    subst h
    exact ⟨hframe, fun a s' hok => by cases hok⟩
  | ok a s1 =>
    rw [hm_eq] at h
    obtain ⟨hframe, hP⟩ := hm s (.ok a s1) hm_eq
    obtain ⟨hframe2, hQ⟩ := hf a (hP a s1 rfl) s1 r h
    exact ⟨hframe2.trans hframe, hQ⟩

theorem frame_pure {α : Type} {base addr : UInt64} {P : α → Prop} {a : α}
    (ha : P a) : FrameP base addr P (Pure.pure a : SolanaM α) := by
  intro s r h
  cases h
  exact ⟨rfl, fun a' s' hok => by cases hok; exact ha⟩

theorem frame_solanaPure {α : Type} {base addr : UInt64} {P : α → Prop} {a : α}
    (ha : P a) : FrameP base addr P (SolanaM.pure a) := by
  intro s r h
  cases h
  exact ⟨rfl, fun a' s' hok => by cases hok; exact ha⟩

theorem frame_fail {α : Type} {base addr : UInt64} {P : α → Prop} (code : UInt64) :
    FrameP base addr P (SolanaM.fail code : SolanaM α) := by
  intro s r h
  cases h
  exact ⟨rfl, fun a s' hok => by cases hok⟩

theorem frame_require {base addr : UInt64} {P : Unit → Prop} (cond : Bool) (code : UInt64)
    (hP : P ()) : FrameP base addr P (SolanaM.require cond code) := by
  unfold SolanaM.require
  cases cond
  · exact frame_fail code
  · exact frame_solanaPure hP

theorem frame_cond {α : Type} {base addr : UInt64} {P : α → Prop} (b : Bool)
    {t e : SolanaM α} (ht : b = true → FrameP base addr P t)
    (he : b = false → FrameP base addr P e) :
    FrameP base addr P (if b then t else e) := by
  cases b
  · exact he rfl
  · exact ht rfl

theorem frame_ite {α : Type} {base addr : UInt64} {P : α → Prop} (c : Prop) [Decidable c]
    {t e : SolanaM α} (ht : c → FrameP base addr P t) (he : ¬c → FrameP base addr P e) :
    FrameP base addr P (if c then t else e) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact he hc

theorem frame_rawLoadU8 {base addr : UInt64} {P : UInt8 → Prop} (ptr : Ptr)
    (hP : ∀ v, P v) : FrameP base addr P (rawLoadU8 ptr) := by
  intro s r h; cases h
  exact ⟨rfl, fun a s' hok => by cases hok; exact hP _⟩

theorem frame_rawLoadU64 {base addr : UInt64} {P : UInt64 → Prop} (ptr : Ptr)
    (hP : ∀ v, P v) : FrameP base addr P (rawLoadU64 ptr) := by
  intro s r h; cases h
  exact ⟨rfl, fun a s' hok => by cases hok; exact hP _⟩

theorem frame_loadU64 {base addr : UInt64} {P : UInt64 → Prop} (ptr off : UInt64)
    (hP : ∀ v, P v) : FrameP base addr P (loadU64 ptr off) :=
  frame_rawLoadU64 _ hP

theorem frame_pubkeyEq {base addr : UInt64} {P : Bool → Prop} (p1 p2 : Ptr)
    (hP : ∀ v, P v) : FrameP base addr P (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  refine frame_bind (frame_rawLoadU64 _ (fun _ => trivial)) fun _ _ => ?_
  refine frame_bind (frame_rawLoadU64 _ (fun _ => trivial)) fun _ _ => ?_
  refine frame_ite _ (fun _ => frame_pure (hP _)) fun _ => ?_
  refine frame_bind (frame_rawLoadU64 _ (fun _ => trivial)) fun _ _ => ?_
  refine frame_bind (frame_rawLoadU64 _ (fun _ => trivial)) fun _ _ => ?_
  refine frame_ite _ (fun _ => frame_pure (hP _)) fun _ => ?_
  refine frame_bind (frame_rawLoadU64 _ (fun _ => trivial)) fun _ _ => ?_
  refine frame_bind (frame_rawLoadU64 _ (fun _ => trivial)) fun _ _ => ?_
  refine frame_ite _ (fun _ => frame_pure (hP _)) fun _ => ?_
  refine frame_bind (frame_rawLoadU64 _ (fun _ => trivial)) fun _ _ => ?_
  refine frame_bind (frame_rawLoadU64 _ (fun _ => trivial)) fun _ _ => ?_
  exact frame_pure (hP _)

theorem frame_requireKeyEq {base addr : UInt64} {P : Unit → Prop} (p1 p2 : Ptr) (err : UInt64)
    (hP : P ()) : FrameP base addr P (requireKeyEq p1 p2 err) := by
  unfold requireKeyEq
  exact frame_bind (frame_pubkeyEq p1 p2 (fun _ => trivial))
    (fun _ _ => frame_require _ _ hP)

theorem frame_isSigner {base addr : UInt64} {P : Bool → Prop} (acc : AccountView)
    (hP : ∀ v, P v) : FrameP base addr P (AccountView.isSigner acc) :=
  frame_bind (frame_rawLoadU8 _ (fun _ => trivial)) (fun _ _ => frame_pure (hP _))

theorem frame_isWritable {base addr : UInt64} {P : Bool → Prop} (acc : AccountView)
    (hP : ∀ v, P v) : FrameP base addr P (AccountView.isWritable acc) :=
  frame_bind (frame_rawLoadU8 _ (fun _ => trivial)) (fun _ _ => frame_pure (hP _))

theorem frame_requireSigner {base addr : UInt64} {P : Unit → Prop} (acc : AccountView)
    (err : UInt64) (hP : P ()) : FrameP base addr P (AccountView.requireSigner acc err) :=
  frame_bind (frame_isSigner acc (fun _ => trivial)) (fun _ _ => frame_require _ _ hP)

theorem frame_requireWritable {base addr : UInt64} {P : Unit → Prop} (acc : AccountView)
    (err : UInt64) (hP : P ()) : FrameP base addr P (AccountView.requireWritable acc err) :=
  frame_bind (frame_isWritable acc (fun _ => trivial)) (fun _ _ => frame_require _ _ hP)

theorem frame_requireNonDup {base addr : UInt64} {P : Unit → Prop} (acc : AccountView)
    (err : UInt64) (hP : P ()) : FrameP base addr P (AccountView.requireNonDup acc err) :=
  frame_bind (frame_rawLoadU8 _ (fun _ => trivial)) (fun _ _ => frame_require _ _ hP)

theorem frame_dataLen {base addr : UInt64} {P : UInt64 → Prop} (acc : AccountView)
    (hP : ∀ v, P v) : FrameP base addr P (AccountView.dataLen acc) :=
  frame_rawLoadU64 _ hP

theorem frame_readDataU64 {base addr : UInt64} {P : UInt64 → Prop} (acc : AccountView)
    (off : UInt64) (hP : ∀ v, P v) : FrameP base addr P (AccountView.readDataU64 acc off) :=
  frame_rawLoadU64 _ hP

theorem frame_nextCursor {base addr : UInt64} {P : Ptr → Prop} (acc : AccountView)
    (hP : ∀ v, P v) : FrameP base addr P (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  refine frame_bind (frame_rawLoadU8 _ (fun _ => trivial)) fun _ _ => ?_
  refine frame_cond _ (fun _ => ?_) (fun _ => frame_pure (hP _))
  exact frame_bind (frame_rawLoadU64 _ (fun _ => trivial)) (fun _ _ => frame_pure (hP _))

theorem frame_skipAccounts {base addr : UInt64} {P : Ptr → Prop} (cursor : Ptr) (rem : UInt64)
    (hP : ∀ v, P v) : FrameP base addr P (Input.skipAccounts cursor rem) := by
  intro s r h
  suffices ∀ n : Nat, ∀ (rem' : UInt64) (c : Ptr) (s0 : SvmState) (r0 : SvmStep Ptr),
      rem'.toNat = n → Input.skipAccounts c rem' s0 = r0 →
      (stepState r0).readU8 addr = s0.readU8 addr ∧ ∀ a s', r0 = .ok a s' → P a from
    this rem.toNat rem cursor s r rfl h
  intro n
  induction n with
  | zero =>
    intro rem' c s r hr hok
    have hr0 : rem' = 0 := UInt64.toNat_inj.mp hr
    rw [hr0] at hok
    unfold Input.skipAccounts at hok
    simp only [↓reduceDIte, Pure.pure, SolanaM.pure] at hok
    subst hok
    exact ⟨rfl, fun a s' hok' => by cases hok'; exact hP _⟩
  | succ k ih =>
    intro rem' c s r hr hok
    have hne : rem' ≠ 0 := fun h0 => by subst h0; simp at hr
    unfold Input.skipAccounts at hok
    simp only [hne, ↓reduceDIte] at hok
    have hbind : FrameP base addr P
        (AccountView.nextCursor c >>= fun next => Input.skipAccounts next (rem' - 1)) := by
      refine frame_bind (frame_nextCursor c (fun _ => trivial)) fun next _ => ?_
      intro s' r' h'
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hrsub : (rem' - 1).toNat = k := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
      exact ih (rem' - 1) next s' r' hrsub h'
    exact hbind s r hok

theorem frame_parse2 {base addr : UInt64} (input : Ptr) :
    FrameP base addr (fun t => t.1 = Input.firstAccount input) (Input.parse2 input) := by
  unfold Input.parse2
  refine frame_bind (frame_rawLoadU64 _ (fun _ => trivial)) fun _ _ => ?_
  refine frame_bind (frame_require (P := fun _ => True) _ _ trivial) fun _ _ => ?_
  refine frame_bind (frame_nextCursor _ (fun _ => trivial)) fun _ _ => ?_
  refine frame_bind (frame_nextCursor _ (fun _ => trivial)) fun _ _ => ?_
  refine frame_bind (frame_skipAccounts _ _ (fun _ => trivial)) fun _ _ => ?_
  refine frame_bind (frame_rawLoadU64 _ (fun _ => trivial)) fun _ _ => ?_
  exact frame_pure rfl

/-- Writing a `UInt64` inside the 72-byte span preserves the byte outside it. -/
theorem writeU64_frame {base addr : UInt64}
    (fits : base.toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < base.toNat ∨ base.toNat + 72 ≤ addr.toNat)
    {s : SvmState} {off v : UInt64} (hoff : off.toNat + 8 ≤ 72) :
    (s.writeU64 (base + off) v).readU8 addr = s.readU8 addr := by
  have hbase : (base + off).toNat = base.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  unfold SvmState.readU8
  apply mem_writeU64_outside_span
  · rw [hbase]; omega
  · intro h
    unfold inSpan at h
    rw [hbase] at h
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rcases outside <;> omega

theorem frame_writeDataU64 {base addr : UInt64}
    (fits : base.toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < base.toNat ∨ base.toNat + 72 ≤ addr.toNat)
    {quota : AccountView} (hbase : AccountView.dataPtr quota = base)
    {P : Unit → Prop} (off v : UInt64) (hoff : off.toNat + 8 ≤ 72) (hP : P ()) :
    FrameP base addr P (AccountView.writeDataU64 quota off v) := by
  intro s r h
  unfold AccountView.writeDataU64 rawStoreU64 at h
  subst h
  have hptr : quota + (ABI.accDataOffset + off) = base + off := by
    rw [← hbase]
    unfold AccountView.dataPtr
    rw [UInt64.add_assoc]
  rw [hptr]
  exact ⟨writeU64_frame fits outside hoff, fun a s' hok => by cases hok; exact hP⟩

theorem frame_pubkeyCopy {base addr : UInt64}
    (fits : base.toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < base.toNat ∨ base.toNat + 72 ≤ addr.toNat)
    {P : Unit → Prop} (src : Ptr) (hP : P ()) :
    FrameP base addr P (pubkeyCopy (base + 8) src) := by
  have hstore : ∀ (off : UInt64) (w : UInt64), off.toNat + 8 ≤ 72 →
      FrameP base addr (fun _ : Unit => True) (rawStoreU64 (base + off) w) := by
    intro off w hoff s r h
    unfold rawStoreU64 at h
    subst h
    exact ⟨writeU64_frame fits outside hoff, fun a s' hok => trivial⟩
  have h8 : ∀ x : UInt64, base + 8 + x = base + (8 + x) := fun x => UInt64.add_assoc base 8 x
  unfold pubkeyCopy
  refine frame_bind (frame_rawLoadU64 _ (fun _ => trivial)) fun w0 _ => ?_
  refine frame_bind (hstore 8 w0 (by decide)) fun _ _ => ?_
  refine frame_bind (frame_rawLoadU64 _ (fun _ => trivial)) fun w1 _ => ?_
  rw [h8 8]
  refine frame_bind (hstore 16 w1 (by decide)) fun _ _ => ?_
  refine frame_bind (frame_rawLoadU64 _ (fun _ => trivial)) fun w2 _ => ?_
  rw [h8 16]
  refine frame_bind (hstore 24 w2 (by decide)) fun _ _ => ?_
  refine frame_bind (frame_rawLoadU64 _ (fun _ => trivial)) fun w3 _ => ?_
  rw [h8 24]
  refine frame_bind (hstore 32 w3 (by decide)) fun _ _ => ?_
  exact frame_pure hP

theorem frame_initializeQuota {base addr : UInt64}
    (fits : base.toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < base.toNat ∨ base.toNat + 72 ≤ addr.toNat)
    {quota authority : AccountView} (hbase : AccountView.dataPtr quota = base)
    (budget perRequest : UInt64) :
    FrameP base addr (fun _ => True)
      (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  refine frame_bind (frame_requireSigner (P := fun _ => True) quota _ trivial) fun _ _ => ?_
  refine frame_bind (frame_readDataU64 quota 0 (fun _ => trivial)) fun _ _ => ?_
  refine frame_bind (frame_require (P := fun _ => True) _ _ trivial) fun _ _ => ?_
  refine frame_bind (frame_require (P := fun _ => True) _ _ trivial) fun _ _ => ?_
  have hcopy : pubkeyCopy (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset)
        (AccountView.keyPtr authority) = pubkeyCopy (base + 8) (AccountView.keyPtr authority) := by
    rw [hbase]
  rw [hcopy]
  refine frame_bind (frame_pubkeyCopy (P := fun _ => True) fits outside _ trivial) fun _ _ => ?_
  refine frame_bind (frame_writeDataU64 (P := fun _ => True) fits outside hbase _ _ (by decide) trivial) fun _ _ => ?_
  refine frame_bind (frame_writeDataU64 (P := fun _ => True) fits outside hbase _ _ (by decide) trivial) fun _ _ => ?_
  refine frame_bind (frame_writeDataU64 (P := fun _ => True) fits outside hbase _ _ (by decide) trivial) fun _ _ => ?_
  refine frame_bind (frame_writeDataU64 (P := fun _ => True) fits outside hbase _ _ (by decide) trivial) fun _ _ => ?_
  exact frame_writeDataU64 (P := fun _ => True) fits outside hbase _ _ (by decide) trivial

theorem frame_reserve {base addr : UInt64} (budget perRequest reserved expected sequence amount : UInt64) :
    FrameP base addr (fun _ => True)
      (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  unfold Foundra.SpendQuota.reserve
  refine frame_ite _ (fun _ => frame_fail _) fun _ => ?_
  refine frame_ite _ (fun _ => frame_fail _) fun _ => ?_
  refine frame_ite _ (fun _ => frame_fail _) fun _ => ?_
  refine frame_ite _ (fun _ => frame_fail _) fun _ => ?_
  exact frame_solanaPure trivial

theorem frame_reserveQuota {base addr : UInt64}
    (fits : base.toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < base.toNat ∨ base.toNat + 72 ≤ addr.toNat)
    {quota authority : AccountView} (hbase : AccountView.dataPtr quota = base)
    (sequence amount : UInt64) :
    FrameP base addr (fun _ => True)
      (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  refine frame_bind (frame_readDataU64 quota 0 (fun _ => trivial)) fun _ _ => ?_
  refine frame_bind (frame_require (P := fun _ => True) _ _ trivial) fun _ _ => ?_
  refine frame_bind (frame_requireKeyEq (P := fun _ => True) _ _ _ trivial) fun _ _ => ?_
  refine frame_bind (frame_readDataU64 quota _ (fun _ => trivial)) fun _ _ => ?_
  refine frame_bind (frame_readDataU64 quota _ (fun _ => trivial)) fun _ _ => ?_
  refine frame_bind (frame_readDataU64 quota _ (fun _ => trivial)) fun _ _ => ?_
  refine frame_bind (frame_readDataU64 quota _ (fun _ => trivial)) fun _ _ => ?_
  refine frame_bind (frame_reserve _ _ _ _ _ _) fun _ _ => ?_
  refine frame_bind (frame_writeDataU64 (P := fun _ => True) fits outside hbase _ _ (by decide) trivial) fun _ _ => ?_
  exact frame_writeDataU64 (P := fun _ => True) fits outside hbase _ _ (by decide) trivial

end B013Frame

open B013Frame

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  generalize hbase_def : AccountView.dataPtr (Input.firstAccount input) = base
  rw [hbase_def] at fits outside
  have hframe : FrameP base addr (fun _ => True) (entrypoint input) := by
    unfold entrypoint
    refine frame_bind (frame_rawLoadU64 _ (fun _ => trivial)) fun _ _ => ?_
    refine frame_bind (frame_require (P := fun _ => True) _ _ trivial) fun _ _ => ?_
    refine frame_bind (frame_parse2 input) fun t ht => ?_
    obtain ⟨quota, authority, ix, programId⟩ := t
    have hquota : quota = Input.firstAccount input := ht
    have hbase : AccountView.dataPtr quota = base := by rw [hquota]; exact hbase_def
    refine frame_bind (frame_require (P := fun _ => True) _ _ trivial) fun _ _ => ?_
    refine frame_bind (frame_requireNonDup (P := fun _ => True) quota _ trivial) fun _ _ => ?_
    refine frame_bind (frame_requireNonDup (P := fun _ => True) authority _ trivial) fun _ _ => ?_
    refine frame_bind (frame_requireWritable (P := fun _ => True) quota _ trivial) fun _ _ => ?_
    refine frame_bind (frame_requireSigner (P := fun _ => True) authority _ trivial) fun _ _ => ?_
    refine frame_bind (frame_requireKeyEq (P := fun _ => True) _ _ _ trivial) fun _ _ => ?_
    refine frame_bind (frame_dataLen quota (fun _ => trivial)) fun _ _ => ?_
    refine frame_bind (frame_require (P := fun _ => True) _ _ trivial) fun _ _ => ?_
    refine frame_bind (frame_loadU64 _ _ (fun _ => trivial)) fun operation _ => ?_
    refine frame_bind (frame_loadU64 _ _ (fun _ => trivial)) fun first _ => ?_
    refine frame_bind (frame_loadU64 _ _ (fun _ => trivial)) fun second _ => ?_
    refine frame_ite _ (fun _ => frame_initializeQuota fits outside hbase first second) fun _ => ?_
    refine frame_ite _ (fun _ => frame_reserveQuota fits outside hbase first second) fun _ => ?_
    exact frame_fail _
  have h := (hframe state (entrypoint input state) rfl).1
  unfold SolanaM.runEntry at accepted
  cases he : entrypoint input state with
  | ok u s' =>
    rw [he] at accepted h
    have : s' = result := congrArg Prod.snd accepted
    rw [← this]
    exact h
  | err code s' =>
    rw [he] at accepted h
    have : s' = result := congrArg Prod.snd accepted
    rw [← this]
    exact h
