import Geppetto

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  -- Address arithmetic facts.
  have htNat : target.toNat ≤ 2 ^ 64 - 256 := by
    have h1 := UInt64.le_iff_toNat_le.mp htgt
    have hm : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hrecNat : (recipient + 72).toNat ≤ 2 ^ 64 - 9 := by
    have hrec' : recipient + 72 ≤ 0xFFFFFFFFFFFFFFF7 := hrec
    have h1 := UInt64.le_iff_toNat_le.mp hrec'
    have hm : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have hT : ∀ (c : UInt64) (n : Nat), c.toNat = n → n ≤ 96 →
      (target + c).toNat = target.toNat + n := by
    intro c n hc hn
    rw [UInt64.toNat_add, hc, Nat.mod_eq_of_lt (by omega)]
  have hT40 : (target + 40).toNat = target.toNat + 40 := hT 40 40 rfl (by decide)
  have hT48 : (target + 48).toNat = target.toNat + 48 := hT 48 48 rfl (by decide)
  have hT56 : (target + 56).toNat = target.toNat + 56 := hT 56 56 rfl (by decide)
  have hT64 : (target + 64).toNat = target.toNat + 64 := hT 64 64 rfl (by decide)
  have hT72 : (target + 72).toNat = target.toNat + 72 := hT 72 72 rfl (by decide)
  have hT80 : (target + 80).toNat = target.toNat + 80 := hT 80 80 rfl (by decide)
  have hT88 : (target + 88).toNat = target.toNat + 88 := hT 88 88 rfl (by decide)
  have hb40 : (target + 40).toNat ≤ 2 ^ 64 - 9 := by rw [hT40]; omega
  have hb48 : (target + 48).toNat ≤ 2 ^ 64 - 9 := by rw [hT48]; omega
  have hb56 : (target + 56).toNat ≤ 2 ^ 64 - 9 := by rw [hT56]; omega
  have hb64 : (target + 64).toNat ≤ 2 ^ 64 - 9 := by rw [hT64]; omega
  have hb72 : (target + 72).toNat ≤ 2 ^ 64 - 9 := by rw [hT72]; omega
  have hb80 : (target + 80).toNat ≤ 2 ^ 64 - 9 := by rw [hT80]; omega
  have hb88 : (target + 88).toNat ≤ 2 ^ 64 - 9 := by rw [hT88]; omega
  have hdisjN : (recipient + 72).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + 72).toNat := by
    rcases hdisj with hd | hd
    · left
      have h1 := UInt64.le_iff_toNat_le.mp hd
      have h2 : (recipient + 72 + 8).toNat = (recipient + 72).toNat + 8 := by
        rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      rw [h2, hT40] at h1
      omega
    · right
      have h1 := UInt64.le_iff_toNat_le.mp hd
      have h2 : (target + 88 + 8).toNat = target.toNat + 96 := by
        rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl, hT88,
          Nat.mod_eq_of_lt (by omega)]
      rw [h2] at h1
      omega
  -- Generic read-over-disjoint-write and mem helpers.
  have rd : ∀ (a b : UInt64), a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat →
      a.toNat ≤ 2 ^ 64 - 9 → b.toNat ≤ 2 ^ 64 - 9 →
      ∀ (st : SvmState) (v : UInt64), (st.writeU64 a v).readU64 b = st.readU64 b := by
    intro a b hdis ha hb st v
    apply SvmState.readU64_writeU64_disjoint
    · rcases hdis with h1 | h2
      · left
        apply UInt64.le_iff_toNat_le.mpr
        rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]
        omega
      · right
        apply UInt64.le_iff_toNat_le.mpr
        rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]
        omega
    · apply UInt64.le_iff_toNat_le.mpr
      have hm : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
      omega
    · apply UInt64.le_iff_toNat_le.mpr
      have hm : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
      omega
  have memOut : ∀ (a x : UInt64), a.toNat ≤ 2 ^ 64 - 9 →
      x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat →
      ∀ (st : SvmState) (v : UInt64), (st.writeU64 a v).mem x = st.mem x := by
    intro a x ha hout st v
    apply SvmState.mem_writeU64_outside
    · apply UInt64.le_iff_toNat_le.mpr
      have hm : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
      omega
    · rcases hout with h1 | h2
      · left
        exact UInt64.lt_iff_toNat_lt.mpr h1
      · right
        apply UInt64.le_iff_toNat_le.mpr
        rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]
        omega
  -- Specific disjointness instances.
  have iR72 : ∀ (st : SvmState) (v : UInt64),
      (st.writeU64 (recipient + 72) v).readU64 (target + 72) = st.readU64 (target + 72) :=
    rd _ _ (by rw [hT72]; rcases hdisjN with hd | hd <;> omega) hrecNat hb72
  have i88 : ∀ (st : SvmState) (v : UInt64),
      (st.writeU64 (target + 88) v).readU64 (target + 72) = st.readU64 (target + 72) :=
    rd _ _ (by rw [hT72, hT88]; omega) hb88 hb72
  have i80 : ∀ (st : SvmState) (v : UInt64),
      (st.writeU64 (target + 80) v).readU64 (target + 72) = st.readU64 (target + 72) :=
    rd _ _ (by rw [hT72, hT80]; omega) hb80 hb72
  have i40 : ∀ (st : SvmState) (v : UInt64),
      (st.writeU64 (target + 40) v).readU64 (target + 72) = st.readU64 (target + 72) :=
    rd _ _ (by rw [hT72, hT40]; omega) hb40 hb72
  have i48 : ∀ (st : SvmState) (v : UInt64),
      (st.writeU64 (target + 48) v).readU64 (target + 72) = st.readU64 (target + 72) :=
    rd _ _ (by rw [hT72, hT48]; omega) hb48 hb72
  have i56 : ∀ (st : SvmState) (v : UInt64),
      (st.writeU64 (target + 56) v).readU64 (target + 72) = st.readU64 (target + 72) :=
    rd _ _ (by rw [hT72, hT56]; omega) hb56 hb72
  have i64 : ∀ (st : SvmState) (v : UInt64),
      (st.writeU64 (target + 64) v).readU64 (target + 72) = st.readU64 (target + 72) :=
    rd _ _ (by rw [hT72, hT64]; omega) hb64 hb72
  have j88 : ∀ (st : SvmState) (v : UInt64),
      (st.writeU64 (target + 88) v).readU64 (recipient + 72) = st.readU64 (recipient + 72) :=
    rd _ _ (by rw [hT88]; rcases hdisjN with hd | hd <;> omega) hb88 hrecNat
  have j80 : ∀ (st : SvmState) (v : UInt64),
      (st.writeU64 (target + 80) v).readU64 (recipient + 72) = st.readU64 (recipient + 72) :=
    rd _ _ (by rw [hT80]; rcases hdisjN with hd | hd <;> omega) hb80 hrecNat
  have j40 : ∀ (st : SvmState) (v : UInt64),
      (st.writeU64 (target + 40) v).readU64 (recipient + 72) = st.readU64 (recipient + 72) :=
    rd _ _ (by rw [hT40]; rcases hdisjN with hd | hd <;> omega) hb40 hrecNat
  have j48 : ∀ (st : SvmState) (v : UInt64),
      (st.writeU64 (target + 48) v).readU64 (recipient + 72) = st.readU64 (recipient + 72) :=
    rd _ _ (by rw [hT48]; rcases hdisjN with hd | hd <;> omega) hb48 hrecNat
  have j56 : ∀ (st : SvmState) (v : UInt64),
      (st.writeU64 (target + 56) v).readU64 (recipient + 72) = st.readU64 (recipient + 72) :=
    rd _ _ (by rw [hT56]; rcases hdisjN with hd | hd <;> omega) hb56 hrecNat
  have j64 : ∀ (st : SvmState) (v : UInt64),
      (st.writeU64 (target + 64) v).readU64 (recipient + 72) = st.readU64 (recipient + 72) :=
    rd _ _ (by rw [hT64]; rcases hdisjN with hd | hd <;> omega) hb64 hrecNat
  have k40 : ∀ (st : SvmState) (v : UInt64),
      (st.writeU64 (target + 40) v).readU64 (target + 80) = st.readU64 (target + 80) :=
    rd _ _ (by rw [hT80, hT40]; omega) hb40 hb80
  have k48 : ∀ (st : SvmState) (v : UInt64),
      (st.writeU64 (target + 48) v).readU64 (target + 80) = st.readU64 (target + 80) :=
    rd _ _ (by rw [hT80, hT48]; omega) hb48 hb80
  have k56 : ∀ (st : SvmState) (v : UInt64),
      (st.writeU64 (target + 56) v).readU64 (target + 80) = st.readU64 (target + 80) :=
    rd _ _ (by rw [hT80, hT56]; omega) hb56 hb80
  have k64 : ∀ (st : SvmState) (v : UInt64),
      (st.writeU64 (target + 64) v).readU64 (target + 80) = st.readU64 (target + 80) :=
    rd _ _ (by rw [hT80, hT64]; omega) hb64 hb80
  -- Peel the guards in `close`, following close_requires_writable_and_no_overflow.
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target
      Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨hsw1, -⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient
        Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨hsw2, -⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target)
          (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h; simp [SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h; dsimp only at h
            rcases (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd with
              ⟨-, rfl, -, hsadd⟩
            rw [hsadd] at h
            unfold LeanSVM.AccountView.setLamports LeanSVM.AccountView.dataLen
              LeanSVM.AccountView.dataPtr LeanSVM.AccountView.ownerPtr
              LeanSVM.rawLoadU64 LeanSVM.rawStoreU64 at h
            dsimp only [bind, SolanaM.bind, SolanaM.pure] at h
            have e48 : target + ABI.accOwnerOffset + 8 = target + 48 := by
              have hadd2 : ∀ (a c1 c2 : UInt64), a + c1 + c2 = a + (c1 + c2) :=
                fun a c1 c2 => UInt64.toBitVec_inj.mp
                  (BitVec.add_assoc a.toBitVec c1.toBitVec c2.toBitVec)
              show target + 40 + 8 = target + 48
              rw [hadd2, show (40 + 8 : UInt64) = 48 from by decide]
            have e56 : target + ABI.accOwnerOffset + 16 = target + 56 := by
              have hadd2 : ∀ (a c1 c2 : UInt64), a + c1 + c2 = a + (c1 + c2) :=
                fun a c1 c2 => UInt64.toBitVec_inj.mp
                  (BitVec.add_assoc a.toBitVec c1.toBitVec c2.toBitVec)
              show target + 40 + 16 = target + 56
              rw [hadd2, show (40 + 16 : UInt64) = 56 from by decide]
            have e64 : target + ABI.accOwnerOffset + 24 = target + 64 := by
              have hadd2 : ∀ (a c1 c2 : UInt64), a + c1 + c2 = a + (c1 + c2) :=
                fun a c1 c2 => UInt64.toBitVec_inj.mp
                  (BitVec.add_assoc a.toBitVec c1.toBitVec c2.toBitVec)
              show target + 40 + 24 = target + 64
              rw [hadd2, show (40 + 24 : UInt64) = 64 from by decide]
            have hs' : s' = (((((((s.writeU64 (target + 72) 0).writeU64 (recipient + 72)
                    (s.readU64 (recipient + 72) + s.readU64 (target + 72))).writeU64
                    (target + 88) 0).writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64
                    (target + 48) 0).writeU64 (target + 56) 0).writeU64 (target + 64) 0 ∨
                s' = ((((((s.writeU64 (target + 72) 0).writeU64 (recipient + 72)
                    (s.readU64 (recipient + 72) + s.readU64 (target + 72))).writeU64
                    (target + 80) 0).writeU64 (target + 40) 0).writeU64
                    (target + 48) 0).writeU64 (target + 56) 0).writeU64 (target + 64) 0 := by
              by_cases hd : 8 ≤ ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                    (recipient + ABI.accLamportsOffset)
                    (s.readU64 (recipient + ABI.accLamportsOffset) +
                      s.readU64 (target + ABI.accLamportsOffset))).readU64
                    (target + ABI.accDataLenOffset)
              · left
                simp only [hd, ↓reduceIte] at h
                dsimp only [bind, SolanaM.bind] at h
                cases h
                rw [e48, e56, e64]
              · right
                simp only [hd, ↓reduceIte] at h
                dsimp only [bind, SolanaM.bind] at h
                cases h
                rw [e48, e56, e64]
            have finish : ∀ st : SvmState,
                st.readU64 (target + 72) = 0 →
                st.readU64 (recipient + 72) =
                  s.readU64 (recipient + 72) + s.readU64 (target + 72) →
                st.readU64 (target + 80) = 0 →
                (∀ k : UInt64, k < 32 → st.mem (target + 40 + k) = 0) →
                st.readU64 (target + ABI.accLamportsOffset) = 0 ∧
                st.readU64 (recipient + ABI.accLamportsOffset) =
                  s.readU64 (recipient + ABI.accLamportsOffset) +
                    s.readU64 (target + ABI.accLamportsOffset) ∧
                st.readU64 (target + ABI.accDataLenOffset) = 0 ∧
                ∀ k : UInt64, k < 32 → st.mem (target + ABI.accOwnerOffset + k) = 0 := by
              intro st h1 h2 h3 h4
              exact ⟨h1, h2, h3, h4⟩
            rcases hs' with hs' | hs' <;> rw [hs'] <;> apply finish
            · simp only [i64, i56, i48, i40, i80, i88, iR72]
              exact SvmState.readU64_writeU64_same _ _ _
            · simp only [j64, j56, j48, j40, j80, j88]
              exact SvmState.readU64_writeU64_same _ _ _
            · simp only [k64, k56, k48, k40]
              exact SvmState.readU64_writeU64_same _ _ _
            · intro k hk
              have hkN : k.toNat < 32 := by
                have h1 := UInt64.lt_iff_toNat_lt.mp hk
                have h32 : (32 : UInt64).toNat = 32 := rfl
                omega
              have hx : (target + 40 + k).toNat = target.toNat + 40 + k.toNat := by
                have hadd2 : target + 40 + k = target + (40 + k) :=
                  UInt64.toBitVec_inj.mp (BitVec.add_assoc _ _ _)
                rw [hadd2, UInt64.toNat_add, UInt64.toNat_add,
                  show (40 : UInt64).toNat = 40 from rfl,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                omega
              by_cases hk8 : k.toNat < 8
              · rw [memOut (target + 64) _ hb64 (by rw [hT64, hx]; left; omega),
                  memOut (target + 56) _ hb56 (by rw [hT56, hx]; left; omega),
                  memOut (target + 48) _ hb48 (by rw [hT48, hx]; left; omega)]
                exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
                  (by rw [hT40]; omega) (by rw [hT40, hx]; omega) (by rw [hT40, hx]; omega)
              · by_cases hk16 : k.toNat < 16
                · rw [memOut (target + 64) _ hb64 (by rw [hT64, hx]; left; omega),
                    memOut (target + 56) _ hb56 (by rw [hT56, hx]; left; omega)]
                  exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
                    (by rw [hT48]; omega) (by rw [hT48, hx]; omega) (by rw [hT48, hx]; omega)
                · by_cases hk24 : k.toNat < 24
                  · rw [memOut (target + 64) _ hb64 (by rw [hT64, hx]; left; omega)]
                    exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
                      (by rw [hT56]; omega) (by rw [hT56, hx]; omega) (by rw [hT56, hx]; omega)
                  · exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
                      (by rw [hT64]; omega) (by rw [hT64, hx]; omega) (by rw [hT64, hx]; omega)
            · simp only [i64, i56, i48, i40, i80, iR72]
              exact SvmState.readU64_writeU64_same _ _ _
            · simp only [j64, j56, j48, j40, j80]
              exact SvmState.readU64_writeU64_same _ _ _
            · simp only [k64, k56, k48, k40]
              exact SvmState.readU64_writeU64_same _ _ _
            · intro k hk
              have hkN : k.toNat < 32 := by
                have h1 := UInt64.lt_iff_toNat_lt.mp hk
                have h32 : (32 : UInt64).toNat = 32 := rfl
                omega
              have hx : (target + 40 + k).toNat = target.toNat + 40 + k.toNat := by
                have hadd2 : target + 40 + k = target + (40 + k) :=
                  UInt64.toBitVec_inj.mp (BitVec.add_assoc _ _ _)
                rw [hadd2, UInt64.toNat_add, UInt64.toNat_add,
                  show (40 : UInt64).toNat = 40 from rfl,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                omega
              by_cases hk8 : k.toNat < 8
              · rw [memOut (target + 64) _ hb64 (by rw [hT64, hx]; left; omega),
                  memOut (target + 56) _ hb56 (by rw [hT56, hx]; left; omega),
                  memOut (target + 48) _ hb48 (by rw [hT48, hx]; left; omega)]
                exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
                  (by rw [hT40]; omega) (by rw [hT40, hx]; omega) (by rw [hT40, hx]; omega)
              · by_cases hk16 : k.toNat < 16
                · rw [memOut (target + 64) _ hb64 (by rw [hT64, hx]; left; omega),
                    memOut (target + 56) _ hb56 (by rw [hT56, hx]; left; omega)]
                  exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
                    (by rw [hT48]; omega) (by rw [hT48, hx]; omega) (by rw [hT48, hx]; omega)
                · by_cases hk24 : k.toNat < 24
                  · rw [memOut (target + 64) _ hb64 (by rw [hT64, hx]; left; omega)]
                    exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
                      (by rw [hT56]; omega) (by rw [hT56, hx]; omega) (by rw [hT56, hx]; omega)
                  · exact LeanSVM.CPI.mem_writeU64_zero_inside _ _ _
                      (by rw [hT64]; omega) (by rw [hT64, hx]; omega) (by rw [hT64, hx]; omega)
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h
