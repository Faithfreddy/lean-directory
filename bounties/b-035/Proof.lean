import LeanGuard

namespace LeanGuard

theorem encLE_decLE (k : Bytes) : encLE k.length (decLE k) = k := by
  induction k with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, encLE, decLE]
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have h1 : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have h2 : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    rw [h1, h2, ih]
    congr 1
    exact UInt8.toNat_inj.mp (by simp)

theorem decLE_lt (k : Bytes) : decLE k < 256 ^ k.length := by
  induction k with
  | nil => simp [decLE]
  | cons b bs ih =>
    simp only [List.length_cons, decLE, Nat.pow_succ]
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have : 0 < 256 ^ bs.length := Nat.pow_pos (show 0 < 256 by decide)
    omega

theorem takeN_eq_some_iff {w : Nat} {bs k r : Bytes} :
    takeN w bs = some (k, r) ↔ k.length = w ∧ k ++ r = bs := by
  constructor
  · intro h
    unfold takeN at h
    split at h
    · rename_i hle
      injection h with h
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp h
      exact ⟨List.length_take_of_le hle, List.take_append_drop _ _⟩
    · cases h
  · rintro ⟨rfl, rfl⟩
    exact takeN_append k r

theorem readLE_eq_some_iff {w : Nat} {bs r : Bytes} {n : Nat} :
    readLE w bs = some (n, r) ↔ encLE w n ++ r = bs ∧ n < 256 ^ w := by
  constructor
  · intro h
    unfold readLE at h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨⟨k, r'⟩, hk, h2⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp h2
    rw [takeN_eq_some_iff] at hk
    obtain ⟨hlen, happend⟩ := hk
    refine ⟨?_, ?_⟩
    · rw [← hlen, encLE_decLE]; exact happend
    · rw [← hlen]; exact decLE_lt k
  · rintro ⟨rfl, hn⟩
    exact readLE_encLE w n r hn

theorem done_eq_some_iff {α : Type} {a op : α} {r : Bytes} :
    done a r = some op ↔ r = [] ∧ op = a := by
  unfold done
  split
  · rename_i hr
    simp [hr, eq_comm]
  · rename_i hr
    simp [hr, eq_comm]

theorem decodeOptKey_spec {bs r : Bytes} {k : Option Pubkey}
    (h : decodeOptKey bs = some (k, r)) :
    (k = none ∧ bs = 0 :: r) ∨ ∃ key, k = some key ∧ key.length = 32 ∧ bs = 1 :: (key ++ r) := by
  unfold decodeOptKey at h
  split at h
  · rename_i r0
    injection h with h
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp h
    exact Or.inl ⟨rfl, rfl⟩
  · rename_i r0
    rw [Option.map_eq_some_iff] at h
    obtain ⟨⟨key, r'⟩, hk, h2⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp h2
    rw [takeN_eq_some_iff] at hk
    exact Or.inr ⟨key, rfl, hk.1, by rw [← hk.2]⟩
  · cases h

end LeanGuard

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k <;> simp only [decodeOp] at h
  · -- system
    unfold decodeSystem at h
    split at h
    · rename_i r
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨n, r2⟩, hr, hd⟩ := h
      rw [readLE_eq_some_iff] at hr
      rw [done_eq_some_iff] at hd
      obtain ⟨rfl, rfl⟩ := hd
      obtain ⟨henc, hn⟩ := hr
      simp only [List.append_nil] at henc
      subst henc
      refine ⟨rfl, ?_, rfl⟩
      show n < 2 ^ 64
      exact hn
    · cases h
  · -- token
    unfold decodeToken at h
    split at h <;> try
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, readLE_eq_some_iff, done_eq_some_iff] at h
    · obtain ⟨a, r2, ⟨henc, ha⟩, rfl, rfl⟩ := h
      simp only [List.append_nil] at henc; subst henc
      exact ⟨rfl, ha, rfl⟩
    · obtain ⟨a, r2, ⟨henc, ha⟩, d', r3, ⟨henc2, hd'⟩, rfl, rfl⟩ := h
      simp only [List.append_nil] at henc2; subst henc2; subst henc
      exact ⟨rfl, ⟨ha, hd'⟩, by simp [encodeOp]⟩
    · obtain ⟨a, r2, ⟨henc, ha⟩, rfl, rfl⟩ := h
      simp only [List.append_nil] at henc; subst henc
      exact ⟨rfl, ha, rfl⟩
    · obtain ⟨a, r2, ⟨henc, ha⟩, d', r3, ⟨henc2, hd'⟩, rfl, rfl⟩ := h
      simp only [List.append_nil] at henc2; subst henc2; subst henc
      exact ⟨rfl, ⟨ha, hd'⟩, by simp [encodeOp]⟩
    · obtain ⟨t, r2, ⟨henc, ht⟩, k', r3, hk, rfl, rfl⟩ := h
      rcases decodeOptKey_spec hk with ⟨rfl, rfl⟩ | ⟨key, rfl, hlen, rfl⟩
      · subst henc
        refine ⟨rfl, ⟨ht, fun key hk => by cases hk⟩, ?_⟩
        simp [encodeOp]
      · subst henc
        refine ⟨rfl, ⟨ht, fun key' hk => by injection hk with hk; subst hk; exact hlen⟩, ?_⟩
        simp [encodeOp]
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, trivial, rfl⟩
    · obtain ⟨a, r2, ⟨henc, ha⟩, rfl, rfl⟩ := h
      simp only [List.append_nil] at henc; subst henc
      exact ⟨rfl, ha, rfl⟩
    · obtain ⟨a, r2, ⟨henc, ha⟩, d', r3, ⟨henc2, hd'⟩, rfl, rfl⟩ := h
      simp only [List.append_nil] at henc2; subst henc2; subst henc
      exact ⟨rfl, ⟨ha, hd'⟩, by simp [encodeOp]⟩
    · cases h
  · -- computeBudget
    unfold decodeComputeBudget at h
    split at h <;> try
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, readLE_eq_some_iff, done_eq_some_iff] at h
    · obtain ⟨u, r2, ⟨henc, hu⟩, rfl, rfl⟩ := h
      simp only [List.append_nil] at henc; subst henc
      exact ⟨rfl, hu, rfl⟩
    · obtain ⟨p', r2, ⟨henc, hp⟩, rfl, rfl⟩ := h
      simp only [List.append_nil] at henc; subst henc
      exact ⟨rfl, hp, rfl⟩
    · cases h
  · -- escrow
    rw [Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    unfold decodeEsc at he
    split at he <;> try
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, readLE_eq_some_iff, takeN_eq_some_iff,
        done_eq_some_iff] at he
    · obtain ⟨a, r2, ⟨hlen, henc⟩, rfl, rfl⟩ := he
      simp only [List.append_nil] at henc; subst henc
      exact ⟨rfl, hlen, rfl⟩
    · obtain ⟨hh, r2, ⟨hlen, henc⟩, rfl, rfl⟩ := he
      simp only [List.append_nil] at henc; subst henc
      exact ⟨rfl, hlen, rfl⟩
    · obtain ⟨ph, r2, ⟨hlen1, henc1⟩, pay, r3, ⟨hlen2, henc2⟩,
        salt, r4, ⟨hlen3, henc3⟩, n, r5, ⟨henc4, hn⟩,
        proof, r6, ⟨hlen4, henc5⟩, pv, r7, ⟨hlen5, henc6⟩, rfl, rfl⟩ := he
      simp only [List.append_nil] at henc6
      subst henc6; subst henc5; subst henc3; subst henc2; subst henc1
      rw [← hlen4] at hn
      refine ⟨rfl, ⟨hlen1, hlen2, hlen3, hn, hlen5⟩, ?_⟩
      simp [encodeOp, ← henc4, hlen4]
    · injection he with he; subst he
      exact ⟨rfl, trivial, rfl⟩
    · injection he with he; subst he
      exact ⟨rfl, trivial, rfl⟩
    · obtain ⟨kk, r2, ⟨hlen, henc⟩, rfl, rfl⟩ := he
      simp only [List.append_nil] at henc; subst henc
      exact ⟨rfl, hlen, rfl⟩
    · cases he
  · -- ata
    unfold decodeAta at h
    split at h
    · injection h with h; subst h
      exact ⟨rfl, trivial, rfl⟩
    · cases h
  · -- memo
    injection h with h; subst h
    exact ⟨rfl, trivial, rfl⟩
