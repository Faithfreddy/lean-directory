import LeanBunker.Action

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  have bind_ok : ∀ {α β : Type} (m : SolanaM α) (f : α → SolanaM β)
      (s : SvmState) (b : β) (s' : SvmState),
      SolanaM.bind m f s = .ok b s' →
      ∃ x s1, m s = .ok x s1 ∧ f x s1 = .ok b s' := by
    intro α β m f s b s' h
    unfold SolanaM.bind at h
    cases hm : m s with
    | ok x s1 => exact ⟨x, s1, rfl, by simpa [hm] using h⟩
    | err c s1 => simp [hm] at h
  have require_ok : ∀ (c : Bool) (e : UInt64) (s s' : SvmState),
      SolanaM.require c e s = .ok () s' → c = true ∧ s' = s := by
    intro c e s s' h
    unfold SolanaM.require at h
    split at h
    · simp [SolanaM.pure] at h
      exact ⟨by assumption, h.symm⟩
    · simp [SolanaM.fail] at h
  have pure_ok : ∀ {α : Type} (x y : α) (s s' : SvmState),
      SolanaM.pure x s = .ok y s' → x = y ∧ s' = s := by
    intro α x y s s' h
    simp [SolanaM.pure] at h
    exact ⟨h.1, h.2.symm⟩
  have takeOpt_spec : ∀ (p len off size : UInt64) (s s' : SvmState)
      (x : Bool × UInt64 × UInt64),
      LeanBunker.Action.takeOpt p len off size s = .ok x s' →
      s' = s ∧ ((x = (false, 0, off + 1) ∧ s.readU8 (p + off) = 0) ∨
        (x = (true, off + 1, off + 1 + size) ∧ s.readU8 (p + off) = 1)) := by
    intro p len off size s s' x h
    unfold LeanBunker.Action.takeOpt at h
    obtain ⟨u, s1, hreq, h⟩ := bind_ok _ _ _ _ _ h
    try dsimp only at h
    obtain ⟨-, hs1⟩ := require_ok _ _ _ _ hreq
    rw [hs1] at h
    obtain ⟨flag, s2, hload, h⟩ := bind_ok _ _ _ _ _ h
    try dsimp only at h
    have hflag : flag = s.readU8 (p + off) ∧ s2 = s := by
      have hload' : SvmStep.ok (s.readU8 (p + off)) s = .ok flag s2 := hload
      cases hload'
      exact ⟨rfl, rfl⟩
    obtain ⟨rfl, hs_hflag⟩ := hflag
    rw [hs_hflag] at h
    by_cases hf : s.readU8 (p + off) = 0
    · have hfc : (s.readU8 (p + off) == 0) = true := by simp [hf]
      rw [ite_eq_left hfc] at h
      obtain ⟨rfl, hs'⟩ := pure_ok _ _ _ _ h
      exact ⟨hs', Or.inl ⟨rfl, hf⟩⟩
    · have hf1 : ¬(s.readU8 (p + off) == 0) = true := by simp [hf]
      rw [ite_eq_right hf1] at h
      obtain ⟨u, s3, hreq, h⟩ := bind_ok _ _ _ _ _ h
      try dsimp only at h
      obtain ⟨hc, hs9⟩ := require_ok _ _ _ _ hreq
      rw [hs9] at h
      have hflag1 : s.readU8 (p + off) = 1 := by
        have h1 := (Bool.and_eq_true_iff.mp hc).1
        exact eq_of_beq h1
      obtain ⟨rfl, hs'⟩ := pure_ok _ _ _ _ h
      exact ⟨hs', Or.inr ⟨rfl, hflag1⟩⟩
  unfold LeanBunker.Action.decode at h
  obtain ⟨u, s1, hreq, h⟩ := bind_ok _ _ _ _ _ h
  try dsimp only at h
  obtain ⟨-, hs2⟩ := require_ok _ _ _ _ hreq
  rw [hs2] at h
  obtain ⟨tag, s2, hload, h⟩ := bind_ok _ _ _ _ _ h
  try dsimp only at h
  have htag : tag = s.readU8 (p + 0) ∧ s2 = s := by
    have hload' : SvmStep.ok (s.readU8 (p + 0)) s = .ok tag s2 := hload
    cases hload'
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, hs_htag⟩ := htag
  rw [hs_htag] at h
  by_cases h0 : s.readU8 (p + 0) = 0
  · have hc0 : (s.readU8 (p + 0) == LeanBunker.Action.TAG_WITHDRAW) = true := by rw [beq_iff_eq]; exact h0
    rw [ite_eq_left hc0] at h
    obtain ⟨u, s3, hreq, h⟩ := bind_ok _ _ _ _ _ h
    try dsimp only at h
    obtain ⟨hc, hs101⟩ := require_ok _ _ _ _ hreq
    rw [hs101] at h
    have hlen : len = 73 := eq_of_beq hc
    obtain ⟨lam, s4, hload, h⟩ := bind_ok _ _ _ _ _ h
    try dsimp only at h
    have hlam : lam = s.readU64 (p + 65) ∧ s4 = s := by
      have hload' : SvmStep.ok (s.readU64 (p + 65)) s = .ok lam s4 := hload
      cases hload'
      exact ⟨rfl, rfl⟩
    obtain ⟨rfl, hs_hlam⟩ := hlam
    rw [hs_hlam] at h
    obtain ⟨rfl, -⟩ := pure_ok _ _ _ _ h
    exact Or.inl ⟨h0, hlen⟩
  by_cases h1 : s.readU8 (p + 0) = 1
  · have hc0 : ¬(s.readU8 (p + 0) == LeanBunker.Action.TAG_WITHDRAW) = true := by rw [beq_iff_eq]; exact h0
    have hc1 : (s.readU8 (p + 0) == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER) = true := by rw [beq_iff_eq]; exact h1
    rw [ite_eq_right hc0, ite_eq_left hc1] at h
    obtain ⟨u, s3, hreq, h⟩ := bind_ok _ _ _ _ _ h
    try dsimp only at h
    obtain ⟨hc, hs102⟩ := require_ok _ _ _ _ hreq
    rw [hs102] at h
    have hlen : len = 65 := eq_of_beq hc
    obtain ⟨rfl, -⟩ := pure_ok _ _ _ _ h
    exact Or.inr (Or.inl ⟨h1, hlen⟩)
  by_cases h2 : s.readU8 (p + 0) = 2
  · have hc0 : ¬(s.readU8 (p + 0) == LeanBunker.Action.TAG_WITHDRAW) = true := by rw [beq_iff_eq]; exact h0
    have hc1 : ¬(s.readU8 (p + 0) == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER) = true := by rw [beq_iff_eq]; exact h1
    have hc2 : (s.readU8 (p + 0) == LeanBunker.Action.TAG_SET_LOCKUP) = true := by rw [beq_iff_eq]; exact h2
    rw [ite_eq_right hc0, ite_eq_right hc1, ite_eq_left hc2] at h
    obtain ⟨x1, s3, hx1', h⟩ := bind_ok _ _ _ _ _ h
    try dsimp only at h
    obtain ⟨hsx1, hx1⟩ := takeOpt_spec _ _ _ _ _ _ _ hx1'
    rw [hsx1] at h
    obtain ⟨x2, s4, hx2', h⟩ := bind_ok _ _ _ _ _ h
    try dsimp only at h
    obtain ⟨hsx2, hx2⟩ := takeOpt_spec _ _ _ _ _ _ _ hx2'
    rw [hsx2] at h
    obtain ⟨x3, s5, hx3', h⟩ := bind_ok _ _ _ _ _ h
    try dsimp only at h
    obtain ⟨hsx3, hx3⟩ := takeOpt_spec _ _ _ _ _ _ _ hx3'
    rw [hsx3] at h
    obtain ⟨u, s6, hreq, h⟩ := bind_ok _ _ _ _ _ h
    try dsimp only at h
    obtain ⟨hc, hs103⟩ := require_ok _ _ _ _ hreq
    rw [hs103] at h
    have hlen : x3.2.2 = len := eq_of_beq hc
    rcases hx1 with ⟨rfl, hf1⟩ | ⟨rfl, hf1⟩ <;>
      rcases hx2 with ⟨rfl, hf2⟩ | ⟨rfl, hf2⟩ <;>
      rcases hx3 with ⟨rfl, hf3⟩ | ⟨rfl, hf3⟩ <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
    all_goals obtain ⟨unixTs, s7, hu, h⟩ := bind_ok _ _ _ _ _ h
    all_goals try dsimp only at h
    all_goals obtain ⟨epoch, s8, he, h⟩ := bind_ok _ _ _ _ _ h
    all_goals try dsimp only at h
    all_goals obtain ⟨rfl, -⟩ := pure_ok _ _ _ _ h
    all_goals refine Or.inr (Or.inr (Or.inl ⟨h2, ?_, ?_, ?_, ?_⟩))
    all_goals dsimp only at hf1 hf2 hf3 hlen ⊢
    all_goals simp only [Bool.false_eq_true, ↓reduceIte] at ⊢
    all_goals simp only [UInt64.add_assoc] at hf1 hf2 hf3 ⊢
    all_goals first | exact hf1 | exact hf2 | exact hf3 | (rw [← hlen]; decide)
  by_cases h3 : s.readU8 (p + 0) = 3
  · have hc0 : ¬(s.readU8 (p + 0) == LeanBunker.Action.TAG_WITHDRAW) = true := by rw [beq_iff_eq]; exact h0
    have hc1 : ¬(s.readU8 (p + 0) == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER) = true := by rw [beq_iff_eq]; exact h1
    have hc2 : ¬(s.readU8 (p + 0) == LeanBunker.Action.TAG_SET_LOCKUP) = true := by rw [beq_iff_eq]; exact h2
    have hc3 : (s.readU8 (p + 0) == LeanBunker.Action.TAG_REPLACE_KEY) = true := by rw [beq_iff_eq]; exact h3
    rw [ite_eq_right hc0, ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hc3] at h
    obtain ⟨u, s3, hreq, h⟩ := bind_ok _ _ _ _ _ h
    try dsimp only at h
    obtain ⟨hc, hs104⟩ := require_ok _ _ _ _ hreq
    rw [hs104] at h
    have hlen : len = 899 := eq_of_beq hc
    obtain ⟨idx, s4, hload, h⟩ := bind_ok _ _ _ _ _ h
    try dsimp only at h
    have hidx : idx = s.readU8 (p + 1) ∧ s4 = s := by
      have hload' : SvmStep.ok (s.readU8 (p + 1)) s = .ok idx s4 := hload
      cases hload'
      exact ⟨rfl, rfl⟩
    obtain ⟨rfl, hs_hidx⟩ := hidx
    rw [hs_hidx] at h
    obtain ⟨rfl, -⟩ := pure_ok _ _ _ _ h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, hlen⟩)))
  by_cases h4 : s.readU8 (p + 0) = 4
  · have hc0 : ¬(s.readU8 (p + 0) == LeanBunker.Action.TAG_WITHDRAW) = true := by rw [beq_iff_eq]; exact h0
    have hc1 : ¬(s.readU8 (p + 0) == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER) = true := by rw [beq_iff_eq]; exact h1
    have hc2 : ¬(s.readU8 (p + 0) == LeanBunker.Action.TAG_SET_LOCKUP) = true := by rw [beq_iff_eq]; exact h2
    have hc3 : ¬(s.readU8 (p + 0) == LeanBunker.Action.TAG_REPLACE_KEY) = true := by rw [beq_iff_eq]; exact h3
    have hc4 : (s.readU8 (p + 0) == LeanBunker.Action.TAG_SET_THRESHOLD) = true := by rw [beq_iff_eq]; exact h4
    rw [ite_eq_right hc0, ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, ite_eq_left hc4] at h
    obtain ⟨u, s3, hreq, h⟩ := bind_ok _ _ _ _ _ h
    try dsimp only at h
    obtain ⟨hc, hs105⟩ := require_ok _ _ _ _ hreq
    rw [hs105] at h
    have hlen : len = 2 := eq_of_beq hc
    obtain ⟨thr, s4, hload, h⟩ := bind_ok _ _ _ _ _ h
    try dsimp only at h
    have hthr : thr = s.readU8 (p + 1) ∧ s4 = s := by
      have hload' : SvmStep.ok (s.readU8 (p + 1)) s = .ok thr s4 := hload
      cases hload'
      exact ⟨rfl, rfl⟩
    obtain ⟨rfl, hs_hthr⟩ := hthr
    rw [hs_hthr] at h
    obtain ⟨rfl, -⟩ := pure_ok _ _ _ _ h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, hlen⟩)))
  · have hc0 : ¬(s.readU8 (p + 0) == LeanBunker.Action.TAG_WITHDRAW) = true := by rw [beq_iff_eq]; exact h0
    have hc1 : ¬(s.readU8 (p + 0) == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER) = true := by rw [beq_iff_eq]; exact h1
    have hc2 : ¬(s.readU8 (p + 0) == LeanBunker.Action.TAG_SET_LOCKUP) = true := by rw [beq_iff_eq]; exact h2
    have hc3 : ¬(s.readU8 (p + 0) == LeanBunker.Action.TAG_REPLACE_KEY) = true := by rw [beq_iff_eq]; exact h3
    have hc4 : ¬(s.readU8 (p + 0) == LeanBunker.Action.TAG_SET_THRESHOLD) = true := by rw [beq_iff_eq]; exact h4
    rw [ite_eq_right hc0, ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, ite_eq_right hc4] at h
    simp [SolanaM.fail] at h
