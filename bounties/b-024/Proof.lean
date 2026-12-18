import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  obtain ⟨addr, haddr⟩ : ∃ a, effectiveAddr (s.regs.get dst) off = a := ⟨_, rfl⟩
  obtain ⟨val, hval⟩ : ∃ v, s.regs.get src % 2 ^ (w.bytes * 8) = v := ⟨_, rfl⟩
  rw [haddr] at writable sameAddr
  rw [hval]
  have hrange : s.regions.containsRange addr w.bytes = true := by
    rw [RegionTable.containsWritable, List.any_eq_true] at writable
    rw [RegionTable.containsRange, List.any_eq_true]
    obtain ⟨r, hr, hpr⟩ := writable
    refine ⟨r, hr, ?_⟩
    simp only [Bool.and_eq_true] at hpr ⊢
    exact ⟨hpr.1.1, hpr.2⟩
  have hstore : step (.stx w dst off src) s =
      { s with mem := writeByWidth s.mem addr val w, pc := s.pc + 1 } := by
    unfold step
    dsimp only
    rw [haddr, writable]
    rw [if_pos rfl]
    rw [hval]
  have hload : step (.ldx w dst' src' off') (step (.stx w dst off src) s) =
      { s with regs := s.regs.set dst' (readByWidth (writeByWidth s.mem addr val w) addr w),
               mem := writeByWidth s.mem addr val w, pc := s.pc + 1 + 1 } := by
    rw [hstore]
    unfold step
    dsimp only
    rw [sameAddr, hrange]
    rw [if_pos rfl]
  rw [hload]
  show (s.regs.set dst' (readByWidth (writeByWidth s.mem addr val w) addr w)).get dst' = val
  rw [RegFile.get_set_self _ _ _ notFp]
  cases w <;> simp only [Width.bytes, readByWidth, writeByWidth] at hval ⊢
  · rw [← hval]
    exact readU8_writeU8_same s.mem addr _ (Nat.mod_lt _ (by decide))
  · rw [← hval]
    unfold readU16
    rw [writeU16_read_at_0, writeU16_read_at_1]
    omega
  · rw [← hval]
    exact readU32_writeU32_same s.mem addr _ (Nat.mod_lt _ (by decide))
  · rw [← hval]
    exact readU64_writeU64_same s.mem addr _ (Nat.mod_lt _ (by decide))
