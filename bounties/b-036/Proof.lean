import AmmMath.TickMath
open AmmMath.TickMath

namespace B036

def prodW (a : Nat) : List (Nat × Nat) → Nat
  | [] => 1
  | (i, c) :: rest => (if a.testBit i then c else Q64) * prodW a rest

theorem prodW_append (a : Nat) (l₁ l₂ : List (Nat × Nat)) :
    prodW a (l₁ ++ l₂) = prodW a l₁ * prodW a l₂ := by
  induction l₁ with
  | nil => simp [prodW]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [List.cons_append, prodW, ih, Nat.mul_assoc]

theorem prodW_congr {a a' : Nat} (l : List (Nat × Nat))
    (h : ∀ p ∈ l, a.testBit p.1 = a'.testBit p.1) :
    prodW a l = prodW a' l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hi : a.testBit i = a'.testBit i := h (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, a.testBit q.1 = a'.testBit q.1 :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [prodW, hi, ih hrest]

theorem prodW_ge (a : Nat) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, p.2 ≤ Q64) :
    (l.map Prod.snd).prod ≤ prodW a l := by
  induction l with
  | nil => simp [prodW]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.prod_cons, prodW]
    apply Nat.mul_le_mul _ (ih hrest)
    split
    · exact Nat.le_refl _
    · exact hc

theorem prodW_le_pow (a : Nat) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, p.2 ≤ Q64) :
    prodW a l ≤ Q64 ^ l.length := by
  induction l with
  | nil => simp [prodW]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [prodW, List.length_cons, Nat.pow_succ]
    have h1 : (if a.testBit i then c else Q64) ≤ Q64 := by
      split
      · exact hc
      · exact Nat.le_refl _
    calc (if a.testBit i then c else Q64) * prodW a rest
        ≤ Q64 * Q64 ^ rest.length := Nat.mul_le_mul h1 (ih hrest)
      _ = Q64 ^ rest.length * Q64 := Nat.mul_comm _ _

theorem applyBits_upper (a : Nat) (l : List (Nat × Nat)) (r : Nat) :
    applyBits a l r * Q64 ^ l.length ≤ r * prodW a l := by
  induction l generalizing r with
  | nil => simp [applyBits, prodW]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [applyBits, prodW, List.length_cons, Nat.pow_succ]
    split
    · -- apply factor
      have h1 := ih (r := mulShift r c)
      have h2 : Q64 * mulShift r c ≤ r * c := by
        unfold mulShift
        calc Q64 * (r * c / Q64) = (r * c / Q64) * Q64 := Nat.mul_comm _ _
          _ ≤ r * c := Nat.div_mul_le_self _ _
      calc applyBits a rest (mulShift r c) * (Q64 ^ rest.length * Q64)
          = (applyBits a rest (mulShift r c) * Q64 ^ rest.length) * Q64 := by ac_rfl
        _ ≤ (mulShift r c * prodW a rest) * Q64 := Nat.mul_le_mul_right _ h1
        _ = (Q64 * mulShift r c) * prodW a rest := by ac_rfl
        _ ≤ (r * c) * prodW a rest := Nat.mul_le_mul_right _ h2
        _ = r * (c * prodW a rest) := by ac_rfl
    · have h1 := ih (r := r)
      calc applyBits a rest r * (Q64 ^ rest.length * Q64)
          = (applyBits a rest r * Q64 ^ rest.length) * Q64 := by ac_rfl
        _ ≤ (r * prodW a rest) * Q64 := Nat.mul_le_mul_right _ h1
        _ = r * (Q64 * prodW a rest) := by ac_rfl

theorem expand_succ (x n q : Nat) :
    (x + (n + 1)) * (q * Q64) = ((x + n) * q) * Q64 + q * Q64 := by
  have e : x + (n + 1) = (x + n) + 1 := by omega
  rw [e, Nat.add_mul, Nat.one_mul]
  congr 1
  ac_rfl

theorem applyBits_lower (a : Nat) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, p.2 ≤ Q64) (r : Nat) :
    r * prodW a l ≤ (applyBits a l r + l.length) * Q64 ^ l.length := by
  induction l generalizing r with
  | nil => simp [applyBits, prodW]
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyBits, prodW, List.length_cons, Nat.pow_succ]
    split
    · have h1 := ih hrest (r := mulShift r c)
      have hprod : prodW a rest ≤ Q64 ^ rest.length := prodW_le_pow a rest hrest
      have hmod : (r * c) % Q64 * prodW a rest ≤ Q64 ^ rest.length * Q64 := by
        calc (r * c) % Q64 * prodW a rest
            ≤ Q64 * Q64 ^ rest.length := by
              apply Nat.mul_le_mul _ hprod
              exact Nat.le_of_lt (Nat.mod_lt _ (by unfold Q64; omega))
          _ = Q64 ^ rest.length * Q64 := Nat.mul_comm _ _
      have hdecomp : r * (c * prodW a rest)
          = (Q64 * mulShift r c) * prodW a rest + (r * c) % Q64 * prodW a rest := by
        unfold mulShift
        have h := Nat.div_add_mod (r * c) Q64
        calc r * (c * prodW a rest) = (r * c) * prodW a rest := by ac_rfl
          _ = (Q64 * (r * c / Q64) + (r * c) % Q64) * prodW a rest := by rw [h]
          _ = (Q64 * (r * c / Q64)) * prodW a rest + (r * c) % Q64 * prodW a rest := by
              rw [Nat.add_mul]
      have h2 : (Q64 * mulShift r c) * prodW a rest
          ≤ ((applyBits a rest (mulShift r c) + rest.length) * Q64 ^ rest.length) * Q64 := by
        calc (Q64 * mulShift r c) * prodW a rest
            = Q64 * (mulShift r c * prodW a rest) := by ac_rfl
          _ ≤ Q64 * ((applyBits a rest (mulShift r c) + rest.length) * Q64 ^ rest.length) :=
              Nat.mul_le_mul_left _ h1
          _ = ((applyBits a rest (mulShift r c) + rest.length) * Q64 ^ rest.length) * Q64 :=
              Nat.mul_comm _ _
      have h3 := expand_succ (applyBits a rest (mulShift r c)) rest.length (Q64 ^ rest.length)
      rw [hdecomp, h3]
      exact Nat.add_le_add h2 hmod
    · have h1 := ih hrest (r := r)
      have h3 := expand_succ (applyBits a rest r) rest.length (Q64 ^ rest.length)
      rw [h3]
      calc r * (Q64 * prodW a rest)
          = (r * prodW a rest) * Q64 := by ac_rfl
        _ ≤ ((applyBits a rest r + rest.length) * Q64 ^ rest.length) * Q64 :=
            Nat.mul_le_mul_right _ h1
        _ ≤ ((applyBits a rest r + rest.length) * Q64 ^ rest.length) * Q64
            + Q64 ^ rest.length * Q64 := Nat.le_add_right _ _

end B036

namespace B036
def ALLF : List (Nat × Nat) := (0, BIT0_FACTOR) :: FACTORS

end B036

namespace B036

theorem ratio_upper (a : Nat) :
    ratioAtAbsTick a * Q64 ^ 18 ≤ prodW a ALLF := by
  have h := applyBits_upper a FACTORS (if a.testBit 0 then BIT0_FACTOR else Q64)
  have hlen : FACTORS.length = 18 := rfl
  rw [hlen] at h
  unfold ratioAtAbsTick ALLF prodW
  exact h

theorem ratio_lower (a : Nat) :
    prodW a ALLF ≤ (ratioAtAbsTick a + 18) * Q64 ^ 18 := by
  have h := applyBits_lower a FACTORS (by decide)
    (if a.testBit 0 then BIT0_FACTOR else Q64)
  have hlen : FACTORS.length = 18 := rfl
  rw [hlen] at h
  unfold ratioAtAbsTick ALLF prodW
  exact h

theorem exists_trailing : ∀ (n a : Nat), a + 1 < 2 ^ n →
    ∃ k, k < n ∧ (∀ i, i < k → a.testBit i = true) ∧ a.testBit k = false ∧
      (∀ i, i < k → (a + 1).testBit i = false) ∧ (a + 1).testBit k = true ∧
      (∀ i, k < i → (a + 1).testBit i = a.testBit i) := by
  intro n
  induction n with
  | zero =>
    intro a ha
    have : (2:Nat) ^ 0 = 1 := rfl
    omega
  | succ n ih =>
    intro a ha
    by_cases heven : a % 2 = 0
    · refine ⟨0, by omega, fun i hi => by omega, ?_, fun i hi => by omega, ?_, ?_⟩
      · simp [Nat.testBit_zero, heven]
      · have : (a + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, this]
      · intro i hi
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [Nat.testBit_succ, Nat.testBit_succ]
        have e : (a + 1) / 2 = a / 2 := by omega
        rw [e]
    · have hodd : a % 2 = 1 := by omega
      obtain ⟨k', hk'n, hlt, hbitk, hlt1, hbitk1, hgt⟩ := ih (a / 2) (by
        have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
        have ha2 : a + 1 < 2 ^ n * 2 := hpow ▸ ha
        omega)
      refine ⟨k' + 1, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rcases i with _ | j
        · simp [Nat.testBit_zero, hodd]
        · rw [Nat.testBit_succ]
          exact hlt j (by omega)
      · rw [Nat.testBit_succ]
        exact hbitk
      · intro i hi
        rcases i with _ | j
        · have : (a + 1) % 2 = 0 := by omega
          simp [Nat.testBit_zero, this]
        · rw [Nat.testBit_succ]
          have e : (a + 1) / 2 = a / 2 + 1 := by omega
          rw [e]
          exact hlt1 j (by omega)
      · rw [Nat.testBit_succ]
        have e : (a + 1) / 2 = a / 2 + 1 := by omega
        rw [e]
        exact hbitk1
      · intro i hi
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [Nat.testBit_succ, Nat.testBit_succ]
        have e : (a + 1) / 2 = a / 2 + 1 := by omega
        rw [e]
        exact hgt j (by omega)

theorem ratio_strict (a : Nat) (ha : a < 443636) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  obtain ⟨k, hk, hlt, hbitk, hlt1, hbitk1, hgt⟩ :=
    exists_trailing 19 a (by have : (2:Nat) ^ 19 = 524288 := rfl; omega)
  have hkey : prodW (a + 1) ALLF + 19 * Q64 ^ 18 ≤ prodW a ALLF := by
    have hsplit := List.take_append_drop (k + 1) ALLF
    have hW : prodW a ALLF
        = prodW a (ALLF.take (k + 1)) * prodW a (ALLF.drop (k + 1)) := by
      calc prodW a ALLF = prodW a (ALLF.take (k + 1) ++ ALLF.drop (k + 1)) := by
              rw [hsplit]
        _ = prodW a (ALLF.take (k + 1)) * prodW a (ALLF.drop (k + 1)) :=
              prodW_append a _ _
    have hW1 : prodW (a + 1) ALLF
        = prodW (a + 1) (ALLF.take (k + 1)) * prodW (a + 1) (ALLF.drop (k + 1)) := by
      calc prodW (a + 1) ALLF
            = prodW (a + 1) (ALLF.take (k + 1) ++ ALLF.drop (k + 1)) := by
              rw [hsplit]
        _ = prodW (a + 1) (ALLF.take (k + 1)) * prodW (a + 1) (ALLF.drop (k + 1)) :=
              prodW_append (a + 1) _ _
    obtain ⟨A, hA⟩ : ∃ A, A = prodW a (ALLF.take (k + 1)) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = prodW (a + 1) (ALLF.take (k + 1)) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = prodW a (ALLF.drop (k + 1)) := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S, S = ((ALLF.drop (k + 1)).map Prod.snd).prod := ⟨_, rfl⟩
    rw [← hA, ← hH] at hW
    rw [← hB] at hW1
    have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
        k = 16 ∨ k = 17 ∨ k = 18 := by omega
    rcases hkcases with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk |
      hk | hk | hk | hk | hk | hk | hk | hk | hk <;>
    · rw [hk] at hlt hbitk hlt1 hbitk1 hgt hA hB hH hS
      have hsuffix : prodW (a + 1) (ALLF.drop (k + 1)) = H := by
        have hcong : prodW (a + 1) (ALLF.drop (k + 1))
            = prodW a (ALLF.drop (k + 1)) := by
          apply prodW_congr
          intro p hp
          have hpgt : k < p.1 := by
            have hmem : p.1 ∈ (ALLF.drop (k + 1)).map Prod.fst :=
              List.mem_map_of_mem hp
            rw [hk] at hmem
            simp [ALLF, FACTORS] at hmem <;> omega
          exact hgt p.1 (by omega)
        rw [hk] at hcong
        rw [hH, hk]
        exact hcong
      have hSle : S ≤ H := by
        rw [hS, hH]
        exact prodW_ge a _ (by decide)
      have hmargin : 19 * Q64 ^ 18 ≤ (A - B) * S := by
        rw [hA, hB, hS]
        simp only [ALLF, FACTORS, prodW, hlt, hbitk, hlt1, hbitk1,
          List.take_succ_cons, List.take_zero, List.drop_succ_cons, ite_true, ite_false]
        simp [hlt, hlt1, hbitk, hbitk1] <;> decide
      have hBA : B ≤ A := by
        rw [hA, hB]
        simp only [ALLF, FACTORS, prodW, hlt, hbitk, hlt1, hbitk1,
          List.take_succ_cons, List.take_zero, List.drop_succ_cons, ite_true, ite_false]
        simp [hlt, hlt1, hbitk, hbitk1] <;> decide
      have hdiff : (A - B) * H = A * H - B * H := Nat.sub_mul _ _ _
      have hge : (A - B) * S ≤ (A - B) * H := Nat.mul_le_mul_left _ hSle
      have hle2 : B * H ≤ A * H := Nat.mul_le_mul_right _ hBA
      rw [hW, hW1, hsuffix]
      omega
  have hup := ratio_upper (a + 1)
  have hlo := ratio_lower a
  by_cases hcon : ratioAtAbsTick (a + 1) < ratioAtAbsTick a
  · exact hcon
  · exfalso
    have hcon : ratioAtAbsTick a ≤ ratioAtAbsTick (a + 1) := by omega
    have hmul : ratioAtAbsTick a * Q64 ^ 18 ≤ ratioAtAbsTick (a + 1) * Q64 ^ 18 :=
      Nat.mul_le_mul_right _ hcon
    have hexp : (ratioAtAbsTick a + 18) * Q64 ^ 18
        = ratioAtAbsTick a * Q64 ^ 18 + 18 * Q64 ^ 18 := by
      rw [Nat.add_mul]
    have hQpos : 0 < Q64 ^ 18 := by decide
    omega

end B036

namespace B036

theorem div_strict {U r r' : Nat} (hr' : r' < r) (hr'pos : 0 < r')
    (hprod : r' * r ≤ U) :
    U / r < U / r' := by
  obtain ⟨d, rfl⟩ : ∃ d, r = r' + d + 1 := ⟨r - r' - 1, by omega⟩
  rw [Nat.lt_div_iff_mul_lt hr'pos]
  have h1 : (U / (r' + d + 1)) * (r' + d + 1) ≤ U := Nat.div_mul_le_self U _
  have hle : r' ≤ U / (r' + d + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    exact hprod
  have h3 : (U / (r' + d + 1)) * (r' + d + 1)
      = (U / (r' + d + 1)) * r' + (U / (r' + d + 1)) * (d + 1) := by
    have e : r' + d + 1 = r' + (d + 1) := by omega
    rw [e, Nat.mul_add]
  have h4 : r' ≤ (U / (r' + d + 1)) * (d + 1) := by
    calc r' ≤ U / (r' + d + 1) := hle
      _ = (U / (r' + d + 1)) * 1 := (Nat.mul_one _).symm
      _ ≤ (U / (r' + d + 1)) * (d + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem ratio_pos (a : Nat) : 0 < ratioAtAbsTick a := by
  have h := (sqrt_price_at_tick_well_defined (a : Int)).1
  simpa using h

theorem ratio_le_Q64 (a : Nat) : ratioAtAbsTick a ≤ Q64 := by
  have h := (sqrt_price_at_tick_well_defined (a : Int)).2.1
  simpa using h

theorem ratio_le_one : ∀ a : Nat, 1 ≤ a → a ≤ 443636 →
    ratioAtAbsTick a ≤ ratioAtAbsTick 1 := by
  intro a
  induction a with
  | zero => intro h1 _; omega
  | succ a ih =>
    intro h1 h2
    by_cases ha : a = 0
    · subst ha
      exact Nat.le_refl _
    · have hlt : ratioAtAbsTick (a + 1) < ratioAtAbsTick a :=
        ratio_strict a (by omega)
      have hle : ratioAtAbsTick a ≤ ratioAtAbsTick 1 := ih (by omega) (by omega)
      omega

theorem step_strict (t : Int) (hlo : MIN_TICK ≤ t) (hhi : t < MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick (t + 1) := by
  unfold MIN_TICK at hlo
  unfold MAX_TICK at hhi
  by_cases ht : t < -1
  · have e1 : sqrtPriceAtTick t = ratioAtAbsTick t.natAbs := by
      unfold sqrtPriceAtTick
      rw [ite_eq_right (by omega)]
    have e2 : sqrtPriceAtTick (t + 1) = ratioAtAbsTick (t + 1).natAbs := by
      unfold sqrtPriceAtTick
      rw [ite_eq_right (by omega)]
    have e3 : t.natAbs = (t + 1).natAbs + 1 := by omega
    have hlt : (t + 1).natAbs < 443636 := by omega
    rw [e1, e2, e3]
    exact ratio_strict _ hlt
  · by_cases ht2 : t = -1
    · subst ht2
      have e1 : sqrtPriceAtTick (-1 : Int) = ratioAtAbsTick 1 := by
        unfold sqrtPriceAtTick
        rw [ite_eq_right (by omega)]
        rfl
      have e2 : sqrtPriceAtTick ((-1 : Int) + 1) = ratioAtAbsTick 0 := by
        unfold sqrtPriceAtTick
        rw [ite_eq_right (by omega)]
        rfl
      rw [e1, e2]
      have h := ratio_strict 0 (by omega)
      simpa using h
    · by_cases ht3 : t = 0
      · subst ht3
        decide
      · -- t ≥ 1
        have ht1 : 1 ≤ t := by omega
        have e1 : sqrtPriceAtTick t = U128_MAX / ratioAtAbsTick t.natAbs := by
          unfold sqrtPriceAtTick
          rw [ite_eq_left (by omega)]
        have e2 : sqrtPriceAtTick (t + 1)
            = U128_MAX / ratioAtAbsTick (t.natAbs + 1) := by
          unfold sqrtPriceAtTick
          rw [ite_eq_left (by omega)]
          congr 2
          omega
        rw [e1, e2]
        have hrlt : ratioAtAbsTick t.natAbs < Q64 := by
          have h1 : ratioAtAbsTick t.natAbs ≤ ratioAtAbsTick 1 :=
            ratio_le_one t.natAbs (by omega) (by omega)
          have h2 : ratioAtAbsTick 1 < Q64 := by decide
          omega
        have hr'lt : ratioAtAbsTick (t.natAbs + 1) < Q64 := by
          have h := ratio_strict t.natAbs (by omega)
          omega
        apply div_strict (ratio_strict t.natAbs (by omega)) (ratio_pos _)
        calc ratioAtAbsTick (t.natAbs + 1) * ratioAtAbsTick t.natAbs
            ≤ (Q64 - 1) * (Q64 - 1) :=
              Nat.mul_le_mul (by omega) (by omega)
          _ ≤ U128_MAX := by decide

theorem step_mono : ∀ (d : Nat) (t : Int), MIN_TICK ≤ t → t + (d + 1 : Nat) ≤ MAX_TICK →
    sqrtPriceAtTick t < sqrtPriceAtTick (t + (d + 1 : Nat)) := by
  intro d
  induction d with
  | zero =>
    intro t hlo hhi
    have e : t + ((0 : Nat) + 1 : Nat) = t + 1 := by simp
    rw [e]
    apply step_strict t hlo
    unfold MAX_TICK at hhi ⊢
    simp at hhi
    omega
  | succ d ih =>
    intro t hlo hhi
    have h1 : sqrtPriceAtTick t < sqrtPriceAtTick (t + (d + 1 : Nat)) := by
      apply ih t hlo
      unfold MAX_TICK at hhi ⊢
      have e : ((d + 1 : Nat) + 1 : Nat) = (d + 1) + 1 := by omega
      omega
    have h2 : sqrtPriceAtTick (t + (d + 1 : Nat))
        < sqrtPriceAtTick (t + (d + 1 : Nat) + 1) := by
      apply step_strict
      · unfold MIN_TICK at hlo ⊢
        omega
      · unfold MAX_TICK at hhi ⊢
        omega
    have e : t + ((d + 1 : Nat) + 1 : Nat) = t + (d + 1 : Nat) + 1 := by
      
      omega
    rw [e]
    exact Nat.lt_trans h1 h2

end B036

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  obtain ⟨d, hd⟩ : ∃ d : Nat, t' = t + (d + 1 : Nat) :=
    ⟨(t' - t - 1).toNat, by omega⟩
  rw [hd]
  exact B036.step_mono d t hlo (by omega)
