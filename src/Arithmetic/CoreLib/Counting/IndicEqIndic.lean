module

public import Arithmetic.CoreLib.Counting.NrmMulLeNrm

@[expose] public section

namespace CoreLib.Counting.NSAux21
open Finset NSExistsFinsetLe Classical
open Fintype (card)
noncomputable section

section
variable {k k' : ℤ} {a b : ℚ} {ι : Type}

lemma existsEq3 (h : ExistsEqPow k a) (hk : k' ≤ k) : ExistsEqPow k' a := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨n, rfl⟩ := Int.le.dest hk
  exact ⟨2 ^ n * z, by rw [zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring⟩

lemma existsEq_zero : ExistsEqPow k 0 := ⟨0, by simp⟩

lemma existsEq_add (h : ExistsEqPow k a) (h' : ExistsEqPow k b) : ExistsEqPow k (a + b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z + z', by push_cast; ring⟩

lemma existsEq_sub (h : ExistsEqPow k a) (h' : ExistsEqPow k b) : ExistsEqPow k (a - b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z - z', by push_cast; ring⟩

lemma existsEq_add_mul (h : ExistsEqPow k a) (h' : ExistsEqPow k' b) : ExistsEqPow (k + k') (a * b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z * z', by rw [zpow_add₀ two_ne_zero]; push_cast; ring⟩

lemma existsEq_zero_indic (p : Prop) : ExistsEqPow 0 (indic p) := by
  by_cases hp : p
  exacts [⟨1, by simp [hp]⟩, ⟨0, by simp [hp]⟩]

lemma existsEq_sum_mem {s : Finset ι} {f : ι → ℚ} (h : ∀ j ∈ s, ExistsEqPow k (f j)) : ExistsEqPow k (∑ j ∈ s, f j) :=
  sum_induction _ _ (fun _ _ => existsEq_add) existsEq_zero h

lemma existsEq_sum_mem_prod (s : Finset ι) {k : ι → ℤ} {f : ι → ℚ} (h : ∀ j, ExistsEqPow (k j) (f j)) :
    ExistsEqPow (∑ j ∈ s, k j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih => rw [sum_insert hj, prod_insert hj]; exact existsEq_add_mul (h j) ih
end

lemma indic_eq_indic3 (p : Prop) : ev (indic p) = indic p := by
  by_cases hp : p
  · simpa [hp] using groupRing_eq 1
  · simpa [hp] using groupRing_eq 0

lemma prod_mem_eq_prod_mem {ι : Type} (s : Finset ι) (f : ι → GroupRing) : ev (∏ j ∈ s, f j) = ∏ j ∈ s, ev (f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using groupRing_eq 1
  | insert j s hj ih => rw [prod_insert hj, prod_insert hj, mul_eq_mul3, ih]

variable {U : Type} [Fintype U] {σ : ℕ}

lemma sum_eq_none_add_some_true_add {K : Type} [AddCommMonoid K] (f : Tri → K) :
    ∑ t, f t = f none + (f (some true) + f (some false)) := by
  rw [Fintype.sum_option, Fintype.sum_bool]

lemma bool_mul_prod_cond (w : (U → Bool) → ℚ) (g : U → Tri → ℚ) :
    ∑ st : U → Tri, w (fun u => decide (st u = some false)) * ∏ u, g u (st u) =
      ∑ S : U → Bool, w S * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) := by
  have hfac : ∀ (u : U) (v : Bool), cond v (g u (some false)) (∑ t, g u t - g u (some false)) =
      ∑ t, indic (v = decide (t = some false)) * g u t := fun u v => by
    rw [sum_eq_none_add_some_true_add, sum_eq_none_add_some_true_add]
    cases v
    · simp [← add_assoc]
    · simp
  simp only [hfac, ← sum_prod_eq_prod, prod_mul_distrib, prod_indic_eq_indic, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (w _), sum_indic_eq_mul_eq2]

lemma aux511 {e : ℕ} (g : U → Tri → ℚ) (hI : ∀ u, |∑ t, g u t| ≤ 1)
    (hE : ∀ u, |g u (some false)| ≤ 1 / 2 ^ e) :
    |∑ st : U → Tri, indic (σ < #{u | st u = some false}) * ∏ u, g u (st u)| ≤ 2 ^ (2 * card U) / 2 ^ (e * σ) := by
  have he : (1 : ℚ) / 2 ^ e ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
  have hS := bool_mul_prod_cond (fun S => indic (σ < #{u | S u = true})) g
  simp only [decide_eq_true_eq] at hS
  have arg18 : ∀ S : U → Bool, |indic (σ < #{u | S u = true}) *
      ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| ≤ 2 ^ card U * (1 / 2 ^ e) ^ σ := by
    intro S
    by_cases hσ : σ < #{u | S u = true}
    swap
    · rw [indic_eq_zero hσ, zero_mul, abs_zero]; positivity
    rw [indic_eq_one hσ, one_mul, abs_prod]
    calc _ ≤ ∏ u, 2 * (if S u = true then (1 : ℚ) / 2 ^ e else 1) := by
          refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun u _ => ?_
          have h1 := hI u
          have h2 := hE u
          have h3 := abs_nonneg (g u (some false))
          cases S u
          · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
            linarith [abs_sub (∑ t, g u t) (g u (some false))]
          · simp only [Bool.cond_true, ite_true]
            linarith
      _ = 2 ^ card U * (1 / 2 ^ e) ^ #{u | S u = true} := by
          rw [prod_mul_distrib, prod_const, card_univ, ← prod_filter, prod_const]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) he hσ.le) (by positivity)
  rw [hS]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun S _ => arg18 S).trans_eq ?_)
  have hcard : card (U → Bool) = 2 ^ card U := by simp
  rw [card_univ, hcard, nsmul_eq_mul, two_mul, pow_add, pow_mul, one_div_pow]
  push_cast
  ring

lemma existsEq_mul_sub_mul {b ζ : ℕ} (g : U → Tri → ℚ) (hI : ∀ u, ExistsEqPow 0 (∑ t, g u t))
    (hE : ∀ u, ExistsEqPow (-b) (g u (some false))) (eqGt5 : ∀ u, ExistsEqPow ζ (g u (some true))) (st : U → Tri)
    (hσ : σ < #{u | st u = some true}) : ExistsEqPow (ζ * σ - b * card U) (∏ u, g u (st u)) := by
  have hX : ∀ u, ExistsEqPow (-b) (g u none) := fun u => by
    have := existsEq_sub (existsEq3 (hI u) (by omega)) (existsEq_add (existsEq3 (eqGt5 u) (by omega)) (hE u))
    rwa [sum_eq_none_add_some_true_add, add_sub_cancel_right] at this
  have hfac : ∀ u, ExistsEqPow ((if st u = some true then (ζ : ℤ) else 0) - b) (g u (st u)) := fun u => by
    rcases st u with _ | _ | _
    · simpa using hX u
    · simpa using hE u
    · exact existsEq3 (eqGt5 u) (by simp)
  refine existsEq3 (existsEq_sum_mem_prod univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ (b : ℤ),
    mul_comm _ (ζ : ℤ)]
  gcongr

lemma one_eq_indic_le (n : Bool → ℕ) :
    (1 : ℚ) = indic (∀ b, n b ≤ σ) + indic (σ < n false) + indic (n false ≤ σ ∧ σ < n true) := by
  rw [Bool.forall_bool]
  simp only [← not_le]
  by_cases h : n false ≤ σ <;> by_cases h' : n true ≤ σ <;> simp [h, h', -not_le]

end
end CoreLib.Counting.NSAux21
