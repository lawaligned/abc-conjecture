module

public import Arithmetic.CoreLib.NSAux.BasisUnivTheorem

@[expose] public section

open Finset Polynomial

namespace CoreLib.NSAux17

noncomputable def aux44 (D : ℕ) (a : ℚ) : ℚ[X] := ∑ i ∈ range (D + 1), C (a ^ i) * X ^ (D - i)

theorem aux_natDegree_le (D : ℕ) (a : ℚ) : (aux44 D a).natDegree ≤ D :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

theorem mul_aux_coeff_eq {D : ℕ} (a : ℚ) {R : ℚ[X]} (hR : R.natDegree ≤ D) : (R * aux44 D a).coeff D = R.eval a := by
  rw [aux44, mul_sum, finsetSum_coeff, eval_eq_sum_range' (Nat.lt_succ_of_le hR)]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ D := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [← mul_assoc, coeff_mul_X_pow', ite_eq_left (Nat.sub_le _ _), coeff_mul_C, Nat.sub_sub_self hi']

variable {V : Type} [DecidableEq V] {M : ℕ}

noncomputable def fn71 (D : ℕ) (s₀ s : V) (j : Fin M) : ℚ[X] := if s = s₀ then aux44 D (fn144 j) else basisUnivTheorem j

theorem prod_mem_eq_prod_mem_erase_basisUniv {S : Finset V} {s₀ : V} (h : s₀ ∈ S) (D : ℕ) (j : V → Fin M) :
    ∏ s ∈ S, fn71 D s₀ s (j s) = (∏ s ∈ S.erase s₀, basisUnivTheorem (j s)) * aux44 D (fn144 (j s₀)) := by
  rw [← prod_erase_mul _ _ h, fn71, ite_eq_left rfl]
  congr 1
  exact prod_congr rfl fun s hs => ite_eq_right (ne_of_mem_erase hs)

omit [DecidableEq V] in
theorem prod_mem_basisUniv_natDegree (S : Finset V) (j : V → Fin M) : (∏ s ∈ S, basisUnivTheorem (j s)).natDegree ≤ S.card * M :=
  (natDegree_prod_le _ _).trans ((sum_le_sum fun _ _ => basisUniv_natDegree_le _).trans (by simp))

theorem prod_mem_erase_card_mul_natDegree_le {S : Finset V} {s₀ : V} (h : s₀ ∈ S) (j : V → Fin M) :
    (∏ s ∈ S, fn71 ((S.erase s₀).card * M) s₀ s (j s)).natDegree ≤ 2 * ((S.erase s₀).card * M) := by
  rw [prod_mem_eq_prod_mem_erase_basisUniv h, two_mul]
  exact natDegree_mul_le.trans (add_le_add (prod_mem_basisUniv_natDegree _ _) (aux_natDegree_le _ _))

theorem prod_mem_erase_card {S : Finset V} {s₀ : V} (h : s₀ ∈ S) (j : V → Fin M) :
    (∏ s ∈ S, fn71 ((S.erase s₀).card * M) s₀ s (j s)).coeff ((S.erase s₀).card * M) =
      if ∀ u ∈ S, ∀ v ∈ S, j u = j v then 1 else 0 := by
  rw [prod_mem_eq_prod_mem_erase_basisUniv h, mul_aux_coeff_eq _ (prod_mem_basisUniv_natDegree _ _), eval_prod]
  simp only [basisUniv_eval_eq_one, prod_ite_zero, prod_const_one]
  refine if_congr ⟨fun H => ?_, fun H s hs => H s (mem_of_mem_erase hs) s₀ h⟩ rfl rfl
  have H' : ∀ s ∈ S, j s = j s₀ := fun s hs => by
    by_cases e : s = s₀
    · rw [e]
    · exact H s (mem_erase.2 ⟨e, hs⟩)
  exact fun u hu v fn94 => (H' u hu).trans (H' v fn94).symm

theorem sub_pow_add_mul {M D τ h w : ℕ} (hτ : τ ≤ M) (hh : h ≤ M) (hw : h + D = τ + w) :
    (((M - h) ^ 2 + τ * (M + 2 * D + (M - τ)) + 2 * (M - τ) * w : ℕ) : ℤ) =
      (2 * M * D + M ^ 2 : ℕ) + ((h : ℤ) - τ) ^ 2 := by
  have hw' : (w : ℤ) = h + D - τ := by omega
  push_cast [Nat.cast_sub hτ, Nat.cast_sub hh]
  rw [hw']
  ring

theorem sum_eq_sum3 {N τ : ℕ} (k a b m : ℕ) (Q : ℚ[X]) (hQ : τ + Q.natDegree < N) :
    ∑ ρ : Fin N, C ((basisUnivTheorem ρ).coeff k) * X ^ a * (C (fn144 ρ ^ τ) * X ^ b * Q.comp (C (fn144 ρ) * X ^ m)) =
      ∑ w ∈ range (Q.natDegree + 1), if k = τ + w then C (Q.coeff w) * X ^ (a + b + m * w) else 0 := by
  simp only [comp_eq_sum_left, sum_over_range Q (f := fun e a => C a * _ ^ e) (by simp), mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  have hw' : τ + w < N := by have := mem_range.1 hw; omega
  have key := congrArg (fun r : ℚ => C r * (C (Q.coeff w) * X ^ (a + b + m * w))) (sum_fin_basisUniv_coeff hw' k)
  simp only [map_sum, sum_mul, apply_ite C, ite_mul, map_one, map_zero, one_mul, zero_mul] at key
  rw [← key]
  refine sum_congr rfl fun ρ _ => ?_
  simp only [map_mul, map_pow, mul_pow, pow_add, ← pow_mul]
  ring

theorem sum_fin_basisUniv_coeff_add_mul_pow {N M D τ h : ℕ} (hτ : τ ≤ M) (hh : h ≤ M) (Q : ℚ[X]) (hQ : τ + Q.natDegree < N) {i : ℕ}
    (hi : i ≤ 2 * M * D + M ^ 2) :
    (∑ ρ : Fin N, C ((basisUnivTheorem ρ).coeff (h + D)) * X ^ (M - h) ^ 2 *
        (C (fn144 ρ ^ τ) * X ^ (τ * (M + 2 * D + (M - τ))) * Q.comp (C (fn144 ρ) * X ^ (2 * (M - τ))))).coeff i =
      if i = 2 * M * D + M ^ 2 then if τ = h then Q.coeff D else 0 else 0 := by
  rw [sum_eq_sum3 _ _ _ _ Q hQ, finsetSum_coeff]
  by_cases e : τ = h
  · subst e
    have hE := sub_pow_add_mul hτ hτ (rfl : τ + D = τ + D)
    rw [sub_self, zero_pow two_ne_zero, add_zero, Nat.cast_inj] at hE
    rw [sum_eq_single D, ite_eq_left rfl, ite_eq_left rfl, hE, coeff_C_mul_X_pow]
    · intro w _ hw
      rw [ite_eq_right (by omega), coeff_zero]
    · intro hD
      rw [ite_eq_left rfl, coeff_eq_zero_of_natDegree_lt (p := Q) (by simpa using hD)]
      simp
  · rw [ite_eq_right e, ite_self]
    refine sum_eq_zero fun w _ => ?_
    split_ifs with hw
    · have hE := sub_pow_add_mul hτ hh hw
      have hpos : 0 < ((h : ℤ) - τ) ^ 2 := sq_pos_of_ne_zero (by omega)
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · exact coeff_zero _

end CoreLib.NSAux17
