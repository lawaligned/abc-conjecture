import Arithmetic.ExplicitBounds.Abc.Basic2

namespace ExplicitBounds2.Abc.AbcReduction
open Arithmetic2

theorem mainReduction : MainReduction := by
  intro le_mul_pow_mul_and par cert x2 B hB j hj
  obtain ⟨field32, hunit, hsize, x3⟩ := par j hj
  have h6 : 1 ≤ depth j := Nat.one_le_two_pow
  have hT : (0 : ℝ) < 20 * (twistBy j : ℝ) / Real.log 2 := by
    have : (1000 : ℝ) ≤ twistBy j := by exact_mod_cast hunit
    exact div_pos (by linarith) (Real.log_pos one_lt_two)
  have h8 : HasAuxPoly (numPowers j) (depth j) (DParam j) (NParam j)
      (AuxPoly.auxDegree 2 (depth j) (NParam j)) :=
    cert _ _ _ (5 * twistBy j) _ _ hT h6 (by omega) (by unfold NParam; omega)
      (le_mul_pow_mul_and (logDepth j) (twistBy j) hunit)
  have h9 := hB (AbcVars (numPowers j)) (Fin 3) (Place2 (numPowers j)) (depth j + 1) 2
    (3 * numPowers j + 5) (size j)
    (by simp [Fintype.card_sum, Fintype.card_prod]; omega)
    (by simp)
    (by simp [Fintype.card_sum, Fintype.card_prod])
    (by omega) hsize (by omega) x3 (by omega)
  refine x2 j (numPowers j) (depth j) (DParam j) (NParam j) _ (size j) _ (by omega)
    (by unfold numPowers; omega) h6 (by unfold NParam; omega) field32 le_rfl
    (by unfold threshold; omega) h8 ?_
  exact IntCriterion.mono h9 (by unfold threshold; omega) (by unfold threshold; omega)

end ExplicitBounds2.Abc.AbcReduction
