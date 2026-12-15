import Arithmetic.ExplicitBounds.CurveHeights.FieldNumber

namespace ExplicitBounds2.CurveHeights2
open NumberField Module Arithmetic2 _root_.AbcStatement2

theorem mordell_height_max_le2 (δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* PlaneModel2.AlgebraicNumbers2) (G : MvPolynomial (Fin 2) K) (η : ℝ) (hδ : G.totalDegree ≤ δ)
    (hG : PlaneModel2.HasLargeHeight2 (MvPolynomial.map i G)) (hη : ∀ m, ht (G.coeff m) ≤ η) (x y : K)
    (h : MvPolynomial.eval ![x, y] G = 0) :
    max (ht x) (ht y) ≤ (15 * δ * finrank ℚ K : ℝ) ^ (2 * 10 ^ 9 * finrank ℚ K) *
      (1 + η + Real.log |(discr K : ℝ)|) +
        (15 * δ * finrank ℚ K : ℝ) ^ (4 * 10 ^ 16 * finrank ℚ K) :=
  have both := aux38 _ δ K i G η rfl hδ hG hη ![x, y] h
  max_le (both 0) (both 1)

end ExplicitBounds2.CurveHeights2
