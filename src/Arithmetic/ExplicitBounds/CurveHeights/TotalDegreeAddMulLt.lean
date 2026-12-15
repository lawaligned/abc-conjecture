import Arithmetic.ExplicitBounds.CurveHeights.Value
import Arithmetic.ExplicitBounds.CurveHeights.CovecOne
import Arithmetic.ExplicitBounds.CurveHeights.Value2LiftVarWtZero
import Arithmetic.ExplicitBounds.CurveHeights.IrreducibleLiftAlgebraicClosureOne
import Arithmetic.ExplicitBounds.CurveHeights.MapAlgebraMapEqLift
import Arithmetic.ExplicitBounds.CurveHeights.EvalEqZeroIff
import Arithmetic.ExplicitBounds.CurveHeights.TotalDegreeEqZero
import Arithmetic.ExplicitBounds.CurveHeights.DerivativeNeZero
import Arithmetic.ExplicitBounds.CurveHeights.Value2LiftMulVarEq

noncomputable section
namespace ExplicitBounds2.CurveHeights2.NSAevalOneEval
open Arithmetic2
open D Polynomial

variable {F : Type} [Field F]

theorem totalDegree_add_mul_lt [CharZero F] {N : ℕ} (hN : 4 ≤ N) {G : MvPolynomial (Fin 3) F} (hS : Smooth2 N G)
    {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) :
    ∃ j : ℕ, j ≤ 2 * N ^ 3 ∧ ∀ h : mvPolynomialFinSection F, h ∣ eq52 (one3 G u v) (derivative (one3 G u v)) →
      h ∣ eq52 (one3 G u v) (mulVarWtZero (one3 G u v) 1 j (MvPolynomial.C ((j : F) ^ 2))) →
        h.totalDegree + 2 * N < 1 * N * (N - 1) := by
  set G' := one3 G u v
  have hF : Covec 1 N G' := covec_one hS.1 hc
  have hΔ : eq52 G' (derivative G') ≠ 0 := derivative_ne_zero2 hF.monic (irreducible_lift_algebraicClosure_one hS hc)
  obtain ⟨j, hj, h6⟩ := eq_sub_sub hF hΔ (fun x y z hp => value2_lift_varWt_zero hS hc hp)
  refine ⟨j, hj, fun h h1 h2 => ?_⟩
  have h8 : (eq52 G' (derivative G')).IsHomogeneous (N * (1 * (N - 1))) :=
      Curves.derivative_isHomogeneous_mul_sub hF
  have h0 : h.totalDegree = 0 := by
    refine totalDegree_eq_zero h8 hΔ (fun x z hxz hx => ?_) h1 h2
    intro hΦ
    rw [map_algebraMap_eq_lift _ hF.monic] at hΦ
    obtain ⟨y, hy1, hy2⟩ :=
      (eval_eq_zero_iff (hF.monic.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) _
          x z).1 hΦ
    exact h6 x y z hxz hx hy1 hy2
  rw [h0]
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 4 := ⟨N - 4, by omega⟩
  rw [one_mul, show k + 4 - 1 = k + 3 by omega]
  nlinarith

end ExplicitBounds2.CurveHeights2.NSAevalOneEval
