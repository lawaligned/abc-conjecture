import Arithmetic.ExplicitBounds.ExistsFinImpMvPolynomialFin.FieldCharImpFieldPowerImpFieldPower

section

noncomputable section
namespace ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
namespace FieldAbsoluteValueEval
open Polynomial

variable {L : Type} [Field L]

theorem comp_add_mul_eq (g : L[X]) (a t : L) :
    g.comp (C a + C t * X) = (taylor a g).comp (C t * X) := by
  rw [taylor_apply, comp_assoc]
  congr 1
  simp only [add_comp, X_comp, C_comp]
  ring

theorem comp_add_mul_coeff (g : L[X]) (a t : L) (k : ℕ) :
    (g.comp (C a + C t * X)).coeff k = (hasseDeriv k g).eval a * t ^ k := by
  rw [comp_add_mul_eq, comp_C_mul_X_coeff, taylor_coeff]

theorem derivative_comp_add_mul (g : L[X]) (a t b : L) :
    (derivative (g.comp (C a + C t * X))).eval b = t * (derivative g).eval (a + t * b) := by
  simp [derivative_comp, eval_comp]

theorem comp_add_sub_mul (g : L[X]) (x a : L) :
    (g.comp (C a + C (x - a) * X)).eval 1 = g.eval x := by
  simp [eval_comp]

end FieldAbsoluteValueEval

open Polynomial FieldAbsoluteValueEval in
theorem fieldAbsolute6 : FieldAbsoluteValueEval := by
  intro L _ w g x a hx hax x2
  have ht : x - a ≠ 0 := sub_ne_zero.mpr hax.symm
  have hwt : 0 < w (x - a) := w.pos ht
  refine ⟨by rw [comp_add_sub_mul, hx], ?_, ?_, ?_, comp_add_mul_coeff g a (x - a)⟩
  · rw [derivative_comp_add_mul]
    congr 2
    ring
  · intro h
    have := x2 x h
    rw [sub_self, map_zero] at this
    exact absurd this (not_le.mpr hwt)
  · intro b hb
    rw [derivative_comp_add_mul] at hb
    have h6 : (derivative g).eval (a + (x - a) * b) = 0 := (mul_eq_zero.mp hb).resolve_left ht
    have h := x2 _ h6
    have hx' : x - (a + (x - a) * b) = (x - a) * (1 - b) := by ring
    rw [hx', map_mul, w.map_sub 1 b] at h
    exact (le_mul_iff_one_le_right hwt).mp (by simpa using h)

end ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
