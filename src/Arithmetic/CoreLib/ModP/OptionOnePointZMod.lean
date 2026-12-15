module

public import Arithmetic.CoreLib.ModP.MatrixMonFinAddCoeffOne
public import Arithmetic.CoreLib.ModP.FieldEqGtStepSub

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP
namespace NSDef2
open MetricCone Convexity ProjLine LatticeSystem.Sub FinSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K} (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

abbrev OptionOnePointZMod : Type := Option (OnePoint (ZMod p) × ZMod p)
abbrev Def : Type := OnePoint (ZMod p) ⊕ ZMod p × ZMod p

variable {p}
def absEqGt2 : Def p → OnePoint (ZMod p) → OptionOnePointZMod p
  | .inl j, t => t.elim none fun a => some (j, a)
  | .inr x, t => t.elim (some (OnePoint.infty, x.2)) fun s => some (s, x.1 + s * x.2)

theorem injective_absEq (x : Def p) : Function.Injective (absEqGt2 x) := by
  intro t t' h
  rcases x with j | x <;> induction t using OnePoint.rec <;> induction t' using OnePoint.rec <;>
    simp_all [absEqGt2]

theorem sum_absEq_eq_add (f : OptionOnePointZMod p → ℝ) : ∑ x, ∑ t, f (absEqGt2 x t) = (p + 1) * ∑ l, f l := by
  have one : ∀ g : OnePoint (ZMod p) → ℝ, ∑ t, g t = g OnePoint.infty + ∑ s : ZMod p, g s :=
    fun g => Fintype.sum_option g
  have shift : ∀ s b : ZMod p, ∑ a, f (some (s, a + s * b)) = ∑ a, f (some (s, a)) := fun s b =>
    Equiv.sum_comp (Equiv.addRight (s * b)) fun a => f (some (s, a))
  have off : ∑ a, ∑ b, ∑ s : ZMod p, f (some (s, a + s * b)) = p * ∑ s : ZMod p, ∑ a, f (some (s, a)) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (γ := ZMod p) (f := fun (a s : ZMod p) => f (some (s, a + s * _))), shift,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, one, absEqGt2, OnePoint.elim_infty,
    OnePoint.elim_some, Finset.sum_add_distrib, off, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

variable (K) in
def elimOneEqGtElimAlgebra (l : OptionOnePointZMod p) : Matrix (Fin 3) (Fin 3) K := l.elim 1 fun x => elimAlgebraMapZero p x.1 x.2

theorem elimOne_det_ne_zero (l : OptionOnePointZMod p) : (elimOneEqGtElimAlgebra K l).det ≠ 0 := by
  rcases l with _ | ⟨j, a⟩
  · simp [elimOneEqGtElimAlgebra]
  · induction j using OnePoint.rec <;> simp [elimOneEqGtElimAlgebra, elimAlgebraMapZero, Matrix.det_fin_three]

variable (K) in
def fn116 : Def p → Matrix (Fin 3) (Fin 3) K
  | .inl j => j.elim !![0, -1, 0; 0, 0, 1; 1, 0, 0] fun s => !![0, -1, 0; 1, 0, -algebraMap _ K s; 0, 0, 1]
  | .inr x => !![0, 0, 1; 1, 0, -algebraMap _ K x.1; 0, -1, -algebraMap _ K x.2]

theorem det_ne_zero4 (x : Def p) : (fn116 K x).det ≠ 0 := by
  rcases x with j | x
  · induction j using OnePoint.rec <;> simp [fn116, Matrix.det_fin_three]
  · simp [fn116, Matrix.det_fin_three]

theorem vecMul_elimOne_absEq_zero (x : Def p) (t : OnePoint (ZMod p)) : ∃ c : K, Matrix.vecMul (elimOneEqGtElimAlgebra K (absEqGt2 x t) 0) (fn116 K x) =
    ![c * ptMatrix (ptEmb p t) 0 0, c * ptMatrix (ptEmb p t) 0 1, 0] := by
  induction t using OnePoint.rec with
  | infty =>
    refine ⟨-1, funext fun i => ?_⟩
    rcases x with j | x
    · induction j using OnePoint.rec <;> fin_cases i <;>
        simp [elimOneEqGtElimAlgebra, absEqGt2, fn116, ptEmb, ptMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> simp [elimOneEqGtElimAlgebra, elimAlgebraMapZero, absEqGt2, fn116, ptEmb, ptMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  | coe s =>
    refine ⟨1, funext fun i => ?_⟩
    rcases x with j | x
    · induction j using OnePoint.rec <;> fin_cases i <;>
        simp [elimOneEqGtElimAlgebra, elimAlgebraMapZero, absEqGt2, fn116, ptEmb, ptMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> simp [elimOneEqGtElimAlgebra, elimAlgebraMapZero, absEqGt2, fn116, ptEmb, ptMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

theorem vecMul_eq_one_and {H H' : Matrix (Fin 3) (Fin 3) K} (h : ∃ i j, H i 2 * H' j 2 ≠ H j 2 * H' i 2) :
    ∃ l, Matrix.vecMul l H 2 = 1 ∧ Matrix.vecMul l H' 2 = 0 := by
  obtain ⟨i, j, h⟩ := h
  have h' := sub_ne_zero.2 h
  refine ⟨(H i 2 * H' j 2 - H j 2 * H' i 2)⁻¹ • (H' j 2 • Pi.single i 1 - H' i 2 • Pi.single j 1), ?_, ?_⟩ <;>
    simp only [Matrix.smul_vecMul, Matrix.sub_vecMul, Matrix.single_one_vecMul, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Matrix.row_apply]
  · field_simp
  · ring

theorem vecMul_eq_one_and_vecMul_eq_zero (x y : Def p) (h : x ≠ y) :
    ∃ l, Matrix.vecMul l (fn116 K x) 2 = 1 ∧ Matrix.vecMul l (fn116 K y) 2 = 0 := by
  refine vecMul_eq_one_and ?_
  by_contra hc
  push Not at hc
  have h₁ := hc 0 1
  have h₂ := hc 0 2
  have h₃ := hc 1 2
  have inj : ∀ a b : ZMod p, algebraMap _ K a = algebraMap _ K b ↔ a = b := fun _ _ =>
    (algebraMap (ZMod p) K).injective.eq_iff
  apply h
  rcases x with j | x <;> rcases y with j' | y
  · induction j using OnePoint.rec <;> induction j' using OnePoint.rec <;> simp_all [fn116]
  · induction j using OnePoint.rec <;> simp [fn116] at h₁ h₂
  · induction j' using OnePoint.rec <;> simp [fn116] at h₁ h₂
  · simp_all [fn116, Prod.ext_iff]

theorem one19 [Infinite K] {z : OptionOnePointZMod p → M.F} {R : ℕ} (hz : ∀ l, IntegralIn (z l) R) : ∀ᶠ n : ℕ in Filter.atTop,
    ((n + 2).choose 2 : ℕ) * M.totalOf - (n + 1) * ∑ l, mulTotalOfSub (z l) R - p * ∑ l, nrmPowSub (z l) R +
      ∑ x, nrmPowSub (eqPtPointOfDef (mapPtEmbDef p K) (invFunPtEmbVariable p fun t => z (absEqGt2 x t)) R OnePoint.infty) ((p + 1) * R) ≤
    dimOf (⨅ l, boxProdMonEq (elimOneEqGtElimAlgebra K l) (z l) R n : M.Sub (Mon n)) := by
  classical
  set q := 2 * ((p + 1) * R)
  filter_upwards [Filter.eventually_ge_atTop ((Fintype.card (Def p) - 1) * (q * q) + q),
    Filter.eventually_ge_atTop (2 * R)] with n hn hn'
  obtain ⟨S, hS⟩ := matrix_mon_finAdd_coeffOne (det_ne_zero4 (K := K)) vecMul_eq_one_and_vecMul_eq_zero q hn
  have key := sum_dimOf_sub_dimOf (fun l => boxProdMonEq (elimOneEqGtElimAlgebra K l) (z l) R n) absEqGt2 injective_absEq
    (fun x => coeffOneEqGt (fn116 K x) q n) S hS (fun x t => fieldEqGtStepSub (ptMatrix (ptEmb p t)) (z (absEqGt2 x t)) R q)
    fun x t => boxProd_map_coeffOne_le (by rw [ptMatrix_det_eq_one]; exact one_ne_zero) (vecMul_elimOne_absEq_zero x t).choose_spec _ R q n
  have line : ∀ l, dimOfSubDimOf (boxProdMonEq (elimOneEqGtElimAlgebra K l) (z l) R n) = (n + 1) * mulTotalOfSub (z l) R - nrmPowSub (z l) R := fun l =>
    dimOf_top_sub_mon (elimOne_det_ne_zero l) (hz l) (by omega)
  rw [Finset.sum_congr rfl fun x _ => sum_dimOf_fieldEq_ptMatrix (fun t => hz (absEqGt2 x t)) le_rfl, Finset.sum_sub_distrib,
    sum_absEq_eq_add fun l => nrmPowSub (z l) R, Finset.sum_congr rfl fun l _ => line l, Finset.sum_sub_distrib,
    ← Finset.mul_sum, dimOfSubDimOf, dimOf_top_sub_eq, card_mon_eq_add] at key
  linarith

end NSDef2
end CoreLib.ModP
