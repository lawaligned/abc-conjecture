module

public import Arithmetic.CoreLib.DegreeFn.MonotoneMulLog
import Arithmetic.CoreLib.NSAbsLe.ProdOneAddDegEq
import Arithmetic.CoreLib.NSAbsLe.EqElimCastSucc

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace DegreeFn
open GlobalSystem
variable {A : GlobalSystem} (d : DegreeFn A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem aux18 (hS : A.Struct70 S) (hS' : A.Struct70 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ} {N : ℝ}
    (hN : 0 < N) (hg : AbsLeDef g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ LatticeSystem.Sub.pullback (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.prodOneSubDimOf S' t' ≤ d.prodOneSubDimOf S t + FinSystem.dimOf (M := A.M) (S.map t) * Real.log N +
      3 * mulLogMul (Fintype.card ι + Fintype.card ι') :=
  NSAbsLe.aux18 d hS hS' hN hg h₁ h₂ h₃
theorem fn103 (hS : A.Struct70 S) (hS' : A.Struct70 S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.prodOneSubDimOf S t₁ + d.prodOneSubDimOf S' t₂ - mulLogMul (Fintype.card ι + Fintype.card ι') ≤
      d.prodOneSubDimOf (aux51 S S') (Matrix.fromBlocks t₁ t₃ 0 t₂) :=
  NSAbsLe.fn103 d hS hS' t₃ h₁ h₂

theorem prodOne_aux_fromCols_smul_add_prodOne_aux [DecidableEq ι] (hS : A.Struct70 S) (hS' : A.Struct70 S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    d.prodOneSubDimOf (aux51 S S') (Matrix.fromCols t (x • t')) +
        d.prodOneSubDimOf (aux51 S S' ⊓ LatticeSystem.Sub.pullback (Matrix.fromCols t (x • t')) ⊥)
          (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.prodOneSubDimOf (aux51 S S') (Matrix.fromCols t t') +
        d.prodOneSubDimOf (aux51 S S' ⊓ LatticeSystem.Sub.pullback (Matrix.fromCols t t') ⊥)
          (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        FinSystem.dimOf (M := A.M) (S'.map t') * Real.log |(x : ℝ)| :=
  NSAbsLe.prodOne_aux_fromCols_smul_add_prodOne_aux d hS hS' t t' hx
theorem prodOne_fromCols_one_matrix_zero_matrix_le [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.Struct70 X) :
    d.prodOneSubDimOf X (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤ mulLogMul (Fintype.card ι + Fintype.card ι') :=
  NSAbsLe.prodOne_fromCols_one_matrix_zero_matrix_le d hX

variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}
theorem prodOne_bot_eq_zero (h₀ : A.Struct70 S₀) : d.prodOnePullbackDef S₀ t ⊥ = 0 :=
  d.prodOne_eq_zero (NSAbsLe.struct_pullback_bot h₀ t) (le_bot_iff.1 (LatticeSystem.Sub.map_le_iff_le.2 inf_le_right))
theorem prodOne_top_eq_prodOne : d.prodOnePullbackDef S₀ t ⊤ = d.prodOneSubDimOf S₀ t := by
  rw [prodOnePullbackDef, LatticeSystem.Sub.top_sub_pullback_eq_top, inf_top_eq]
theorem abs_prodOne_sub_prodOne_sub_prodOne_aux (h₀ : A.Struct70 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.Struct70 U) {q : ℚ} (hq : 0 < q)
    (hn : AbsLeDef t q) : |d.prodOnePullbackDef S₀ t U - (d.prodOneSubDimOf S₀ t - d.prodOneSubDimOf (aux51 S₀ U) (Matrix.fromCols t (q • 1)) +
      FinSystem.dimOf U * Real.log q)| ≤ 3 * mulLogMul (2 * Fintype.card ι + 1) :=
  NSAbsLe.abs_prodOne_sub_prodOne_sub_prodOne_aux d h₀ ht hU hq hn
theorem prodOne_le_prodOne_map_add_dimOf_eq (h₀ : A.Struct70 S₀) (hS' : A.Struct70 S') {t' : Matrix Unit ι' ℚ} {g : Matrix ι ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : AbsLeDef g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀) (h₂ : S' ≤ LatticeSystem.Sub.pullback (t' - q • (t * g)) ⊥) :
    d.prodOneSubDimOf S' t' ≤ d.prodOnePullbackDef S₀ t (S'.map t') + FinSystem.dimOf (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * mulLogMul (Fintype.card ι + Fintype.card ι') :=
  NSAbsLe.prodOne_le_prodOne_map_add_dimOf_eq d h₀ hS' hq hg h₁ h₂
theorem prodOne_add_deg_add_prodOne_add_deg (h₀ : A.Struct70 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.Struct70 U) (hU' : A.Struct70 U') :
    (d.prodOnePullbackDef S₀ t U + d.deg U) + (d.prodOnePullbackDef S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.relInclOfToReal ℓ U U' -
      4 * Fintype.card ι ≤ (d.prodOnePullbackDef S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.prodOnePullbackDef S₀ t (U ⊓ U') + d.deg (U ⊓ U')) :=
  NSAbsLe.prodOne_add_deg_add_prodOne_add_deg d h₀ ht hU hU'
theorem _root_.CoreLib.GlobalSystem.struct_boxProd {z : A.M.F} (hz : A.RangeStepFinite z) (R : ℕ) : A.Struct70 (boxProdEqGtStepSub z R) :=
  struct_boxProd2 fun _ => hz.2 _
theorem _root_.CoreLib.GlobalSystem.boxProd_map_powSub_sub_unit_eq_top {z : A.M.F} {R : ℕ} (hz : ProjLine.IntegralIn z R) {x : ℚ} (hx : x ≠ 0) :
    ((boxProdEqGtStepSub z R).map (powSubDef x R) : A.M.Sub Unit) = ⊤ :=
  NSAbsLe.boxProd_map_powSub_sub_unit_eq_top hz hx
theorem prodOne_boxProd_powSub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.RangeStepFinite z → ProjLine.IntegralIn z R → 1 ≤ |x| →
    d.prodOneSubDimOf (boxProdEqGtStepSub z R) (powSubDef x R) ≤ z.average * Real.log |(x : ℝ)| + C * R ^ 2 * Real.log (2 * R) :=
  ⟨160, by norm_num, fun _ _ _ hfin hz hx => NSAbsLe.prodOne_boxProd_powSub_le d hfin hz hx⟩

end DegreeFn
end CoreLib
