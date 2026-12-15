module

public import Arithmetic.CoreLib.ProjLine.TheoremImpStep
import Arithmetic.CoreLib.ProjLine.DimOfEqStepEq
import Arithmetic.CoreLib.ProjLine.CompStructEqEqStep

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

structure OppositePair (M : FinSystem.{0} K) where
  z : M.F
  z' : M.F
  R : ℕ
  opposite2 : RFiltration.Opposite z z'
  int : IntegralIn z R
namespace OppositePair
variable (c : OppositePair M)
theorem integralIn2 : IntegralIn c.z' c.R := NSStruct6.integralIn11 c.opposite2 c.int
theorem smul_zero2 (n : ℕ) : RFiltration.Opposite ((n : ℝ≥0) • c.z) ((n : ℝ≥0) • c.z') := c.opposite2.smul n
def smul (n : ℕ) : OppositePair M := ⟨(n : ℝ≥0) • c.z, (n : ℝ≥0) • c.z', n * c.R, c.smul_zero2 n, c.int.smul n⟩
def eq50 (ι : Type) [Fintype ι] (S : M.Sub ι) : M.Sub ι :=
  ⨆ m : ℤ, ((S ⊓ boxProd fun _ => c.z.step m) ⊔ boxProd fun _ => c.z.step (m + 1)) ⊓ boxProd fun _ => c.z'.step (-m)
private theorem struct_opposite_int : NSStruct6.Struct45 c.z c.z' c.R (NSStruct6.struct46 c.opposite2 c.int).choose :=
  (NSStruct6.struct46 c.opposite2 c.int).choose_spec
theorem monotone24 (ι : Type) [Fintype ι] : Monotone (c.eq50 ι) := NSStruct6.monotone15
theorem dimOf_eq_dimOf5 (ι : Type) [Fintype ι] (S : M.Sub ι) : FinSystem.dimOf (c.eq50 ι S) = FinSystem.dimOf S := c.struct_opposite_int.dimOfEqDimOf S
theorem top_eq_top2 (ι : Type) [Fintype ι] : c.eq50 ι ⊤ = ⊤ := c.struct_opposite_int.top_eq
theorem bot_eq_bot3 (ι : Type) [Fintype ι] : c.eq50 ι ⊥ = ⊥ := c.struct_opposite_int.bot_eq_bot
theorem map_le_map5 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι) :
    (c.eq50 ι A).map t ≤ c.eq50 κ (A.map t) := c.struct_opposite_int.map_le_map3 t A
theorem pullback_le_pullback {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    c.eq50 ι (B.pullback t) ≤ (c.eq50 κ B).pullback t := c.struct_opposite_int.pullback_le_pullback2 t B
theorem oplus_eq_oplus5 {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    c.eq50 (ι ⊕ κ) (A.oplus B) = (c.eq50 ι A).oplus (c.eq50 κ B) := c.struct_opposite_int.field86 A B
def eq54 : FinSystem.FintypeSubImp M M where
  eq53 ι _ := ⟨c.eq50 ι, c.monotone24 ι⟩
  dimOfEqDimOf ι _ := c.dimOf_eq_dimOf5 ι
  top_eq ι _ := c.top_eq_top2 ι
  map_le := c.map_le_map5
  le_comap := c.pullback_le_pullback
  field86 := c.oplus_eq_oplus5
theorem pred_unit4 (S : M.Sub Unit) : RFiltration.Pred37 c.z c.z' (c.eq50 Unit S) := c.struct_opposite_int.pred86 S
theorem unit_eq7 {S : M.Sub Unit} (h : RFiltration.Pred37 c.z c.z' S) : c.eq50 Unit S = S := c.struct_opposite_int.eq433 h
theorem inner__unit_eq_inner_8 (x : M.F) : inner_ (c.eq54.unit2 x) c.z = inner_ x c.z := by
  have law : RFiltration.joint (c.eq54.unit2 x) c.z = RFiltration.joint x c.z := RFiltration.joint_eq _ _ fun a b =>
    (RFiltration.joint_real_ici_eq_step x c.z a b).trans (c.struct_opposite_int.dimOf_eq_step_eq (x.step a) b).symm
  rw [RFiltration.inner__eq, RFiltration.inner__eq, law]
end OppositePair

theorem OppositePair.mul_eq_and_eq (c : OppositePair M) : ∃ π : ℤ → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem', (∀ m, π m * π m = π m) ∧
    (∀ m m', m ≠ m' → π m * π m' = 0) ∧ ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1 ∧
    (∀ m, LatticeSystem.Sub.mapEnd (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) ∧
    (∀ m : ℤ, c.z.step m = ⨆ i ≥ m, LatticeSystem.Sub.mapEnd (π i) ⊤) ∧ (∀ m : ℤ, c.z'.step (-m) = ⨆ i ≤ m, LatticeSystem.Sub.mapEnd (π i) ⊤) ∧
    ∀ S : M.Sub Unit, RFiltration.Pred37 c.z c.z' S ↔ ∀ m, S.mapEnd (π m) ≤ S :=
  have h := c.struct_opposite_int
  ⟨NSStruct6.fn237 _, h.mul_eq14, fun _ _ => h.mul_eq_zero15, h.sum_mem_icc_sub_eq_one, h.mapEnd_top_eq_step, h.step_eq_iSup_ge, h.step_sub_eq_iSup,
    h.pred_iff2⟩
theorem step_one_sub_eq {n n' : M.F} (h : RFiltration.Opposite n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : OppositePair M, c.R = R ∧ c.z = fn54 R ((δ⁻¹ • n).aux30 θ) ∧
      (∀ S, RFiltration.Pred37 n n' S → RFiltration.Pred37 c.z c.z' S) ∧
      ∀ m : ℤ, -(R : ℤ) < m → m ≤ R → c.z'.step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have pos : (0 : ℝ) < δ := NNReal.coe_pos.2 hδ.bot_lt
  have eq := NSStruct6.comp_eq_inv_smul (θ := θ) (R := R) pos n
  exact ⟨⟨_, _, R, h.comp _ (NSStruct6.struct37 pos) (NSStruct6.struct_eq_gt_sub2 pos), eq ▸ integralIn10 R _⟩, rfl, eq,
    fun _ => h.pred_comp _ (NSStruct6.struct37 pos) (NSStruct6.struct_eq_gt_sub2 pos), fun _ => NSStruct6.comp_structEq_eq_step pos n'⟩
theorem aux489 {n n' : M.F} (h : RFiltration.Opposite n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : OppositePair M, c.R = R ∧ c.z = fn54 R ((δ⁻¹ • n).aux30 θ) ∧
      ∀ S, RFiltration.Pred37 n n' S → RFiltration.Pred37 c.z c.z' S :=
  (step_one_sub_eq h hδ θ R).imp fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1⟩
end ProjLine
namespace ModP
export ProjLine (OppositePair)
end ModP
end CoreLib
