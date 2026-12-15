module

public import Arithmetic.CoreLib.ModP.ZeroOneOfExistsFinSystem
public import Arithmetic.CoreLib.ModP.MapEndAuxMulAddSubOneZeroLe
public import Arithmetic.CoreLib.ModP.PredOfExistsImpIdem
public import Arithmetic.CoreLib.ModP.TendstoEqGtAtTop
import Arithmetic.CoreLib.ModP.FrobLimitMapPtEmbEqGtGeZero
import Arithmetic.CoreLib.ModP.FibreFinsetOnePoint

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine Matrix
variable {K : Type} [Field K] {M : FinSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem NeImpOpposite.aux497 {L : OnePoint K → bool2 M} (hL : NeImpOpposite p L) (ha : PtEmbLawOnEq p L) (j : ℕ) :
    ∃ S : SpecialLinearGroupFinImp M, (∀ y, ZeroOneAnd L y → ∀ a, S.Pred (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.defMulAddField (ptEmb p s)) (L (ptEmb p s)) ≤ 3 / 2 * √M.totalOf / p ^ j :=
  NSFibreFinsetOne.aux497 p hL ha j

private theorem fibreFinset_defMul_abs_pred (S : SpecialLinearGroupFinImp M) : NSFibreFinsetOne.FibreFinsetOnePoint p S.defMulAddField {y | ∀ a, S.Pred (y.step a)} :=
  ⟨S.frobLimit_eq_eq_gt p, fun _ hy _ _ ne => have ne' := (ptEmb p).injective.ne ne
    (S.opposite_defMul ne').pred_iff_struct.1 fun a => S.pred_defMul (hy a) ne'⟩

private theorem fibreFinset_abs_zeroOne {L : OnePoint K → bool2 M} (hL : NeImpOpposite p L) (ha : PtEmbLawOnEq p L) :
    NSFibreFinsetOne.FibreFinsetOnePoint p L {y | ZeroOneAnd L y} := by
  refine .aux423 fun ε hε => ?_
  have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim := (tendsto_pow_atTop_atTop_of_one_lt one_lt).const_div_atTop (3 / 2 * √M.totalOf)
  obtain ⟨j, hj⟩ := (lim.eventually_le_const hε).exists
  obtain ⟨S, predPred, imp2⟩ := hL.aux497 p ha j
  exact (((fibreFinset_defMul_abs_pred p S).mono predPred).fibreFinset_eq_gt_ge j).approx fun s => (imp2 s).trans hj

private theorem fibreFinset_abs_zeroOne2 (hM : M.totalOf = 1) {L : OnePoint K → bool2 M} (hL : NeImpOpposite p L) :
    NSFibreFinsetOne.FibreFinsetOnePoint p L {y | ZeroOneAnd L y} := by
  refine .aux423 fun ε hε => ?_
  obtain ⟨M', φ, hφ, L', hL', ha, imp2, aux25⟩ := hL.zeroOne_of_exists_finSystem p hM hε
  have f3 : NSFibreFinsetOne.FibreFinsetOnePoint p L' (FinSystem.fn101 φ hφ '' {y | ZeroOneAnd L y}) :=
    (fibreFinset_abs_zeroOne p hL' ha).mono (Set.forall_mem_image.2 aux25)
  exact (f3.approx (L := fun v => FinSystem.fn101 φ hφ (L v)) imp2).struct44

theorem frobLimit_map_ptEmb_eq_gt_smul_ptEmb (hM : M.totalOf = 1) {L : OnePoint K → bool2 M} (hL : NeImpOpposite p L) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → bool2 M) (hy : ∀ v ∈ C, ZeroOneAnd L (y (ptEmb p v))) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (ptEmb p v) = ω v) (s : OnePoint (ZMod p)) :
    frobLimit p (C.map (ptEmb p)) (fun v => w v • L v ⊞₂ y v) (ptEmb p s) =
      fn88 C ω • L (ptEmb p (abbrevFinsetOnePoint C ω s)) ⊞₂ frobLimit p (C.map (ptEmb p)) y (ptEmb p s) :=
  (fibreFinset_abs_zeroOne2 p hM hL).fibre C y hy ω w hw s
end CoreLib.ModP
