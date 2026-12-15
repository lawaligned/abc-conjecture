module

public import Arithmetic.CoreLib.ProjLine.IntegralIn
import Arithmetic.CoreLib.RFiltration.IntegrableEqGtStepSubLtZero
import Arithmetic.CoreLib.RFiltration.DistAuxEqAbs
import Arithmetic.CoreLib.FinSystem.MemIInfOneIff
import Arithmetic.CoreLib.ProjLine.StepEqStepTheoremLow

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
theorem AntiAntitoneStep.aux166 {L : Type*} [ValLattice L] {f : ℝ → L} (anti : Antitone f)
    (left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, f s = f a) (low : ∃ a, f a = ⊤) (high : ∃ a, f a = ⊥) :
    AntiAntitoneStep f := by
  obtain ⟨a, ha⟩ := low
  obtain ⟨b, hb⟩ := high
  have int := RFiltration.integrableOn_eq_gt_mul2 anti (R := max (-a) b)
    (fun c hc => top_unique (ha.ge.trans (anti (by linarith [le_max_left (-a) b]))))
    (fun c hc => bot_unique ((anti ((le_max_right _ _).trans hc.le)).trans hb.le))
  refine ⟨anti, fun c => le_antisymm (le_iInf₂ fun d hd => anti (le_of_lt hd)) ?_,
    top_unique (le_iSup_of_le a ha.ge), bot_unique (iInf_le_of_le b hb.le), int.1, int.2⟩
  obtain ⟨ε, hε, const⟩ := left c
  exact iInf₂_le_of_le (c - ε / 2) (sub_lt_self c (half_pos hε)) (const _ ⟨by linarith, by linarith⟩).le

namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

section
variable {J : Type} [Fintype J]
theorem mem_boxProd_one_iff_eq_gt_mem (A : J → M.Sub Unit) (x : J → M.W) : x ∈ (boxProd A).1 ↔ ∀ j, (fun _ => x j) ∈ (A j).1 :=
  FinSystem.mem_iInf_one_iff.trans (forall_congr' fun j => LatticeSystem.Sub.mem_pullback_selMat_one (f := fun _ : Unit => j))
theorem dimOf_boxProd_eq_sum_dimOf (A : J → M.Sub Unit) : FinSystem.dimOf (boxProd A) = ∑ j, FinSystem.dimOf (A j) := by
  have e : boxProd A = (LatticeSystem.Sub.piProd A).pullback (selMat K (Equiv.uniqueProd J Unit)) := LatticeSystem.Sub.ext fun x => by
    rw [mem_boxProd_one_iff_eq_gt_mem, LatticeSystem.Sub.mem_pullback_selMat_one, LatticeSystem.Sub.mem_piProd_one_iff_eq_gt]
    rfl
  rw [e, FinSystem.dimOf_eq_pullback_eq_dimOf, FinSystem.dimOf_piProd_sub_eq]
theorem boxProd_eq_boxProd_eq (A B : J → M.Sub Unit) : boxProd A ⊓ boxProd B = boxProd fun j => A j ⊓ B j := LatticeSystem.Sub.ext fun x =>
  ((and_congr (mem_boxProd_one_iff_eq_gt_mem A x) (mem_boxProd_one_iff_eq_gt_mem B x)).trans forall_and.symm).trans (mem_boxProd_one_iff_eq_gt_mem (fun j => A j ⊓ B j) x).symm
theorem boxProd_le_boxProd {A B : J → M.Sub Unit} (h : ∀ j, A j ≤ B j) : boxProd A ≤ boxProd B :=
  fun x hx => (mem_boxProd_one_iff_eq_gt_mem B x).2 fun j => h j ((mem_boxProd_one_iff_eq_gt_mem A x).1 hx j)
theorem boxProd_eq_gt_top : boxProd (fun _ : J => (⊤ : M.Sub Unit)) = ⊤ :=
  top_unique fun x _ => (mem_boxProd_one_iff_eq_gt_mem _ x).2 fun _ => trivial
theorem boxProd_eq_gt_bot_sub_unit_eq : boxProd (fun _ : J => (⊥ : M.Sub Unit)) = ⊥ :=
  bot_unique fun x hx => funext fun j => congrFun ((mem_boxProd_one_iff_eq_gt_mem _ x).1 hx j) ()
theorem antiAntitone_eq_gt_boxProd (x : J → M.F) : AntiAntitoneStep fun a => boxProd fun j => (x j).step a :=
  RFiltration.antiAntitone_eq_gt_eq (f := boxProd) (fun _ _ => boxProd_le_boxProd) boxProd_eq_gt_top boxProd_eq_gt_bot_sub_unit_eq
    (fun U V _ => by simp only [FinSystem.eq_dimOf, dimOf_boxProd_eq_sum_dimOf, Finset.sum_sub_distrib, le_refl]) x
def theoremImpStep (x : J → M.F) : RFiltration (M.Sub J) := (antiAntitone_eq_gt_boxProd x).unit2
private theorem theoremImp_step_eq_boxProd (x : J → M.F) (a : ℝ) : (theoremImpStep x).step a = boxProd fun j => (x j).step a := rfl
private theorem joint_theoremImp_eq_sum (x y : J → M.F) : RFiltration.joint (theoremImpStep x) (theoremImpStep y) = ∑ j, RFiltration.joint (x j) (y j) :=
  RFiltration.joint_eq _ _ fun a b => by
    rw [theoremImp_step_eq_boxProd, theoremImp_step_eq_boxProd, boxProd_eq_boxProd_eq, FinSystem.eq_dimOf, dimOf_boxProd_eq_sum_dimOf, Measure.real, Measure.finsetSum_apply,
      ENNReal.toReal_sum fun j _ => measure_ne_top _ _]
    exact Finset.sum_congr rfl fun j _ => RFiltration.joint_real_ici_eq_step (x j) (y j) a b
private theorem theoremImp_average_eq_sum_average (x : J → M.F) : (theoremImpStep x).average = ∑ j, (x j).average := by
  simp only [fun j => RFiltration.average_eq_integral_one_joint (x j) (x j), RFiltration.average_eq_integral_one_joint (theoremImpStep x) (theoremImpStep x), joint_theoremImp_eq_sum]
  exact integral_finsetSum_measure fun j _ => RFiltration.integrable_eq_gt_one_joint _ _
theorem inner__theoremImp_eq_sum (x y : J → M.F) : inner_ (theoremImpStep x) (theoremImpStep y) = ∑ j, inner_ (x j) (y j) := by
  simp only [RFiltration.inner__eq, joint_theoremImp_eq_sum]
  exact integral_finsetSum_measure fun j _ => RFiltration.integrable_eq_gt_one_mul_joint _ _
theorem theoremImp_eq_theoremImp_eq (x y : J → M.F) : theoremImpStep x ⊞₂ theoremImpStep y = theoremImpStep fun j => x j ⊞₂ y j := by
  refine RFiltration.eq259 (fun a b => ?_) ?_
  · rw [theoremImp_step_eq_boxProd, theoremImp_step_eq_boxProd, boxProd_eq_boxProd_eq]
    exact boxProd_le_boxProd fun j => RFiltration.step_le_step_add _ _ a b
  · simp only [theoremImp_average_eq_sum_average, RFiltration.average_eq_average_add_average, Finset.sum_add_distrib, le_refl]
theorem smul_theoremImp_eq_theoremImp (c : ℝ≥0) (x : J → M.F) : c • theoremImpStep x = theoremImpStep fun j => c • x j := by
  refine RFiltration.ext (funext fun a => ?_)
  simp only [theoremImp_step_eq_boxProd, RFiltration.smul_eq11, RFiltration.rescaleBy_step_eq_zero, RFiltration.const_rFiltration_step_eq_le_top_bot]
  split_ifs
  exacts [boxProd_eq_gt_top.symm, boxProd_eq_gt_bot_sub_unit_eq.symm, rfl]
end

private theorem IntegralIn.aux408 {z : M.F} {R : ℕ} (h : IntegralIn z R) : z.Eq5 R := NSStepEqStep.StepEqStepTheoremLow.aux241 h.1 h.2.1 h.2.2
private theorem integralIn8 {z : M.F} {R : ℕ} (h : NSStepEqStep.StepEqStepTheoremLow z) {r : ℝ} (hr : z.Eq5 r) (le : r ≤ R) :
    IntegralIn z R := ⟨h, hr.low _ (neg_le_neg le), hr.high _ (by linarith)⟩
private theorem step_eq_step9 (R : ℕ) (z : M.F) (a : ℝ) : (fn54 R z).step a = (z.aux11 R).step (⌈a⌉ : ℤ) := by
  simp only [fn54, RFiltration.aux_step_eq_step_add_mul_sub, sub_zero, div_one, one_mul, zero_add]
theorem integralIn10 (R : ℕ) (z : M.F) : IntegralIn (fn54 R z) R := by
  have range := RFiltration.aux323 z R
  refine ⟨fun a => by rw [step_eq_step9, step_eq_step9, Int.ceil_intCast], ?_, ?_⟩ <;> rw [step_eq_step9]
  · exact range.low _ (by simp [Int.ceil_neg])
  · exact range.high _ (by simp)
theorem IntegralIn.fn54 {z : M.F} {R : ℕ} (h : IntegralIn z R) : fn54 R z = z :=
  RFiltration.ext (funext fun a => by rw [step_eq_step9, RFiltration.Eq5.aux_eq4 (R := R) h.aux408, ← h.1 a])
theorem IntegralIn.mono {z : M.F} {R R' : ℕ} (h : IntegralIn z R) (hR : R ≤ R') : IntegralIn z R' :=
  integralIn8 h.1 h.aux408 (Nat.cast_le.2 hR)
theorem IntegralIn.trivObj : IntegralIn (0 : M.F) 0 :=
  ⟨NSStepEqStep.StepEqStepTheoremLow.trivObj, RFiltration.const_rFiltration_step_eq_top (by simp), RFiltration.const_rFiltration_step_eq (by simp)⟩
theorem IntegralIn.box {z z' : M.F} {R R' : ℕ} (h : IntegralIn z R) (h' : IntegralIn z' R') : IntegralIn (z ⊞₂ z') (R + R') :=
  integralIn8 (NSStepEqStep.StepEqStepTheoremLow.box h.1 h'.1) (NSStepEqStep.add10 h.aux408 h'.aux408) (Nat.cast_add R R').ge
theorem IntegralIn.step_eq_step7 {z z' : M.F} {R R' : ℕ} (h : IntegralIn z R) (h' : IntegralIn z' R') (c : ℤ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (c - a : ℤ) := by
  rw [NSStepEqStep.StepEqStepTheoremLow.step_eq_step7 h.1 h'.1, Int.ceil_intCast]
theorem IntegralIn.smul {z : M.F} {R : ℕ} (h : IntegralIn z R) (n : ℕ) : IntegralIn ((n : ℝ≥0) • z) (n * R) :=
  integralIn8 (NSStepEqStep.StepEqStepTheoremLow.smul h.1 n) (h.aux408.smul n) (by simp)
theorem IntegralIn.aux30 {z : M.F} {R : ℕ} (h : IntegralIn z R) (q : ℤ) : IntegralIn (z.aux30 q) (R + q.natAbs) := by
  have abs : ((q.natAbs : ℕ) : ℝ) = |(q : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  refine ⟨NSStepEqStep.StepEqStepTheoremLow.aux30 h.1 q, h.aux408.low _ ?_, h.aux408.high _ ?_⟩ <;> rw [Nat.cast_add, abs]
  · linarith [neg_abs_le (q : ℝ)]
  · linarith [le_abs_self (q : ℝ)]
theorem IntegralIn.average_eq2 {z : M.F} {R : ℕ} (h : IntegralIn z R) :
    z.average + R * M.totalOf = ∑ i ∈ Finset.range (2 * R), FinSystem.dimOf (z.step (R - i)) :=
  NSStepEqStep.StepEqStepTheoremLow.average_eq2 h.1 h.aux408
theorem IntegralIn.nrm_pow_eq {z : M.F} {R : ℕ} (h : IntegralIn z R) :
    nrm z ^ 2 = R ^ 2 * M.totalOf + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * FinSystem.dimOf (z.step (R - i)) :=
  NSStepEqStep.StepEqStepTheoremLow.nrm_pow_eq h.1 h.aux408
theorem IntegralIn.inner__indic_eq2 {z : M.F} {R : ℕ} (h : IntegralIn z R) (S : M.Sub Unit) :
    inner_ (RFiltration.indic S) z + R * FinSystem.dimOf S = ∑ i ∈ Finset.range (2 * R), FinSystem.dimOf (M := M) (S ⊓ z.step (R - i)) :=
  NSStepEqStep.StepEqStepTheoremLow.inner__indic_eq2 h.1 h.aux408 S

end ProjLine
end CoreLib
