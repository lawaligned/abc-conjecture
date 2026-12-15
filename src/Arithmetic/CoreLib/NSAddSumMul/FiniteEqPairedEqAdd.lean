module

public import Arithmetic.CoreLib.VarPath.NormPowEqInnerOnImports
public import Arithmetic.CoreLib.EqGtLeAddCardMulAverageImports
public import Arithmetic.CoreLib.GaussianRealRealIciEq
import Arithmetic.CoreLib.NSStruct.ContinuousAtEqGtGaussianReal
import Arithmetic.CoreLib.NSEqGtElim.GaussianRealZeroOneMapEqGtMul
import Arithmetic.CoreLib.NSAverage.IntegrableEqGtMax

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace CoreLib.NSAddSumMul
open MetricCone
universe u

theorem gaussianReal_map_eq_gaussianReal (p q r : ℝ) : (gaussianRealZeroOneProdGaussianReal p q r).map Prod.fst = (gaussianReal 0 1).map fun z => p * z := by
  have fst := Measure.map_fst_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
  rw [measure_univ, one_smul] at fst
  rw [gaussianRealZeroOneProdGaussianReal, Measure.map_map measurable_fst (by fun_prop), ← fst, Measure.map_map (by fun_prop) measurable_fst,
    fst]
  rfl

theorem unit_bool_eq_gt_one_eq_gt {K : Type} [Field K] {M : FinSystem.{u} K} (hm : M.totalOf = 1) (y : M.F) {y' : M.F}
    (h0 : y'.average = 0) (ϑ : ℝ) :
    fn254 (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂(RFiltration.joint y y') := by
  have snd := RFiltration.integrable_eq_gt_joint y y'
  have h6 : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (RFiltration.joint y y') := snd.add (integrable_const ϑ)
  have subSub : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (RFiltration.joint y y') :=
    NSAverage.integrable_eq_gt_zero ((RFiltration.integrable_eq_gt_one_joint y y').sub snd) ϑ
  have split : ∀ p : ℝ × ℝ, max p.1 (p.2 + ϑ) = (p.2 + ϑ) + max (p.1 - p.2 - ϑ) 0 := fun p => by
    rw [← max_add_add_left]
    congr 1 <;> ring
  simp only [unit_bool_eq_gt hm, split]
  rw [integral_add h6 subSub, integral_add snd (integrable_const ϑ), ← RFiltration.average_eq_integral_joint, h0, integral_const,
    RFiltration.joint_real_univ_eq, FinSystem.totalOf_eq, hm, one_smul, zero_add]

variable {N : Type} [Alphabet N] [DecidableEq N] {K : Type} [Field K] {M : FinSystem.{u} K} {Q : VarPath N → Prop}
  {F : VarPath N → M.F} (h : FinsetVarPathImp Q F) {I : Finset N} {x x' : VarPath N}
include h

theorem joint_eq_gaussianReal_norm (hx : Q x) (hx' : Q x') (hc : VarPath.TameAndTame I x x') :
    ∃ q r, RFiltration.joint (F x) (F x') = gaussianRealZeroOneProdGaussianReal x.norm q r ∧ VarPath.distOn I x x' ^ 2 = (x.norm - q) ^ 2 + r ^ 2 := by
  have cs := VarPath.innerOn_pow_le_innerOn hc.1 hc.2.1
  rw [← hc.1.norm_pow_eq_innerOn, ← hc.2.1.norm_pow_eq_innerOn] at cs
  obtain ⟨-, h₂, h₃⟩ := NSStruct2.sqrt_pow_eq_and (sq_nonneg _) (sq_nonneg _) cs
  rw [Real.sqrt_sq x.zero_le_norm] at h₂ h₃
  refine ⟨_, _, RFiltration.joint_eq _ _ fun a b => (gaussianReal_real_ici_eq _ _ _ a b).trans
    (h I x x' hx hx' hc _ _ _ hc.1.norm_pow_eq_innerOn h₂ (h₃.trans hc.2.1.norm_pow_eq_innerOn) a b).symm, ?_⟩
  rw [VarPath.distOn_pow_eq_innerOn hc.1 hc.2.1, ← hc.1.norm_pow_eq_innerOn, ← hc.2.1.norm_pow_eq_innerOn]
  linear_combination 2 * h₂ - h₃

theorem dist_eq_dist10 (hx : Q x) (hx' : Q x') (hc : VarPath.TameAndTame I x x') :
    dist (F x) (F x') = VarPath.distOn I x x' := by
  obtain ⟨q, r, law, sq⟩ := joint_eq_gaussianReal_norm h hx hx' hc
  refine (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 ?_
  rw [RFiltration.dist_pow_eq_integral_pow, law, integral_one_sub_pow, ← sq, VarPath.distOn]

theorem lawOn_eq_gaussianReal_zero_one_map_eq (hx : Q x) (hI : x.Tame I) : (F x).lawOn = (gaussianReal 0 1).map fun z => x.norm * z := by
  have self := hI.tameAnd_rescaleBy_field one_pos one_pos
  rw [VarPath.rescaleBy_one_eq] at self
  obtain ⟨q, r, law, -⟩ := joint_eq_gaussianReal_norm h hx hx self
  rw [RFiltration.lawOn, law, gaussianReal_map_eq_gaussianReal]

theorem average_eq2 (hx : Q x) (hI : x.Tame I) : (F x).average = 0 := by
  rw [RFiltration.average, lawOn_eq_gaussianReal_zero_one_map_eq h hx hI, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem nrm_eq_nrm (hx : Q x) (hI : x.Tame I) : nrm (F x) = x.norm := by
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  refine (sq_eq_sq₀ (zero_le_nrm _) x.zero_le_norm).1 ?_
  rw [RFiltration.nrm_pow_eq_integral, lawOn_eq_gaussianReal_zero_one_map_eq h hx hI, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, second, mul_one]

theorem dimOf_step_eq_gaussianReal_norm (hx : Q x) (hI : x.Tame I) (b : ℝ) : FinSystem.dimOf ((F x).step b) = gaussianRealZeroOneRealAbs x.norm b := by
  rw [← FinSystem.eq_dimOf, ← RFiltration.real_ici_eq_step, lawOn_eq_gaussianReal_zero_one_map_eq h hx hI, NSEqGtElim.gaussianReal_zero_one_map_eq_gt_mul]

theorem zero_eq_zero (h₀ : Q VarPath.trivObj) : F VarPath.trivObj = 0 :=
  nrm_eq_zero_iff.1 ((nrm_eq_nrm h h₀ (VarPath.trivObj_varPath_tame (I := ∅))).trans VarPath.trivObj_varPath_norm_eq)

theorem inner__eq (hx : Q x) (hx' : Q x') (hc : VarPath.TameAndTame I x x') : inner_ (F x) (F x') = VarPath.innerOn I x x' := by
  rw [inner_, nrm_eq_nrm h hx hc.1, nrm_eq_nrm h hx' hc.2.1, dist_eq_dist10 h hx hx' hc, VarPath.distOn_pow_eq_innerOn hc.1 hc.2.1, hc.1.norm_pow_eq_innerOn,
    hc.2.1.norm_pow_eq_innerOn]
  ring

theorem rescaleBy_eq_smul (hQ : PlusImpIsTame Q) (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.rescaleBy ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have chain := hI.tameAnd_rescaleBy_field pos one_pos
  have field16 := hI.distOn_rescaleBy_field_eq pos one_pos
  rw [VarPath.rescaleBy_one_eq] at chain field16
  refine NSEqGtElim.eq_smul2 ?_ ?_
  · rw [nrm_eq_nrm h (hQ.scale hx pos) (hI.rescaleBy pos), nrm_eq_nrm h hx hI, (hQ.plus hx).rescaleBy_norm_eq_mul pos]
  · rw [dist_eq_dist10 h (hQ.scale hx pos) hx chain, field16, nrm_eq_nrm h hx hI]

theorem finiteEq_paired_eq_add (hm : M.totalOf = 1) (hx : Q x) (hx' : Q x') (hc : VarPath.TameAndTame I x x') (ϑ : ℝ) :
    finiteEqOfFinite F (ImpImp4.paired x x' ϑ) = ϑ + integralMaxMul (VarPath.distOn I x x') ϑ := by
  obtain ⟨q, r, law, sq⟩ := joint_eq_gaussianReal_norm h hx hx' hc
  rw [← integral_max_one_sub_zero_gaussianReal_eq sq, ← law, ← unit_bool_eq_gt_one_eq_gt hm _ (average_eq2 h hx' hc.2.1), finiteEq_eq_gt]
  simp only [ImpImp4.paired, apply_ite F]

theorem eq_smul4 {w y z : VarPath N} (hw : Q w) (hy : Q y) (hz : Q z) (oneEqAnd : VarPath.TameAndTame I w y)
    (wz : VarPath.TameAndTame I w z) (yz : VarPath.TameAndTame I y z) {ϱ : ℝ≥0}
    (add : ∀ u, u.Tame I → VarPath.innerOn I w u = ϱ * VarPath.innerOn I z u + VarPath.innerOn I y u) :
    F w = (ϱ • F z) ⊞₂ F y := by
  have ww := add w oneEqAnd.1
  have x2 := add y oneEqAnd.2.1
  have h6 := add z wz.2.1
  rw [VarPath.innerOn_eq_innerOn3 I z w, VarPath.innerOn_eq_innerOn3 I y w] at ww
  rw [VarPath.innerOn_eq_innerOn3 I y z] at h6
  have box : nrm ((ϱ • F z) ⊞₂ F y) ^ 2 = VarPath.innerOn I w w := by
    rw [nrm_pow_eq_nrm_pow_add_nrm, nrm_smul_eq_mul_nrm, mul_pow, inner__smul_eq_mul_inner_, nrm_eq_nrm h hz yz.2.1, nrm_eq_nrm h hy yz.1, inner__eq h hz hy yz.symm,
      yz.1.norm_pow_eq_innerOn, yz.2.1.norm_pow_eq_innerOn, ww, x2, h6]
    ring
  refine eq298 (le_of_eq ((sq_eq_sq₀ (zero_le_nrm _) (zero_le_nrm _)).1 ?_)) (le_of_eq ?_)
  · rw [box, nrm_eq_nrm h hw oneEqAnd.1, oneEqAnd.1.norm_pow_eq_innerOn]
  · rw [box, inner__smul_eq_mul_inner_2, inner__eq h hw hz wz, inner__eq h hw hy oneEqAnd, ww]

end CoreLib.NSAddSumMul
