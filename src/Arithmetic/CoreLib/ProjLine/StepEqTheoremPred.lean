module

public import Arithmetic.CoreLib.ProjLine.EqGtTheoremPred
public import Arithmetic.CoreLib.ProjLine.LimUnderEqNrmPow
import Arithmetic.CoreLib.ProjLine.ConstSubEqInner
import Arithmetic.CoreLib.ProjLine.IInfStepLeStep
import Arithmetic.CoreLib.ProjLine.DimOfEqZero
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {k : ℕ}

set_option linter.unusedSectionVars false in
theorem le217 {N : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M N) (D : Data2 M k) (D' : Data2 N k) (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v, D'.z v = d.unit2 (D.z v)) (e : ℕ) : d.eq53 _ (D.fn138 e) ≤ D'.fn138 e := by
  refine le_iInf (α := N.Sub _) fun v => ((d.eq53 _).mono (iInf_le (α := M.Sub _) _ v)).trans ?_
  have unit : IsUnit (linFactorZeroPow (D.g v) e).det := (linFactor_det_ne_zero (D.det v) e).isUnit
  rw [d.map_eq_map13 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), hg, hR, hz]
  exact LatticeSystem.Sub.map_le_map2 _ (le_iInf (α := N.Sub _) fun j =>
    ((d.eq53 _).mono (iInf_le (α := M.Sub _) _ j)).trans (d.le_comap _ _))
namespace Data2
variable (D : Data2 M k)
theorem step_eq_theoremPred (p : K × K) (a : ℝ) : (D.eqGtTheoremPred.eq20 p).step a = (D.theoremPredEq (D.fn248 a)).eq20 p := rfl
private theorem step_eqAdd_sub_eq_theoremPred_add_one (p : K × K) (j : ℕ) : (D.eqGtTheoremPred.eq20 p).step (D.eq_add - j) = (D.theoremPredEq (j + 1)).eq20 p := by
  rw [step_eq_theoremPred, NSAux25.sub_eq_add2]
theorem eq502 {p : K × K} (hp : D.Pred49 p) : D.eqGtTheoremPred.eq20 p = D.eq20 p :=
  RFiltration.ext (funext fun a => by rw [step_eq_theoremPred, D.theoremPred_eq_map_binaryMonomials2 _ hp, D.step_eq_map_binaryMonomials hp])
set_option linter.unusedVariables false in
theorem integralIn13 {p : K × K} (hp : p ≠ 0) : IntegralIn (D.eqGtTheoremPred.eq20 p) D.eq_add := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [step_eq_theoremPred, fn248, Int.ceil_intCast]
  · have := D.step_eqAdd_sub_eq_theoremPred_add_one p (2 * D.eq_add)
    rwa [NSAux25.theoremPred_eq_const_top D (Nat.lt_succ_self _), SatIsSaturatedNamespace.const_eq,
      show (D.eq_add - (2 * D.eq_add : ℕ) : ℝ) = -D.eq_add by push_cast; ring] at this
  · have : D.fn248 (D.eq_add + 1) = 0 := by
      rw [fn248, Int.ceil_add_one, Int.ceil_natCast]
      omega
    rw [step_eq_theoremPred, this, NSAux25.theoremPred_zero_eq_const, SatIsSaturatedNamespace.const_eq]
theorem dimOf_eq_sum_mem_range_dimOf_step {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FinSystem.dimOf (D.fn138 e) = ∑ j ∈ Finset.range e, FinSystem.dimOf ((D.eqGtTheoremPred.eq20 p).step (D.eq_add - j)) := by
  have inner_Inner_ : ∀ j, D.fn258 (j + 1) = FinSystem.dimOf (D.fn138 (j + 1)) - FinSystem.dimOf (D.fn138 j) := fun _ => rfl
  simp only [step_eqAdd_sub_eq_theoremPred_add_one, SatIsSaturatedNamespace.dimOf_eq3 _ hp, theoremPred_eq, inner_Inner_]
  rw [Finset.sum_range_sub fun e => FinSystem.dimOf (D.fn138 e), NSAbsOneZero.dimOf_eq_zero3, sub_zero]
theorem average_eq_sum_average {p : K × K} (hp : p ≠ 0) : (D.eqGtTheoremPred.eq20 p).average = ∑ v, (D.z v).average := by
  have hermite := D.dimOf_add_mul_eqAdd 0
  rw [zero_add, D.dimOf_eq_sum_mem_range_dimOf_step hp, ← (D.integralIn13 hp).average_eq2, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Nat.cast_sum, Nat.cast_zero, zero_mul, zero_add] at hermite
  exact add_right_cancel hermite
theorem sum_mem_range_mul_eqAdd_dimOf_add {p : K × K} (hp : p ≠ 0) : ∑ e ∈ Finset.range (2 * D.eq_add), FinSystem.dimOf (D.fn138 (e + 1)) =
    (nrm (D.eqGtTheoremPred.eq20 p) ^ 2 + (2 * D.eq_add + 1) * ∑ v, (D.z v).average + D.eq_add * (D.eq_add + 1) * M.totalOf) / 2 := by
  have first := (D.integralIn13 hp).average_eq2
  have split : 2 * ∑ j ∈ Finset.range (2 * D.eq_add), ((2 * D.eq_add : ℕ) - j : ℝ) * FinSystem.dimOf ((D.eqGtTheoremPred.eq20 p).step (D.eq_add - j)) =
      ∑ j ∈ Finset.range (2 * D.eq_add), (2 * (D.eq_add - j : ℝ) - 1) * FinSystem.dimOf ((D.eqGtTheoremPred.eq20 p).step (D.eq_add - j)) +
        (2 * D.eq_add + 1) * ∑ j ∈ Finset.range (2 * D.eq_add), FinSystem.dimOf ((D.eqGtTheoremPred.eq20 p).step (D.eq_add - j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  simp only [D.dimOf_eq_sum_mem_range_dimOf_step hp, NSAux25.sum_mem_range_sum]
  rw [(D.integralIn13 hp).nrm_pow_eq, ← D.average_eq_sum_average hp]
  linear_combination split / 2 - (2 * D.eq_add + 1) / 2 * first
set_option linter.unusedSectionVars false in
theorem tendsto_eq_gt_dimOf_eq_sub_eqAdd {𝔟 : SatIsSaturatedNamespace M} (h : 𝔟.BddAboveRangeEq) : Tendsto
    (fun e : ℕ => FinSystem.dimOf (M := M) (𝔟.b e ⊓ D.fn138 e) - (e - D.eq_add) * 𝔟.fn262) atTop (𝓝 (D.sumSub 𝔟)) := by
  have eq32 := 𝔟.tendsto_eq_gt_dimOf_eq_add_sum D.g D.det D.field16 (fun v => 2 * D.R v) fun v => boxProdFinMulEqGt (D.z v) (D.R v)
  have lim := (eq32.sub h.tendsto6).sub_const (D.eq_add * 𝔟.fn262)
  rw [← tendsto_add_atTop_iff_nat (∑ v, 2 * D.R v)]
  convert lim using 2 with e
  · rw [eq_iInf_boxProd_pullback, ← Finset.mul_sum, eq_add]
    push_cast
    ring
  · simp only [sumSub, SatIsSaturatedNamespace.sub3, eq_add, Finset.sum_sub_distrib, ← Finset.sum_mul, Nat.cast_sum]
    ring
theorem sumSub_le_inner__indic {𝔟 : SatIsSaturatedNamespace M} (h : 𝔟.BddAboveRangeEq) {p : K × K} (hp : p ≠ 0) :
    D.sumSub 𝔟 ≤ inner_ (RFiltration.indic (𝔟.eq20 p)) (D.eqGtTheoremPred.eq20 p) := by
  refine le_of_tendsto (D.tendsto_eq_gt_dimOf_eq_sub_eqAdd h) ((eventually_ge_atTop (2 * D.eq_add)).mono fun e he => ?_)
  have eqGt8 := NSAux25.inner__indic_add_sub (D.integralIn13 hp) (𝔟.eq20 p) he
  simp only [step_eqAdd_sub_eq_theoremPred_add_one, 𝔟.dimOf_eq3 hp] at eqGt8
  linarith [NSAux25.dimOf_eq_le_sum D 𝔟 hp e]
private theorem inner__indic_theoremPred_eq (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    inner_ (RFiltration.indic ((D.theoremPredEq e).eq20 p)) (D.eqGtTheoremPred.eq20 p) = FinSystem.dimOf (D.fn138 e) - (e - D.eq_add) * D.fn258 e := by
  have eqGt8 := NSAux25.inner__indic_add_sub (D.integralIn13 hp) ((D.theoremPredEq e).eq20 p) (Nat.le_add_left (2 * D.eq_add) e)
  have low : ∑ j ∈ Finset.range e, FinSystem.dimOf (M := M) ((D.theoremPredEq e).eq20 p ⊓ (D.eqGtTheoremPred.eq20 p).step (D.eq_add - j)) =
      FinSystem.dimOf (D.fn138 e) := by
    rw [D.dimOf_eq_sum_mem_range_dimOf_step hp]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inf_eq_right.2 ((D.step_eqAdd_sub_eq_theoremPred_add_one p j).trans_le (SatIsSaturatedNamespace.le244 (NSAux25.theoremPred_le_theoremPred D (Finset.mem_range.1 hj)) p))]
  have high : ∀ j : ℕ, (D.theoremPredEq e).eq20 p ⊓ (D.eqGtTheoremPred.eq20 p).step (D.eq_add - (e + j : ℕ)) = (D.theoremPredEq e).eq20 p := fun j =>
    inf_eq_left.2 ((SatIsSaturatedNamespace.le244 (NSAux25.theoremPred_le_theoremPred D (by omega)) p).trans_eq (D.step_eqAdd_sub_eq_theoremPred_add_one p _).symm)
  simp only [Finset.sum_range_add, low, high, SatIsSaturatedNamespace.dimOf_eq3 _ hp, theoremPred_eq, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at eqGt8
  push_cast at eqGt8
  linarith
theorem sumSub_theoremPred_eq_inner_ (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    D.sumSub (D.theoremPredEq e) = inner_ (RFiltration.indic ((D.theoremPredEq e).eq20 p)) (D.eqGtTheoremPred.eq20 p) := by
  refine (D.sumSub_le_inner__indic (D.theoremPred_bddAbove e) hp).antisymm
    (ge_of_tendsto (D.tendsto_eq_gt_dimOf_eq_sub_eqAdd (D.theoremPred_bddAbove e)) ((eventually_ge_atTop e).mono fun e' he => ?_))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  have le : FinSystem.dimOf (D.addOne e (e + j)) ≤ FinSystem.dimOf (M := M) ((D.theoremPredEq e).b (e + j) ⊓ D.fn138 (e + j)) :=
    FinSystem.strictMono_dimOf_sub_imp.monotone (le_inf (D.addOne_le_add he) (D.addOne_le2 he))
  rw [dimOf_addOne_add_eq] at le
  rw [D.inner__indic_theoremPred_eq e hp, theoremPred_eq]
  push_cast
  linarith
theorem sumSub_add_sumSub_le_sumSub_add_sumSub {𝔟 s3 : SatIsSaturatedNamespace M} (h : 𝔟.BddAboveRangeEq) (h' : s3.BddAboveRangeEq) :
    D.sumSub 𝔟 + D.sumSub s3 ≤ D.sumSub (𝔟.fn251 s3) + D.sumSub (𝔟.aux41 s3) := by
  refine le_of_tendsto_of_tendsto' ((D.tendsto_eq_gt_dimOf_eq_sub_eqAdd h).add (D.tendsto_eq_gt_dimOf_eq_sub_eqAdd h'))
    ((D.tendsto_eq_gt_dimOf_eq_sub_eqAdd (h.fn251 h')).add (D.tendsto_eq_gt_dimOf_eq_sub_eqAdd (h.aux41 h'))) fun e => ?_
  have modular := FinSystem.dimOf_add_dimOf_eq_dimOf_add_dimOf (M := M) (𝔟.b e ⊓ D.fn138 e) (s3.b e ⊓ D.fn138 e)
  have join : FinSystem.dimOf (M := M) (𝔟.b e ⊓ D.fn138 e ⊔ s3.b e ⊓ D.fn138 e) ≤
      FinSystem.dimOf (M := M) ((𝔟.fn251 s3).b e ⊓ D.fn138 e) := FinSystem.strictMono_dimOf_sub_imp.monotone
    (sup_le (inf_le_inf_right _ (SatIsSaturatedNamespace.le270 e)) (inf_le_inf_right _ (SatIsSaturatedNamespace.le266 e)))
  have meet : 𝔟.b e ⊓ D.fn138 e ⊓ (s3.b e ⊓ D.fn138 e) = (𝔟.aux41 s3).b e ⊓ D.fn138 e := (inf_inf_distrib_right ..).symm
  rw [meet] at modular
  linear_combination join - modular + (e - D.eq_add) * SatIsSaturatedNamespace.add_aux_eq_add h h'
theorem sumSub_le_sumSub {N : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M N) (D' : Data2 N k) (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v, D'.z v = d.unit2 (D.z v)) {𝔟 : SatIsSaturatedNamespace M} (h : 𝔟.BddAboveRangeEq) : D.sumSub 𝔟 ≤ D'.sumSub (𝔟.eq54 d) := by
  obtain ⟨fin, rk, -⟩ := 𝔟.bddAbove_and_eq_and d h
  refine le_of_tendsto_of_tendsto' (D.tendsto_eq_gt_dimOf_eq_sub_eqAdd h) (D'.tendsto_eq_gt_dimOf_eq_sub_eqAdd fin) fun e => ?_
  rw [rk, eq_add, eq_add, hR, ← d.dimOfEqDimOf]
  refine sub_le_sub_right (FinSystem.strictMono_dimOf_sub_imp.monotone (((d.eq53 _).mono.map_inf_le _ _).trans ?_)) _
  exact inf_le_inf (NSAbsOneZero.le_iSup3 (fun e => d.eq53 (Fin e) (𝔟.b e)) e) (le217 d D D' hg hR hz e)
omit [Infinite K] in
private theorem integrable_eq_gt_sumSub (c : Struct21 M) :
    Integrable (fun a => D.sumSub (c.step a) - if a < 0 then ∑ v, (D.z v).average else 0) ∧
      D.sum3 c = ∫ a, (D.sumSub (c.step a) - if a < 0 then ∑ v, (D.z v).average else 0) := by
  have con := fun v => NSAux25.integrable_eq_gt_step4 c (·.sub3 (D.g v) (D.z v) (D.R v))
    (by rw [NSAux25.const_sub_eq_inner_ (D.det v) (D.int v), RFiltration.indic_bot_eq_zero, inner__zero_eq_zero4])
    ((NSAux25.const_sub_eq_inner_ (D.det v) (D.int v) ⊤).trans (RFiltration.inner__indic_top_eq_average _))
  have dg := NSAux25.integrable_eq_gt_step4 c SatIsSaturatedNamespace.fn179 (SatIsSaturatedNamespace.const_bddAbove_and_const _).2 (SatIsSaturatedNamespace.const_bddAbove_and_const _).2
  simp only [ite_self, sub_zero] at dg
  have split : (fun a => D.sumSub (c.step a) - if a < 0 then ∑ v, (D.z v).average else 0) = fun a =>
      ∑ v, ((c.step a).sub3 (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).average else 0) - (c.step a).fn179 := by
    funext a
    rw [sumSub, Finset.sum_sub_distrib]
    split_ifs
    · ring
    · simp
  have sum := integrable_finsetSum Finset.univ fun v _ => con v
  rw [split, integral_sub sum dg, integral_finsetSum _ fun v _ => con v]
  exact ⟨sum.sub dg, rfl⟩
private theorem sum_le_inner_ (c : Struct21 M) {p : K × K} (hp : p ≠ 0) : D.sum3 c ≤ inner_ (c.eq20 p) (D.eqGtTheoremPred.eq20 p) := by
  obtain ⟨int, eq⟩ := D.integrable_eq_gt_sumSub c
  obtain ⟨integralIn2, eq'⟩ := NSAux25.inner__eq_inner__indic_step_sub (c.eq20 p) (D.eqGtTheoremPred.eq20 p)
  rw [D.average_eq_sum_average hp] at integralIn2 eq'
  rw [eq, eq']
  exact integral_mono int integralIn2 fun a => sub_le_sub_right (D.sumSub_le_inner__indic (c.deg a) hp) _
theorem le274 (c : Struct21 M) : D.sum3 c ≤ c.limUnderCofiniteEq D.eqGtTheoremPred :=
  ge_of_tendsto' (c.tendsto_onePoint_eq_gt5 D.eqGtTheoremPred) fun s => D.sum_le_inner_ c (ne_zero34 s)
theorem sum_eqGt_eq_limUnder : D.sum3 D.eqGtTheoremPred = D.eqGtTheoremPred.limUnderCofiniteEq D.eqGtTheoremPred := by
  have hp := ne_zero34 (K := K) OnePoint.infty
  rw [D.eqGtTheoremPred.limUnder_eq_nrm_pow hp, ← inner__eq_nrm_pow2, (NSAux25.inner__eq_inner__indic_step_sub _ _).2, D.average_eq_sum_average hp, (D.integrable_eq_gt_sumSub _).2]
  exact integral_congr_ae (.of_forall fun a => congrArg (· - _) (D.sumSub_theoremPred_eq_inner_ _ hp))
end Data2
theorem sqrtAdd_eqGt_le_sum (D D' : Data2 M k) (hg : D.g = D'.g) : D.eqGtTheoremPred.sqrtAddSub D'.eqGtTheoremPred ≤ ∑ v, dist (D.z v) (D'.z v) := by
  have deg : ∀ (E : Data2 M k) (c : Struct21 M), E.sum3 c = ∑ v, c.eqEq3 (E.g v) (E.z v) - c.fn179 := fun E c => by
    simp only [Data2.sum3, fun v => Struct21.eqEq_eq_sub2 (E.det v) c (E.int v)]
  have h₁ := D.le274 D'.eqGtTheoremPred
  have h₂ := D'.le274 D.eqGtTheoremPred
  have h₃ := D.sum_eqGt_eq_limUnder
  have h₄ := D'.sum_eqGt_eq_limUnder
  have aux22 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    Struct21.eqEq_sub_eqEq_sub_eqEq_sub_eqEq (D.det v) D.eqGtTheoremPred D'.eqGtTheoremPred (D.z v) (D'.z v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at aux22
  rw [NSAux25.limUnder_eq_limUnder] at h₁
  simp only [deg, ← hg] at h₁ h₂ h₃ h₄
  exact NSAux25.sqrt_le4 (Finset.sum_nonneg fun _ _ => dist_nonneg) (le_trans (by linarith) aux22)
theorem dist_le_sum_dist4 (D D' : Data2 M k) (hg : D.g = D'.g) (p : K × K) (hp : p ≠ 0) :
    dist (D.eqGtTheoremPred.eq20 p) (D'.eqGtTheoremPred.eq20 p) ≤ ∑ v, dist (D.z v) (D'.z v) := by
  refine (Real.le_sqrt_of_sq_le ?_).trans (sqrtAdd_eqGt_le_sum D D' hg)
  rw [dist_pow_eq_pow_add, D.eqGtTheoremPred.limUnder_eq_nrm_pow hp, D'.eqGtTheoremPred.limUnder_eq_nrm_pow hp]
  linarith [D.eqGtTheoremPred.limUnder_le_inner_ D'.eqGtTheoremPred hp]
theorem aux9 (D : Data2 M k) (p : K × K) (hp : p ≠ 0) (y : M.F) :
    ∑ v, inner_ (D.z v) y ≤ inner_ (D.eqGtTheoremPred.eq20 p) y := by
  have step : ∀ S, ∑ v, inner_ (RFiltration.indic S) (D.z v) ≤ inner_ (RFiltration.indic S) (D.eqGtTheoremPred.eq20 p) := fun S => by
    simpa only [Data2.sumSub, fun v => NSAux25.const_sub_eq_inner_ (D.det v) (D.int v), (SatIsSaturatedNamespace.const_bddAbove_and_const S).2, sub_zero,
      SatIsSaturatedNamespace.const_eq] using D.sumSub_le_inner__indic (SatIsSaturatedNamespace.const_bddAbove_and_const S).1 hp
  simp only [inner__eq_inner_ _ y, RFiltration.inner__eq_inner__indic_step_sub y]
  rw [← integral_finsetSum _ fun v _ => y.integrable_eq_gt3 _]
  refine integral_mono (integrable_finsetSum _ fun v _ => y.integrable_eq_gt3 _) (y.integrable_eq_gt3 _) fun a => ?_
  simp only [Finset.sum_sub_distrib, D.average_eq_sum_average hp, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact sub_le_sub_right (step _) _
theorem eq_zero_one (D : Data2 M 2) (p : K × K) (hp : p ≠ 0) : D.eqGtTheoremPred.eq20 p = D.z 0 ⊞₂ D.z 1 := by
  refine (RFiltration.eq259 (fun a b => ?_) (by rw [D.average_eq_sum_average hp, Fin.sum_univ_two])).symm
  have := NSAux25.iInf_step_le_step D ![a, b] p
  rw [Fin.sum_univ_two] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_two.2 ⟨inf_le_left, inf_le_right⟩)).trans this
theorem eq_zero94 (D : Data2 M 1) (p : K × K) (hp : p ≠ 0) : D.eqGtTheoremPred.eq20 p = D.z 0 := by
  refine (RFiltration.eq388 (fun a => ?_) (by rw [D.average_eq_sum_average hp, Fin.sum_univ_one])).symm
  have := NSAux25.iInf_step_le_step D ![a] p
  rw [Fin.sum_univ_one] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_one.2 le_rfl)).trans this
theorem eq_zero111 (D : Data2 M 0) (p : K × K) (hp : p ≠ 0) : D.eqGtTheoremPred.eq20 p = 0 := by
  have int : IntegralIn (D.eqGtTheoremPred.eq20 p) 0 := D.integralIn13 hp
  refine (RFiltration.eq388 (fun a => ?_) (by simp [D.average_eq_sum_average hp, RFiltration.zero_average_eq_zero])).symm
  rw [RFiltration.zero_rFiltration_step_zero]
  split_ifs with ha
  · exact int.2.1.ge.trans ((D.eqGtTheoremPred.eq20 p).anti (by simpa using ha))
  · exact bot_le

end ProjLine
end CoreLib
