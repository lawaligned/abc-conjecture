module

public import Arithmetic.CoreLib.ProjLine.InnerLeInnerAnd
public import Arithmetic.CoreLib.ProjLine.Lemmas4Imports
public import Arithmetic.CoreLib.RFiltration.DistAuxEqAbs

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
namespace NSInjInjectiveMem
variable {K : Type} [Field K] {M : FinSystem.{0} K} {k : ℕ}

theorem aux213 (v : OnePoint K) : (ptMatrix v).det ≠ 0 := by
  rw [ptMatrix_det_eq_one]
  exact one_ne_zero

theorem ptMatrix_zero_mul_ptMatrix_zero_one_ne {v w : OnePoint K} (h : v ≠ w) :
    ptMatrix v 0 0 * ptMatrix w 0 1 ≠ ptMatrix v 0 1 * ptMatrix w 0 0 := by
  induction v using OnePoint.rec <;> induction w using OnePoint.rec
  · exact absurd rfl h
  · simp [ptMatrix]
  · simp [ptMatrix]
  · simpa [ptMatrix] using fun e => h (congrArg _ e.symm)

structure InjInjectiveMem (N : Finset (OnePoint K)) (nd : Fin k → OnePoint K) : Prop where
  inj : Function.Injective nd
  mem : ∀ v, v ∈ N ↔ v ∈ Set.range nd

omit [Field K] in
theorem injInjective_fin_card_eq (N : Finset (OnePoint K)) : InjInjectiveMem N fun i : Fin N.card => (N.equivFin.symm i).1 where
  inj := Subtype.val_injective.comp N.equivFin.symm.injective
  mem v := ⟨fun h => ⟨N.equivFin ⟨v, h⟩, by simp⟩, by rintro ⟨i, rfl⟩; exact (N.equivFin.symm i).2⟩

omit [Field K] in
theorem InjInjectiveMem.sum_eq_sum4 {N : Finset (OnePoint K)} {nd : Fin k → OnePoint K} (h : InjInjectiveMem N nd) (F : OnePoint K → ℝ) :
    ∑ v ∈ N, F v = ∑ i, F (nd i) :=
  (Finset.sum_bij (fun i _ => nd i) (fun i _ => (h.mem _).2 ⟨i, rfl⟩) (fun _ _ _ _ e => h.inj e)
    (fun v fn94 => by simpa using (h.mem v).1 fn94) fun _ _ => rfl).symm

def eq42 {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, IntegralIn (z v) (R v)) : Data2 M k where
  g v := ptMatrix (nd v)
  det _ := aux213 _
  field16 _ _ h := ptMatrix_zero_mul_ptMatrix_zero_one_ne (inj.ne h)
  z := z
  R := R
  int := int

def sumSub (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SatIsSaturatedNamespace M) : ℝ :=
  ∑ v, 𝔟.eqEq3 (ptMatrix (nd v)) (z v) - 𝔟.fn179

theorem sumSub_eq_sumSub {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, IntegralIn (z v) (R v)) (𝔟 : SatIsSaturatedNamespace M) : (eq42 inj z R int).sumSub 𝔟 = sumSub nd z 𝔟 := by
  simp only [sumSub, 𝔟.eqEq_eq_sub2 (aux213 _) (int _)]
  rfl

def auxOneZeroOne_posTheorem (θ : ℝ) (z : M.F) : M.F := (z.aux30 θ).aux26 1 0 one_pos

theorem auxOne_step_eq_step_sub (θ : ℝ) (z : M.F) (a : ℝ) : (auxOneZeroOne_posTheorem θ z).step a = z.step (⌈a⌉ - θ) := by
  simp [auxOneZeroOne_posTheorem]

theorem integralIn_auxOne_add_one {z : M.F} {R : ℝ} (h : z.Eq5 R) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IntegralIn (auxOneZeroOne_posTheorem θ z) (⌈R⌉₊ + 1) := by
  refine ⟨fun a => by simp only [auxOne_step_eq_step_sub, Int.ceil_intCast], ?_, ?_⟩ <;> rw [auxOne_step_eq_step_sub]
  · refine h.low _ ?_
    rw [← Int.cast_natCast, ← Int.cast_neg, Int.ceil_intCast]
    push_cast
    linarith [Nat.le_ceil R, hθ.1]
  · refine h.high _ ?_
    have := Int.le_ceil (((⌈R⌉₊ + 1 : ℕ) : ℝ) + 1)
    push_cast at this ⊢
    linarith [Nat.le_ceil R, hθ.2]

theorem intervalIntegrable_eq_gt_eqEq_ptMatrix_auxOne (𝔟 : SatIsSaturatedNamespace M) (v : OnePoint K) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.eqEq3 (ptMatrix v) (auxOneZeroOne_posTheorem θ z)) volume 0 1 := by
  refine Monotone.intervalIntegrable fun θ θ' h => 𝔟.eqEq_le_eqEq5 (aux213 v) fun a => ?_
  rw [auxOne_step_eq_step_sub, auxOne_step_eq_step_sub]
  exact z.anti (sub_le_sub_left h _)

theorem intervalIntegrable_eq_gt_sum (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SatIsSaturatedNamespace M) :
    IntervalIntegrable (fun θ => ∑ v, 𝔟.eqEq3 (ptMatrix (nd v)) (auxOneZeroOne_posTheorem θ (z v))) volume 0 1 := by
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ
    fun v _ => intervalIntegrable_eq_gt_eqEq_ptMatrix_auxOne 𝔟 (nd v) (z v)

theorem intervalIntegrable_eq_gt_sumSub (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SatIsSaturatedNamespace M) :
    IntervalIntegrable (fun θ => sumSub nd (fun v => auxOneZeroOne_posTheorem θ (z v)) 𝔟) volume 0 1 :=
  (intervalIntegrable_eq_gt_sum nd z 𝔟).sub intervalIntegrable_const

theorem sumSub_eq_integral_zero (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SatIsSaturatedNamespace M) :
    sumSub nd z 𝔟 = ∫ θ in (0 : ℝ)..1, sumSub nd (fun v => auxOneZeroOne_posTheorem θ (z v)) 𝔟 := by
  simp only [sumSub]
  rw [intervalIntegral.integral_sub (intervalIntegrable_eq_gt_sum nd z 𝔟) intervalIntegrable_const,
    intervalIntegral.integral_finsetSum fun v _ => intervalIntegrable_eq_gt_eqEq_ptMatrix_auxOne 𝔟 (nd v) (z v)]
  simp only [𝔟.eqEq_eq_integral_zero_one_eqEq_aux (aux213 _) (z _), auxOneZeroOne_posTheorem, intervalIntegral.integral_const, sub_zero, one_smul]

variable [Infinite K] {nd : Fin k → OnePoint K} {z : Fin k → M.F} {R : ℝ} {𝔟 s3 : SatIsSaturatedNamespace M}

theorem sumSub_add_sumSub_le_sumSub_add_sumSub (inj : Function.Injective nd) (hz : ∀ v, (z v).Eq5 R) (h : 𝔟.BddAboveRangeEq) (h' : s3.BddAboveRangeEq) :
    sumSub nd z 𝔟 + sumSub nd z s3 ≤ sumSub nd z (𝔟.fn251 s3) + sumSub nd z (𝔟.aux41 s3) := by
  simp only [sumSub_eq_integral_zero nd z,
    ← intervalIntegral.integral_add (intervalIntegrable_eq_gt_sumSub nd z _) (intervalIntegrable_eq_gt_sumSub nd z _)]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((intervalIntegrable_eq_gt_sumSub nd z _).add (intervalIntegrable_eq_gt_sumSub nd z _))
    ((intervalIntegrable_eq_gt_sumSub nd z _).add (intervalIntegrable_eq_gt_sumSub nd z _)) fun θ hθ => ?_
  simpa only [sumSub_eq_sumSub] using
    (eq42 inj _ _ fun v => integralIn_auxOne_add_one (hz v) hθ).sumSub_add_sumSub_le_sumSub_add_sumSub h h'

theorem sumSub_le_sumSub {M' : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M M') (inj : Function.Injective nd) (hz : ∀ v, (z v).Eq5 R)
    (hz' : ∀ v, (d.unit2 (z v)).Eq5 R) (h : 𝔟.BddAboveRangeEq) :
    sumSub nd z 𝔟 ≤ sumSub nd (fun v => d.unit2 (z v)) (𝔟.eq54 d) := by
  rw [sumSub_eq_integral_zero, sumSub_eq_integral_zero nd fun v => d.unit2 (z v)]
  refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_eq_gt_sumSub nd z _)
    (intervalIntegrable_eq_gt_sumSub nd _ _) fun θ hθ => ?_
  simpa only [sumSub_eq_sumSub] using (eq42 inj _ _ fun v => integralIn_auxOne_add_one (hz v) hθ).sumSub_le_sumSub d
    (eq42 inj _ _ fun v => integralIn_auxOne_add_one (hz' v) hθ) rfl rfl (fun _ => rfl) h

variable (Λ : Struct34 K)

omit [Infinite K] in
theorem zero_eq_one3 : Λ.Q 0 = 1 := by simp [Struct34.Q]
omit [Infinite K] in
theorem add_one_eq_mul (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by simp [Struct34.Q, pow_succ']
omit [Infinite K] in
theorem injective11 (f : ℕ) : Function.Injective (Λ.fn21 f) := Function.LeftInverse.injective (Λ.eq196 f)

def sumMemSub (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : SatIsSaturatedNamespace M) : ℝ :=
  ∑ v ∈ N, 𝔟.eqEqPtMatrixSmul Λ f v (z v) - 𝔟.fn179 / Λ.Q f

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F}

omit [Infinite K] in
theorem InjInjectiveMem.sumMem_eq_sumSub_comp (hN : InjInjectiveMem N nd) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : SatIsSaturatedNamespace M) :
    sumMemSub Λ N z f 𝔟 = sumSub (Λ.fn21 f ∘ nd) (fun i => Λ.Q f • z (nd i)) 𝔟 / Λ.Q f := by
  rw [sumMemSub, sumSub, hN.sum_eq_sum4, sub_div, Finset.sum_div]
  rfl

theorem sumMem_add_sumMem_le2 (hz : ∀ v, (z v).Eq5 R) (f : ℕ) (h : 𝔟.BddAboveRangeEq) (h' : s3.BddAboveRangeEq) :
    sumMemSub Λ N z f 𝔟 + sumMemSub Λ N z f s3 ≤ sumMemSub Λ N z f (𝔟.fn251 s3) + sumMemSub Λ N z f (𝔟.aux41 s3) := by
  simp only [(injInjective_fin_card_eq N).sumMem_eq_sumSub_comp, ← add_div]
  exact div_le_div_of_nonneg_right (sumSub_add_sumSub_le_sumSub_add_sumSub ((injective11 Λ f).comp (injInjective_fin_card_eq N).inj)
    (fun _ => (hz _).smul _) h h') (Λ.Q f).coe_nonneg

omit [Infinite K] in
theorem unit3 {M' : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M M') {y : M.F} (h : y.Eq5 R) : (d.unit2 y).Eq5 R where
  low a ha := (congrArg (d.eq53 Unit) (h.low a ha)).trans (d.top_eq Unit)
  high a ha := (congrArg (d.eq53 Unit) (h.high a ha)).trans (RFiltration.bot_eq_bot4 _ (d.dimOfEqDimOf Unit))

theorem sumMem_le_sumMem_eq2 {M' : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M M') (hz : ∀ v, (z v).Eq5 R) (f : ℕ) (h : 𝔟.BddAboveRangeEq) :
    sumMemSub Λ N z f 𝔟 ≤ sumMemSub Λ N (fun v => d.unit2 (z v)) f (𝔟.eq54 d) := by
  simp only [(injInjective_fin_card_eq N).sumMem_eq_sumSub_comp, FinSystem.FintypeSubImp.unit2, ← RFiltration.pushforward_smul_eq_smul]
  exact div_le_div_of_nonneg_right (sumSub_le_sumSub d ((injective11 Λ f).comp (injInjective_fin_card_eq N).inj)
    (fun _ => (hz _).smul _) (fun _ => unit3 d ((hz _).smul _)) h) (Λ.Q f).coe_nonneg

end NSInjInjectiveMem
end ProjLine
end CoreLib
