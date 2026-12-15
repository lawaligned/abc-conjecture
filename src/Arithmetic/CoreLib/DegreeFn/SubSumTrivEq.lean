module

public import Arithmetic.CoreLib.GlobalSystem.StepEqOneIffIntegralIn
public import Arithmetic.CoreLib.DegreeFn.MonotoneMulLog
public import Arithmetic.CoreLib.Closed.LimUnderAtTopEqGtPow
import Arithmetic.CoreLib.GlobalSystem.EqIntegralInclOfStep
import Arithmetic.CoreLib.IntegralPowGaussianReal
import Arithmetic.CoreLib.HasSumPrimesEqGt

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace DegreeFn
open GlobalSystem
variable {A : GlobalSystem} (d : DegreeFn A) {y z : A.M.F} {δ R : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem integrable_eq_gt_deg (h : A.RangeStepFinite y) : Integrable fun a => d.deg (y.step a) :=
  RFiltration.integrable_eq_gt_step h.1 d.deg d.deg_bot_sub_eq_zero d.deg_top_sub_eq_zero
theorem zero_le2 (h : A.RangeStepFinite y) : 0 ≤ d.D y :=
  neg_nonneg.2 (integral_nonpos fun a => d.nonpos _ (h.2 a))
theorem zero_eq8 : d.D 0 = 0 := by
  simp only [D, RFiltration.zero_rFiltration_step_zero, apply_ite d.deg, d.deg_top_sub_eq_zero, d.deg_bot_sub_eq_zero, ite_self, integral_zero, neg_zero]
theorem indic_eq_sub_deg {S : A.M.Sub Unit} : d.D (RFiltration.indic S) = -d.deg S := by
  have e : (fun a => d.deg ((RFiltration.indic S).step a)) = (Set.Ioc 0 1).indicator fun _ => d.deg S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [RFiltration.indic_step_eq_top S h₀, d.deg_top_sub_eq_zero, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [RFiltration.indic_step_eq S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [RFiltration.indic_step_eq_bot S h₁, d.deg_bot_sub_eq_zero, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
theorem eqEq_eq5 (g : RenamingGroup CoordIdx) (h : A.RangeStepFinite y) : d.D (A.toFieldSystem.eqEq9 g y) = d.D y := by
  simp only [D, FieldSystem.eqEq_step_eq_app, d.act g _ (h.2 _)]
theorem smul_eq_mul2 (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : d.D ((ξ • y).aux30 c) = ξ * d.D y := by
  have shift : d.D ((ξ • y).aux30 c) = d.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => d.deg ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.zero_smul', d.zero_eq8, NNReal.coe_zero, zero_mul]
  · simp only [D, RFiltration.smul_step_step hξ]
    rw [Measure.integral_comp_div fun a => d.deg (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem aux265 (h : A.RangeStepFinite y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, d.D (y.aux26 δ θ hδ) ≤ d.D y := by
  simpa only [D, integral_neg] using RFiltration.integral_aux_step_le h.1 hδ (fun S => -d.deg S) (by rw [d.deg_bot_sub_eq_zero, neg_zero])
    (by rw [d.deg_top_sub_eq_zero, neg_zero]) fun a => neg_nonneg.2 (d.nonpos _ (h.2 a))
theorem aux_le2 (h : A.RangeStepFinite y) (a : ℝ≥0) : d.D (y.aux11 a) ≤ d.D y := by
  refine neg_le_neg (integral_mono (d.integrable_eq_gt_deg h) (d.integrable_eq_gt_deg (h.aux11 a)) fun b => ?_)
  simp only [RFiltration.aux_step_eq_le]
  split_ifs
  · exact (d.nonpos _ (h.2 b)).trans_eq d.deg_top_sub_eq_zero.symm
  · exact le_rfl
  · exact (d.nonpos _ (h.2 b)).trans_eq d.deg_bot_sub_eq_zero.symm
theorem varPath : ∀ᶠ C in atTop, d.VarPathCoordIdxZero C := by
  filter_upwards [eventually_ge_atTop ((3 + 4 * √integralPowGaussianReal) * Real.pi)] with C hC x δ θ hδ a hx
  have fin : A.RangeStepFinite (((A.F x).aux26 δ θ hδ).aux11 a) := by
    refine ⟨RFiltration.range_aux_step_finite _ θ hδ a, fun b => ?_⟩
    rw [RFiltration.aux_step_eq_le]
    split_ifs
    exacts [struct_top_sub, struct56 ⟨x, _, hx, rfl⟩, struct_bot_sub2]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.zero_le_norm hδ
  have bound : ∀ b, -d.deg ((((A.F x).aux26 δ θ hδ).aux11 a).step b) ≤
      (3 + 4 * √integralPowGaussianReal) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [RFiltration.aux_step_eq_le]
    split_ifs
    · rw [d.deg_top_sub_eq_zero, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toFieldSystem.dimOf_step_eq_gaussianReal_norm hx]
      refine binEntropy_gaussianReal_le_add x.zero_le_norm hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.deg_bot_sub_eq_zero, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.integrable_eq_gt_deg fin).neg ((integrable_eq_gt_one hs).const_mul _) bound
  rw [integral_const_mul, integral_one_add_div hs] at le
  rw [D, ← integral_neg, (A.toFieldSystem.average_eq_zero_eq hx).2]
  exact le.trans (by nlinarith)
theorem fn34 : ∀ᶠ C in atTop, d.ZeroLtImp14 C := by
  filter_upwards [eventually_ge_atTop 96] with C hC y z δ R hδ hR h6 h8 hy hz
  have h := d.integral_step_add_integral hδ hR h6 h8 hy hz d.deg d.deg_bot_sub_eq_zero d.deg_top_sub_eq_zero (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.aux214 hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [addSubSum, D]
  linarith

include d in
theorem add_sub_along_le (hδ : 0 < δ) (h6 : A.RangeStepFinite y) (h8 : A.RangeStepFinite z) (hy : StepEqStep y δ R) (hz : StepEqStep z δ R)
    (ℓ : Nat.Primes) (n : A.X ℓ) (hn : (A.pl ℓ).fn269 n = 0) :
    (A.pl ℓ).b y n + (A.pl ℓ).b z n - A.along ℓ y z ≤ (A.pl ℓ).b (y ⊞₂ z) n := by
  classical
  have log : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have h := d.integral_step_add_integral hδ (le_max_right R δ) h6 h8 (hy.stepEq2 (le_max_left R δ))
    (hz.stepEq2 (le_max_left R δ)) (fun S => A.inclOfOneDef ℓ S n) (inclOf_bot_sub_eq ℓ n) (inclOf_top_sub_eq ℓ hn)
    (fun x2 => if x2 = ℓ then -1 else 0) (Real.log ℓ)⁻¹ (fun x2 => ?_) 0 le_rfl fun S S' hS hS' => ?_
  · simp only [ite_mul, zero_mul, tsum_ite_eq] at h
    rw [eq_integral_inclOf_step ℓ h6.1 hn, eq_integral_inclOf_step ℓ h8.1 hn, eq_integral_inclOf_step ℓ (h6.box h8).1 hn]
    linarith
  · split_ifs with e
    · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
    · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))
  · simp only [ite_mul, zero_mul, tsum_ite_eq]
    linarith [inclOf_add_inclOf_sub ℓ d hS hS' n]
include d in
theorem dist_pushforwardEq_pow_le (hδ : 0 < δ) (h6 : A.RangeStepFinite y) (h8 : A.RangeStepFinite z) (hy : StepEqStep y δ R) (hz : StepEqStep z δ R) (P : Nat.Primes) :
    dist (A.pushforwardEqRes P (y ⊞₂ z)) (A.pushforwardEqRes P y ⊞₂ A.pushforwardEqRes P z) ^ 2 ≤ 8 * R * A.along P y z ∧
      inner_ (A.pushforwardEqRes P y) (A.pushforwardEqRes P z) ≤ inner_ y z + 4 * R * A.along P y z := by
  have hR : 0 ≤ R := not_lt.1 fun hR => by
    have e := congrArg FinSystem.dimOf (hy.2.1.symm.trans (hy.2.2 (-R) (by linarith)))
    rw [FinSystem.dimOf_bot_sub_eq, ← FinSystem.totalOf, A.mass] at e
    exact one_ne_zero e
  obtain ⟨h₁, h₂⟩ := RFiltration.dist_pow_le_mul_integral_abs_one (stepEq_pushforwardEq P (hy.box hδ hz)).aux241
    ((stepEq_pushforwardEq P hy).box hδ (stepEq_pushforwardEq P hz)).aux241
  have h₃ := mul_le_mul_of_nonneg_left (d.integral_abs_one_sub_abs_joint_pushforwardEq hδ h6 h8 hy hz P) (by linarith : 0 ≤ 2 * (R + R))
  rw [nrm_pushforwardEq_eq_nrm, nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm, nrm_pushforwardEq_eq_nrm, nrm_pushforwardEq_eq_nrm] at h₂
  constructor <;> linarith

variable (ν : Struct24 A) {S : A.M.Sub ι}
include d in
theorem zero_le_relIncl (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (hS : A.Struct70 S) (n : A.X ℓ) :
    0 ≤ A.relInclSubInclOf ℓ t S n := by
  have pure := (A.fintypeSubMemAnd ℓ (botEq t S)).1
  rw [inclOf_botEq_eq_inclOf] at pure
  have h := Closed2.limUnder_le_limUnder_pullback t (A.fintypeSubMemAnd ℓ S).1 pure (A.fintypeSubMemAnd ℓ (GlobalSystem.aux23 t S)).1 (A.field76 ℓ t S)
    (relIncl_ne ℓ (d.summable t S hS)) n.pt.2
  simp only [relInclSubInclOf, relInclOfMapCastMatInclOf, inclOfOneDef, inclOf_botEq_eq_inclOf]
  linarith
theorem _root_.CoreLib.GlobalSystem.relIncl_eq_zero2 [DecidableEq ι] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1) (S : A.M.Sub ι) (n : A.X ℓ) : A.relInclSubInclOf ℓ t S n = 0 := by
  rw [relInclSubInclOf, relIncl_eq_relIncl_toReal, relIncl_eq_zero ℓ h, botEq_eq_bot3 h, inclOf_bot_sub_eq, inclOf_aux_eq_inclOf3 ℓ h]
  simp
theorem eq_degAdd_sub_degAdd (t : Matrix κ ι ℤ) (hS : A.Struct70 S) :
    d.fn269 S t = d.degAddSum ν S - d.degAddSum ν (botEq t S) - d.degAddSum ν (GlobalSystem.aux23 t S) +
      (∑ ℓ ∈ ν.supp, Real.log ℓ * A.relInclSubInclOf ℓ t S (ν.n ℓ) +
        ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, Real.log ℓ.1 * A.relInclOfMapCastMatInclOf ℓ.1 t S) := by
  rw [fn269, GlobalSystem.fn119, ← (summable_primes_eq_gt_log_mul_relIncl (d.summable t S hS)).sum_add_tsum_subtype_compl ν.supp]
  simp only [degAddSum, relInclSubInclOf, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring
theorem degAdd_sub_degAdd_botEq (t : Matrix κ ι ℤ) (hS : A.Struct70 S) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    d.degAddSum ν S - d.degAddSum ν (botEq t S) - d.degAddSum ν (GlobalSystem.aux23 t S) + ∑ ℓ ∈ s, Real.log ℓ * A.relInclOfMapCastMatInclOf ℓ t S ≤
      d.fn269 S t := by
  classical
  have tau : ∑ ℓ ∈ s, Real.log ℓ * A.relInclOfMapCastMatInclOf ℓ t S + ∑ ℓ ∈ ν.supp, Real.log ℓ * A.relInclOfMapCastMatInclOf ℓ t S ≤ A.fn119 t S := by
    rw [← Finset.sum_union hs]
    exact (summable_primes_eq_gt_log_mul_relIncl (d.summable t S hS)).sum_le_tsum _ fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have pdeg : 0 ≤ ∑ ℓ ∈ ν.supp, Real.log ℓ * A.relInclSubInclOf ℓ t S (ν.n ℓ) :=
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (d.zero_le_relIncl ℓ t hS _)
  simp only [relInclSubInclOf, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at pdeg
  simp only [fn269, degAddSum]
  linarith
theorem degAdd_triv_eq_deg (S : A.M.Sub ι) : d.degAddSum (Struct24.triv A) S = d.deg S := by simp [degAddSum, Struct24.triv]
theorem subSum_triv_eq (y : A.M.F) : d.subSumMem (Struct24.triv A) y = d.D y := by simp [subSumMem, Struct24.triv]
theorem degAdd_bot_sub_eq : d.degAddSum ν (⊥ : A.M.Sub ι) = 0 := by simp [degAddSum, d.deg_bot_sub_eq_zero, inclOf_bot_sub_eq]
theorem degAdd_top_sub_eq : d.degAddSum ν (⊤ : A.M.Sub ι) = 0 := by simp [degAddSum, d.deg_top_sub_eq_zero, inclOf_top_sub_eq _ (ν.fn269 _)]
theorem eq441 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : A.Struct70 S) :
    d.fn269 S t = d.degAddSum ν S - d.degAddSum ν (GlobalSystem.aux23 t S) := by
  rw [d.eq_degAdd_sub_degAdd ν t hS, botEq_eq_bot3 h, d.degAdd_bot_sub_eq]
  simp [relIncl_eq_zero2 _ h, relIncl_eq_relIncl_toReal, relIncl_eq_zero _ h]
theorem degAdd_aux_eq_degAdd {S' : A.M.Sub κ} (hS : A.Struct70 S) (hS' : A.Struct70 S') :
    d.degAddSum ν (aux51 S S') = d.degAddSum ν S + d.degAddSum ν S' := by
  simp only [degAddSum, d.oplus S S' hS hS', inclOf_aux_eq_inclOf_add_inclOf, mul_add, Finset.sum_add_distrib]
  ring
theorem degAdd_boxProd_eq_sum {U : ι → A.M.Sub Unit} (h : ∀ j, A.Struct70 (U j)) :
    d.degAddSum ν (ProjLine.boxProd U) = ∑ j, d.degAddSum ν (U j) := by
  simp only [degAddSum, d.deg_boxProd_eq_sum_deg h, inclOf_boxProd_eq_sum, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
theorem subSum_eq_sub_integral (h : A.RangeStepFinite y) : d.subSumMem ν y = -∫ a, d.degAddSum ν (y.step a) := by
  have int : ∀ ℓ : Nat.Primes, Integrable fun a => Real.log ℓ * A.inclOfOneDef ℓ (y.step a) (ν.n ℓ) := fun ℓ =>
    (RFiltration.integrable_eq_gt_step h.1 (fun S => A.inclOfOneDef ℓ S (ν.n ℓ)) (inclOf_bot_sub_eq ℓ _) (inclOf_top_sub_eq ℓ (ν.fn269 ℓ))).const_mul _
  simp only [subSumMem, D, degAddSum, eq_integral_inclOf_step _ h.1 (ν.fn269 _)]
  rw [integral_add (d.integrable_eq_gt_deg h) (integrable_finsetSum _ fun ℓ _ => int ℓ),
    integral_finsetSum _ fun ℓ _ => int ℓ]
  simp only [integral_const_mul]
  ring
theorem subSum_eq_sub_sum (h : A.RangeStepFinite y) {R : ℕ} (hy : ProjLine.IntegralIn y R) :
    d.subSumMem ν y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.degAddSum ν (y.step i) := by
  rw [d.subSum_eq_sub_integral ν h, (stepEq_one_iff_integralIn.2 hy).integral_eq one_pos (d.degAddSum ν) (d.degAdd_bot_sub_eq ν)
    (d.degAdd_top_sub_eq ν) (mul_one _).ge]
  simp
theorem _root_.CoreLib.GlobalSystem.eq_sum_mem_ioc (ℓ : Nat.Primes) {R : ℕ} (hy : ProjLine.IntegralIn y R) (n : A.X ℓ)
    (hn : (A.pl ℓ).fn269 n = 0) : (A.pl ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.inclOfOneDef ℓ (y.step i) n := by
  have hy' := stepEq_one_iff_integralIn.2 hy
  rw [eq_integral_inclOf_step ℓ (hy'.range_finite2 one_pos) hn,
    hy'.integral_eq one_pos (fun S => A.inclOfOneDef ℓ S n) (inclOf_bot_sub_eq ℓ n) (inclOf_top_sub_eq ℓ hn) (mul_one _).ge]
  simp
theorem subSum_le_subSum_add {C : ℝ} (hC : d.ZeroLtImp14 C) (hδ : 0 < δ) (hR : δ ≤ R) (h6 : A.RangeStepFinite y) (h8 : A.RangeStepFinite z)
    (hy : StepEqStep y δ R) (hz : StepEqStep z δ R) :
    d.subSumMem ν (y ⊞₂ z) ≤ d.subSumMem ν y + d.subSumMem ν z + C * R * Real.log (2 * R / δ) := by
  have box := hC y z δ R hδ hR h6 h8 hy hz
  have part := (d.summable_primes_eq_gt_log_mul_along hδ h6 h8 hy hz).sum_le_tsum ν.supp fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (zero_le_along ℓ y z)
  have col := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.add_sub_along_le hδ h6 h8 hy hz ℓ (ν.n ℓ) (ν.fn269 ℓ)) (Real.log_natCast_nonneg ℓ)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at col
  simp only [addSubSum] at box
  simp only [subSumMem]
  linarith
theorem _root_.CoreLib.GlobalSystem.mul_eq_sum_mem_logMul {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) (s : Finset Nat.Primes)
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) : A.mul2 u y z = ∑ ℓ ∈ s, A.logMulPadicValInt ℓ u y z := by
  refine finsum_eq_sum_of_support_subset _ fun ℓ hℓ => hs ℓ (by_contra fun h => hℓ ?_)
  change A.logMulPadicValInt ℓ u y z = 0
  rw [logMulPadicValInt, padicValInt.eq_zero_of_not_dvd h, Nat.cast_zero, ((A.pl ℓ).of_dist_le z z).2.2.2.1, Place2.eq_zero91, mul_zero]
theorem _root_.CoreLib.GlobalSystem.aux283 {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) :
    |A.mul2 u y z| ≤ Real.log |(u : ℝ)| * (nrm z.average2 * nrm y.average2) := by
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  have one : ∀ ℓ : Nat.Primes, |A.logMulPadicValInt ℓ u y z| ≤
      Real.log ℓ * padicValInt ℓ u * (nrm z.average2 * nrm y.average2) := fun ℓ => by
    obtain ⟨-, -, fn201, base, -⟩ := (A.pl ℓ).of_dist_le z z
    have h := (A.pl ℓ).abs_le_mul_dist y ((A.pl ℓ).eq55 ((padicValInt ℓ u : ℝ≥0) • z))
    rw [← base, fn201 (padicValInt ℓ u) 0, NNReal.coe_zero, sub_zero, NNReal.abs_eq, NNReal.coe_natCast] at h
    rw [logMulPadicValInt, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)
  rw [mul_eq_sum_mem_logMul hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ℓ _ => one ℓ).trans ?_)
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (zero_le_nrm _) (zero_le_nrm _))
  exact sum_le_hasSum _ (fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    (hasSum_primes_eq_gt u)

end DegreeFn
end CoreLib
