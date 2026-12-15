module

public import Arithmetic.CoreLib.ModP.ImpGeZeroDivMeasurable
public import Arithmetic.CoreLib.ModP.StarOnePtEmbEq
import Arithmetic.CoreLib.ModP.Eqv
import Arithmetic.CoreLib.ModP.MeasurableSetEqEq
import Arithmetic.CoreLib.ModP.NrmEqNrm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}
namespace MeasureFinIsFiniteMeasureSuppIco
open VecImpCovec NSEq20
variable [IsAlgClosed K] (hM : M.totalOf = 1) {X : VecImpCovec a} (B : MeasureFinIsFiniteMeasureSuppIco X)
include hM
private theorem field_nrmStar2 (γ : ImpGeZeroDivMeasurable) {A : Set ℝ} (hA : MeasurableSet A) {n : ℤ} (h : A ⊆ γ.eqEq6 n) :
    (B.field44 (γ.on hA)).NrmStarOne := by
  have field118 := (B.setImpGeOne A (ImpGeZeroDivMeasurable.fn177.on hA) fun _ => rfl).ge_zero_pow_smul hM n
  refine field118.congr hM (eqv4 (B.eqv_field_smul_field fun μ hμ => ?_))
  change A.indicator γ.1 μ = _ * A.indicator Real.toNNReal μ
  by_cases hμA : μ ∈ A
  · rw [Set.indicator_of_mem hμA, Set.indicator_of_mem hμA]
    apply NNReal.coe_injective
    rw [h hμA, NNReal.coe_mul, Real.coe_toNNReal _ (zero_le_one.trans hμ.1), mul_comm]
    simp
  · rw [Set.indicator_of_notMem hμA, Set.indicator_of_notMem hμA, mul_zero]
private theorem field_union_nrmStar (γ : ImpGeZeroDivMeasurable) {A A' : Set ℝ} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (h : Disjoint A A') (h₁ : (B.field44 (γ.on hA)).NrmStarOne) (h₂ : (B.field44 (γ.on hA')).NrmStarOne) :
    (B.field44 (γ.on (hA.union hA'))).NrmStarOne := by
  refine NrmStarOne.aux16 hM (B.add (γ.on hA) (γ.on hA') _ (congrFun (Set.indicator_union_of_disjoint h γ.1))) ?_ h₁ h₂
  rw [B.inner__eq]
  refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  change ((A.indicator γ.1 μ : ℝ≥0) * (A'.indicator γ.1 μ : ℝ≥0) : ℝ) = 0
  by_cases hμ : μ ∈ A
  · simp [Set.indicator_of_notMem (Set.disjoint_left.1 h hμ)]
  · simp [Set.indicator_of_notMem hμ]
private theorem field_measurableSet_biUnion_eq_gt (γ : ImpGeZeroDivMeasurable) (s : Finset ℤ) :
    (B.field44 (γ.on (s.measurableSet_biUnion fun n _ => γ.measurableSet_eqEq n))).NrmStarOne := by
  induction s using Finset.induction_on with
  | empty => exact B.field_nrmStar2 hM γ _ (n := 0) (by simp)
  | insert n s _ ih =>
    have hs := s.measurableSet_biUnion fun n _ => γ.measurableSet_eqEq n
    have h := B.field_union_nrmStar hM γ hs ((γ.measurableSet_eqEq n).diff hs) Set.disjoint_sdiff_right ih
      (B.field_nrmStar2 hM γ _ Set.sdiff_subset)
    simpa only [Finset.set_biUnion_insert, Set.union_sdiff_self, Set.union_comm] using h
omit [IsAlgClosed K] hM in
private theorem zeroEq_eq_gt_field (γ : ImpGeZeroDivMeasurable) {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∀ᶠ n in atTop, μ ∈ A n) :
    ZeroEq (fun n => B.field44 (γ.on (hA n))) (B.field44 γ) := by
  have lim : Tendsto (fun n => ∫ μ, ((γ.on (hA n)).1 μ - γ.1 μ : ℝ) ^ 2 ∂B.m) atTop (𝓝 (∫ _, 0 ∂B.m)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) (B.integrable_eq_gt_mul2 γ γ)
      (fun n => .of_forall fun μ => ?_) (B.mem_ico_one.mono fun μ hμ => tendsto_const_nhds.congr' ?_)
    · exact (((γ.on (hA n)).2.1.coe_nnreal_real.sub γ.2.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
    · by_cases hμ : μ ∈ A n
      · simp [ImpGeZeroDivMeasurable.on, hμ, mul_self_nonneg]
      · simp [ImpGeZeroDivMeasurable.on, hμ, sq]
    · rcases h μ hμ with h | h
      · exact .of_forall fun n => by by_cases hn : μ ∈ A n <;> simp [ImpGeZeroDivMeasurable.on, hn, h]
      · exact h.mono fun n hn => by simp [ImpGeZeroDivMeasurable.on, hn]
  have root := lim.sqrt
  rw [integral_zero, Real.sqrt_zero] at root
  constructor <;> refine tendsto_iff_dist_tendsto_zero.2 (root.congr fun n => ?_)
  · rw [← (B.dist_pow_eq_integral_pow _ _).1, Real.sqrt_sq dist_nonneg]
  · rw [← (B.dist_pow_eq_integral_pow _ _).2, Real.sqrt_sq dist_nonneg]
theorem field_nrmStar (γ : ImpGeZeroDivMeasurable) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∃ n : ℤ, γ.1 μ = μ * (p : ℝ) ^ n) :
    (B.field44 γ).NrmStarOne := by
  have lim := B.zeroEq_eq_gt_field γ (fun N : ℕ => (Finset.Icc (-N : ℤ) N).measurableSet_biUnion fun n _ => γ.measurableSet_eqEq n)
    fun μ hμ => (h μ hμ).imp_right fun ⟨n, hn⟩ => (eventually_ge_atTop n.natAbs).mono fun N hN =>
      Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) hn
  exact NrmStarOne.aux332 hM (fun N => B.field_measurableSet_biUnion_eq_gt hM γ _) lim.1 lim.2
theorem field_defFact_nrmStar (γ : ImpGeZeroDivMeasurable) : (B.field44 γ.defFactPrime).NrmStarOne := B.field_nrmStar hM _ fun _ => γ.defFact_one_eq_zero
theorem field_star_one_ptEmb (γ : ImpGeZeroDivMeasurable) (s) :
    (B.field44 γ).star 1 (ptEmb p s) = (B.field44 ((γ.defEqSmulAdd.add γ.smulAddOne).smul 2)).fn203 s := by
  have smul := fun c (δ : ImpGeZeroDivMeasurable (p := p)) => B.smul c δ (δ.smul c) fun _ => rfl
  have le : ∀ {c} {δ δ' : ImpGeZeroDivMeasurable (p := p)}, (∀ μ ∈ Set.Ico (1 : ℝ) p, δ.1 μ ≤ c * δ'.1 μ) →
      Le (B.field44 δ) (c • B.field44 δ') := fun h => (B.field177 (γ' := .smul _ _) h).congr (eqv10 _) (smul _ _)
  have hW := B.add (γ.smul (p + 1)) (γ.defEqSmulAdd.smul 2) (.add _ _) fun _ => rfl
  have hW' : Eq4 (B.field44 (γ.defFactPrime.smul 2)) (B.field44 (γ.smulAddOne.smul 2)) _ :=
    B.field178 (arg49 := (γ.smul (p + 1)).add (γ.defEqSmulAdd.smul 2)) fun _ => γ.aux374
  have neImpImp : eq63 (B.field44 (γ.smulAddOne.smul 2)) (B.field44 (γ.defEqSmulAdd.smul 2)) = 0 := by
    rw [B.inner__eq]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((2 * γ.smulAddOne.1 μ : ℝ≥0) * (2 * γ.defEqSmulAdd.1 μ : ℝ≥0) : ℝ) = 0
    rw [← NNReal.coe_mul, mul_mul_mul_comm, γ.smulAdd_one_mul_defEq, mul_zero, NNReal.coe_zero]
  rw [star_one_ptEmb_eq hM (B.field_defFact_nrmStar hM γ) (B.field177 fun _ => γ.one_le_defFact_one) (le fun _ => γ.mul_le_one_mul)
    (le fun _ => γ.mul_smulAdd_one_le) (le fun μ _ => γ.mul_defEq_one_le μ) (B.zeroAnd11 _ _) neImpImp
    (aux378 hW (smul _ _) (eqv10 _) (eqv10 _)) (aux378 hW' (smul _ _) (eqv10 _) (eqv10 _))]
  exact ((B.add _ _ _ fun μ => (mul_add _ _ _).trans (add_comm _ _)).fn203 s).symm
theorem field_pow_eq_integralMul (γ : ImpGeZeroDivMeasurable) : (B.field44 γ).S ^ 2 = γ.integralMulAdd B.m := by
  rw [← VecImpCovec.one_ge_zero_smul (B.field44 γ), ← nrm_star_eq_smul hM _ 1 (ptEmb p OnePoint.infty), B.field_star_one_ptEmb hM, nrm_pow_eq_nrm_pow_div,
    ← eq519, B.inner__eq, ← integral_div]
  refine B.integral_eq_integral3 fun μ hμ => ?_
  rw [← γ.defEq_one_add_smulAdd hμ]
  change ((2 * (γ.defEqSmulAdd.1 μ + γ.smulAddOne.1 μ) : ℝ≥0) * (2 * (γ.defEqSmulAdd.1 μ + γ.smulAddOne.1 μ) : ℝ≥0) : ℝ) / 2 = _
  push_cast
  ring
private theorem compatEq_field {γ δ : ImpGeZeroDivMeasurable} (hδ : (B.field44 δ).NrmStarOne) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p,
    ((p + 1) * γ.1 μ / 2 - δ.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - ImpGeZeroDivMeasurable.eqZeroMul p (γ.1 μ) μ) ^ 2) :
    CompatEqSection (B.field44 γ) (B.field44 δ) := by
  refine ⟨B.zeroAnd11 γ δ, hδ, (sq_eq_sq₀ (zero_le_nrm _) dist_nonneg).1 ?_⟩
  change (B.field44 γ).S ^ 2 = field32 _ _ ^ 2
  have e : γ.integralMulAdd B.m = (∫ μ, ((p + 1) * γ.1 μ - 2 * δ.1 μ : ℝ) ^ 2 ∂B.m) / 2 := by
    rw [← integral_div]
    exact B.integral_eq_integral3 fun μ hμ => by rw [← h μ hμ]; ring
  rw [B.field_pow_eq_integralMul hM, field_pow_eq_add (B.zeroAnd11 γ δ), e, integral_mul_one_sub, eq519, eq519]
  ring
theorem compatEq_field_defFact (γ : ImpGeZeroDivMeasurable) : CompatEqSection (B.field44 γ) (B.field44 γ.defFactPrime) :=
  B.compatEq_field hM (B.field_defFact_nrmStar hM γ) fun _ hμ => by rw [γ.defFact_one_eq_eqZero hμ]
set_option linter.unusedSectionVars false in
theorem nrm_defEq_smulAdd_pow (γ : ImpGeZeroDivMeasurable) (i) : nrm (B.fn162 γ.defEqSmulAdd γ.smulAddOne i) ^ 2 = γ.integralMulAdd B.m / 2 := by
  rw [nrm_pow_eq_integral_one_sub_one, ImpGeZeroDivMeasurable.integralMulAdd, ← integral_div]
  exact B.integral_eq_integral3 fun μ hμ => by rw [← γ.smulAdd_one_sub_defEq hμ]; ring
theorem compatEq_field_const_defFact {l l' : ℝ≥0} (h0 : 0 < l) (h : l < l') (h' : l' < p * l) :
    CompatEqSection (B.field44 (ImpGeZeroDivMeasurable.const l).defFactPrime) (B.field44 (ImpGeZeroDivMeasurable.const l').defFactPrime) := by
  refine B.compatEq_field hM (B.field_defFact_nrmStar hM _) fun μ hμ => ?_
  have hμ0 := one_pos.trans_le hμ.1
  rw [ImpGeZeroDivMeasurable.defFact_one_eq_eqZero _ hμ, ImpGeZeroDivMeasurable.defFact_one_eq_eqZero _ hμ]
  simp only [ImpGeZeroDivMeasurable.const]
  rw [ImpGeZeroDivMeasurable.eqZero_eq_eqZero2 (t := l) h0 hμ0]
  rcases ImpGeZeroDivMeasurable.eqZero_eq_eqZero_or (p := p) (t := l) (t' := l') h0 hμ0 h h' with e | e
  · rw [e]
  · rw [e]
    ring
theorem nrm_star_infty_pow (l : ℝ≥0) (hl : 0 < l) : nrm (X.star l OnePoint.infty) ^ 2 =
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [nrm_star_eq_smul hM, ← (B.field_const_eqv_smul l).S hM, B.field_pow_eq_integralMul hM]
  simp only [ImpGeZeroDivMeasurable.integralMulAdd, ImpGeZeroDivMeasurable.const, ImpGeZeroDivMeasurable.eqZeroMul, NNReal.coe_eq_zero, hl.ne', ↓reduceIte]
end MeasureFinIsFiniteMeasureSuppIco

end CoreLib.ModP
