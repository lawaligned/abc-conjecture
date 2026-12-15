module

public import Arithmetic.CoreLib.ModP.ImpGeZeroDivMeasurable
public import Arithmetic.CoreLib.ModP.ZeroZModOnePointZMod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity VecImpCovec NSNeImpNe
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem ImpGeZeroDivMeasurable.memLp5 (γ : ImpGeZeroDivMeasurable (p := p)) {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    MemLp (fun μ => (γ.1 μ : ℝ)) 2 m := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine MemLp.of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (mem_of_superset h fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩

variable {M : FinSystem.{0} K} {a : SysAction (GLfin p) M}
theorem VecImpCovec.ZeroAndZero.dist_pow_eq_div {X Y : VecImpCovec a} (h : ZeroAndZero X Y) (s) :
    dist (X.fn203 s) (Y.fn203 s) ^ 2 = dist (X.f 0) (Y.f 0) ^ 2 / 2 := by
  rw [dist_pow_eq_pow_add, dist_pow_eq_pow_add, nrm_pow_eq_nrm_pow_div, nrm_pow_eq_nrm_pow_div, h.inner__eq_div2]
  ring

namespace MeasureFinIsFiniteMeasureSuppIco
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : VecImpCovec a} (B : MeasureFinIsFiniteMeasureSuppIco X)
def variableOnePointZMod (γ γ' : ImpGeZeroDivMeasurable (p := p)) (s t : OnePoint (ZMod p)) : M.F := (B.field44 γ).fn203 s ⊞₂ (B.field44 γ').fn203 t
variable {s t u : OnePoint (ZMod p)}
theorem field_add_eq_field3 (γ δ : ImpGeZeroDivMeasurable) (s) : (B.field44 (γ.add δ)).fn203 s = (B.field44 γ).fn203 s ⊞₂ (B.field44 δ).fn203 s :=
  (B.add γ δ _ fun _ => rfl).fn203 s
theorem smul_eq_smul29 (c : ℝ≥0) (γ : ImpGeZeroDivMeasurable) (s) : (B.field44 (γ.smul c)).fn203 s = c • (B.field44 γ).fn203 s := by
  rw [(B.smul c γ _ fun _ => rfl).fn203, VecImpCovec.smul_eq_smul29]
theorem variableOne_const_zero_eq (γ : ImpGeZeroDivMeasurable) (s t) : B.variableOnePointZMod γ (.const 0) s t = (B.field44 γ).fn203 s := by
  rw [variableOnePointZMod, (B.field_const_eqv_smul 0).fn203, VecImpCovec.smul_eq_smul29, MetricCone.zero_ge_zero_smul, zero_eq]
theorem variableOne_eq_variableOne2 (γ γ' : ImpGeZeroDivMeasurable) (s t) : B.variableOnePointZMod γ' γ s t = B.variableOnePointZMod γ γ' t s := eq70 _ _
theorem variableOne_smul_eq_smul (c : ℝ≥0) (γ γ' : ImpGeZeroDivMeasurable) (s t) : B.variableOnePointZMod (γ.smul c) (γ'.smul c) s t = c • B.variableOnePointZMod γ γ' s t := by
  rw [variableOnePointZMod, smul_eq_smul29, smul_eq_smul29, ← smul_eq_smul, variableOnePointZMod]
theorem variableOne_add_eq_variableOne (h : s ≠ t) (γ γ' δ δ' : ImpGeZeroDivMeasurable) :
    B.variableOnePointZMod (γ.add δ) (γ'.add δ') s t = B.variableOnePointZMod γ γ' s t ⊞₂ B.variableOnePointZMod δ δ' s t := by
  rw [variableOnePointZMod, field_add_eq_field3, field_add_eq_field3, Struct39.eq368 ((B.field44 δ).opposite13 h) ((B.field44 δ').opposite13 h.symm)
    (struct58 (B.zeroAnd11 _ _) h) (struct60 (B.zeroAnd11 _ _) h) (struct60 (B.zeroAnd11 _ _) h.symm)
    (struct58 (B.zeroAnd11 _ _) h.symm) (struct60 (B.zeroAnd11 _ _) h.symm), variableOnePointZMod, variableOnePointZMod]
private theorem variableOne_field_eq_field (h : s ≠ t) (γ γ' δ' : ImpGeZeroDivMeasurable) :
    B.variableOnePointZMod γ γ' s t ⊞₂ ((B.field44 δ').fn203 s ⊞₂ (B.field44 γ').fn203 s) = (B.field44 (γ.add δ')).fn203 s := by
  rw [variableOnePointZMod, field_add_eq_field3, Struct39.eq442 ((B.field44 γ').opposite13 h.symm) (struct60 (B.zeroAnd11 _ _) h.symm)
    (struct60 (B.zeroAnd11 _ _) h.symm)]
theorem dist_variableOne_pow_eq (h : s ≠ t) (γ γ' δ δ' : ImpGeZeroDivMeasurable) : dist (B.variableOnePointZMod γ γ' s t) (B.variableOnePointZMod δ δ' s t) ^ 2 =
    (∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂B.m) / 2 := by
  have opposite2 := (B.field44 (δ'.add γ')).opposite13 h
  have par : ∀ η η', Struct39 ((B.field44 (δ'.add γ')).fn203 s) ((B.field44 (δ'.add γ')).fn203 t) (B.variableOnePointZMod η η' s t) :=
    fun η η' => Struct39.box opposite2 (struct58 (B.zeroAnd11 _ _) h) (struct60 (B.zeroAnd11 _ _) h)
  rw [← Struct39.dist_dist2 opposite2 (par γ γ') (par δ δ'), field_add_eq_field3, B.variableOne_field_eq_field h, eq70 ((B.field44 δ').fn203 s),
    B.variableOne_field_eq_field h, (B.zeroAnd11 _ _).dist_pow_eq_div, (B.dist_pow_eq_integral_pow _ _).1]
  congr 2 with μ
  simp only [ImpGeZeroDivMeasurable.add, NNReal.coe_add]
  ring
theorem dist_variableOne_lt (h : s ≠ t) {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (le : B.m ≤ m)
    {γ γ' δ δ' : ImpGeZeroDivMeasurable} {ε : ℝ} (hε : 0 < ε)
    (imp2 : ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε ^ 2) :
    dist (B.variableOnePointZMod γ γ' s t) (B.variableOnePointZMod δ δ' s t) < ε := by
  have mono := integral_mono_measure le (.of_forall fun _ => sq_nonneg _)
    (((γ.memLp5 hm).sub (γ'.memLp5 hm)).sub ((δ.memLp5 hm).sub (δ'.memLp5 hm))).integrable_sq
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [B.dist_variableOne_pow_eq h]
  exact (div_lt_iff₀ two_pos).2 ((mono.trans_lt imp2).trans (by nlinarith [sq_pos_of_pos hε]))
theorem variableOne_eq_variableOne (h : s ≠ t) {γ γ' δ δ' : ImpGeZeroDivMeasurable} (e : ∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) :
    B.variableOnePointZMod γ γ' s t = B.variableOnePointZMod δ δ' s t := by
  have zero : ∀ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 = 0 := fun μ => by
    have : (γ.1 μ + δ'.1 μ : ℝ) = δ.1 μ + γ'.1 μ := by exact_mod_cast e μ
    exact pow_eq_zero_iff two_ne_zero |>.2 (by linarith)
  have := B.dist_variableOne_pow_eq h γ γ' δ δ'
  simp only [zero, integral_zero, zero_div] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
theorem variableOne_eq_ge_zero (hst : s ≠ t) (h6 : s ≠ u) (htu : t ≠ u) (γ γ' : ImpGeZeroDivMeasurable) :
    B.variableOnePointZMod γ γ' s t ⊞₂ B.variableOnePointZMod γ γ' s u = (2 : ℝ≥0) • (B.field44 (γ.defEqZeroEq γ')).fn203 s := by
  have diff : ∀ μ, γ.1 μ + (γ'.defEqZeroEq γ).1 μ = (γ.defEqZeroEq γ').1 μ + γ'.1 μ := fun μ => by
    change γ.1 μ + (γ'.1 μ - γ.1 μ) = γ.1 μ - γ'.1 μ + γ'.1 μ
    rw [add_tsub_eq_max, tsub_add_eq_max]
  have neImpImp : eq63 (B.field44 (γ.defEqZeroEq γ')) (B.field44 (γ'.defEqZeroEq γ)) = 0 := by
    rw [B.inner__eq]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((γ.1 μ - γ'.1 μ : ℝ≥0) : ℝ) * (γ'.1 μ - γ.1 μ : ℝ≥0) = 0
    rcases le_total (γ.1 μ) (γ'.1 μ) with le | le <;> simp [tsub_eq_zero_of_le le]
  have par : Struct39 ((B.field44 (γ'.defEqZeroEq γ)).fn203 t) ((B.field44 (γ'.defEqZeroEq γ)).fn203 u) ((B.field44 (γ.defEqZeroEq γ')).fn203 s) := by
    rw [Struct39, (B.zeroAnd11 _ _).inner__eq_zero26 neImpImp, (B.zeroAnd11 _ _).inner__eq_zero26 neImpImp, add_zero]
  rw [B.variableOne_eq_variableOne hst diff, B.variableOne_eq_variableOne h6 diff, variableOnePointZMod, variableOnePointZMod,
    Struct39.eq442 ((B.field44 _).opposite13 htu) par par, ← one_add_one_eq_two, ← smul_eq_add_smul5, _root_.one_smul]
end MeasureFinIsFiniteMeasureSuppIco

end CoreLib.ModP
