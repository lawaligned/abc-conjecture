module

public import Arithmetic.CoreLib.ModP.NrmStarOne
import Arithmetic.CoreLib.ModP.Eqv
import Arithmetic.CoreLib.NSEq.Lemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

def ImpGeZeroDivMeasurable {p : ℕ} : Type := {γ : ℝ → ℝ≥0 // Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)}
namespace ImpGeZeroDivMeasurable
variable {p : ℕ}
theorem measurable_eq_gt_and (c : ℝ≥0) : Measurable (fun _ : ℝ => c) ∧ BddAbove ((fun _ : ℝ => c) '' Set.Ico 1 p) :=
  ⟨measurable_const, c, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
def const (c : ℝ≥0) : ImpGeZeroDivMeasurable (p := p) := ⟨fun _ => c, measurable_eq_gt_and c⟩
theorem measurable_eq_gt_one (γ γ' : ImpGeZeroDivMeasurable (p := p)) : Measurable (fun μ => γ.1 μ + γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ + γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  obtain ⟨C', hC'⟩ := γ'.2.2
  refine ⟨γ.2.1.add γ'.2.1, C + C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact add_le_add (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)
def add (γ γ' : ImpGeZeroDivMeasurable (p := p)) : ImpGeZeroDivMeasurable (p := p) := ⟨_, measurable_eq_gt_one γ γ'⟩
theorem measurable_eq_gt_mul (c : ℝ≥0) (γ : ImpGeZeroDivMeasurable (p := p)) : Measurable (fun μ => c * γ.1 μ) ∧
    BddAbove ((fun μ => c * γ.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.const_mul c, c * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact mul_le_mul_right (hC ⟨μ, hμ, rfl⟩) c
def smul (c : ℝ≥0) (γ : ImpGeZeroDivMeasurable (p := p)) : ImpGeZeroDivMeasurable (p := p) := ⟨_, measurable_eq_gt_mul c γ⟩
theorem measurable_eq_gt_one_sub_one_and (γ γ' : ImpGeZeroDivMeasurable (p := p)) : Measurable (fun μ => γ.1 μ - γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ - γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.sub γ'.2.1, C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact tsub_le_self.trans (hC ⟨μ, hμ, rfl⟩)
def defEqZeroEq (γ γ' : ImpGeZeroDivMeasurable (p := p)) : ImpGeZeroDivMeasurable (p := p) := ⟨_, measurable_eq_gt_one_sub_one_and γ γ'⟩
def eqZeroMul (p : ℕ) (t μ : ℝ) : ℝ := if t = 0 then 0 else μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉
theorem measurable_eq_gt_eqZero_one_toNNReal_and [Fact p.Prime] (γ : ImpGeZeroDivMeasurable (p := p)) : Measurable (fun μ => (eqZeroMul p (γ.1 μ) μ).toNNReal) ∧
    BddAbove ((fun μ => (eqZeroMul p (γ.1 μ) μ).toNNReal) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hγ : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
  refine ⟨Measurable.real_toNNReal ?_, p * C, ?_⟩
  · refine Measurable.ite (hγ (measurableSet_singleton 0)) measurable_const (measurable_id.mul ?_)
    exact (measurable_of_countable fun n : ℤ => (p : ℝ) ^ n).comp
      (((hγ.div measurable_id).log.div_const _).ceil)
  · rintro _ ⟨μ, hμ, rfl⟩
    have hle : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
    rw [Real.toNNReal_le_iff_le_coe, eqZeroMul]
    split_ifs with h
    · exact NNReal.coe_nonneg _
    · have h₁ := NSEq2.mem61 hp (lt_of_le_of_ne (γ.1 μ).2 (Ne.symm h)) (one_pos.trans_le hμ.1)
      exact h₁.2.le.trans (mul_le_mul_of_nonneg_left hle (by linarith))
def defFactPrime [Fact p.Prime] (γ : ImpGeZeroDivMeasurable (p := p)) : ImpGeZeroDivMeasurable (p := p) := ⟨_, measurable_eq_gt_eqZero_one_toNNReal_and γ⟩
def defEqSmulAdd [Fact p.Prime] (γ : ImpGeZeroDivMeasurable (p := p)) : ImpGeZeroDivMeasurable (p := p) := γ.defFactPrime.defEqZeroEq (γ.smul ((p + 1) / 2))
def smulAddOne [Fact p.Prime] (γ : ImpGeZeroDivMeasurable (p := p)) : ImpGeZeroDivMeasurable (p := p) := (γ.smul ((p + 1) / 2)).defEqZeroEq γ.defFactPrime
def integralMulAdd (γ : ImpGeZeroDivMeasurable (p := p)) (m : Measure ℝ) : ℝ := ∫ μ, 2 * ((p + 1) * γ.1 μ / 2 - eqZeroMul p (γ.1 μ) μ) ^ 2 ∂m
end ImpGeZeroDivMeasurable
def ZeroLtAndAbsEq (p : ℕ) (m : Measure ℝ) (l : ℝ≥0) : Prop := 0 < l ∧ m {μ | ImpGeZeroDivMeasurable.eqZeroMul p l μ = l} = 0
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}
structure MeasureFinIsFiniteMeasureSuppIco (X : VecImpCovec a) where
  m : Measure ℝ
  fin : IsFiniteMeasure m
  supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0
  field44 : ImpGeZeroDivMeasurable (p := p) → VecImpCovec a
  add : ∀ γ γ' arg49 : ImpGeZeroDivMeasurable, (∀ μ, arg49.1 μ = γ.1 μ + γ'.1 μ) → (field44 γ).Eq4 (field44 γ') (field44 arg49)
  smul : ∀ (c : ℝ≥0) (γ γ' : ImpGeZeroDivMeasurable), (∀ μ, γ'.1 μ = c * γ.1 μ) → (field44 γ').Eqv (c • field44 γ)
  inner__eq : ∀ γ γ', (field44 γ).eq63 (field44 γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m
  one : (field44 (.const 1)).Eqv X
  setImpGeOne : ∀ (I : Set ℝ) (γ : ImpGeZeroDivMeasurable), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (field44 γ).NrmStarOne
namespace MeasureFinIsFiniteMeasureSuppIco
open VecImpCovec NSEq20
variable {X : VecImpCovec a} (B : MeasureFinIsFiniteMeasureSuppIco X)
theorem zeroAnd11 (γ γ') : ZeroAndZero (B.field44 γ) (B.field44 γ') := (B.add γ γ' (γ.add γ') fun _ => rfl).1
theorem field_const_eqv_smul (l : ℝ≥0) : (B.field44 (.const l)).Eqv (l • X) :=
  eqv3 (B.smul l (.const 1) (.const l) fun _ => (mul_one l).symm) (eqv_smul B.one l)
theorem mem_ico_one : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.supp
theorem integral_eq_integral3 {f g : ℝ → ℝ} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = g μ) :
    ∫ μ, f μ ∂B.m = ∫ μ, g μ ∂B.m := integral_congr_ae (B.mem_ico_one.mono h)
theorem memLp5 (γ : ImpGeZeroDivMeasurable (p := p)) : MemLp (fun μ => (γ.1 μ : ℝ)) 2 B.m := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  refine .of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (B.mem_ico_one.mono fun μ hμ => ?_)
  rw [NNReal.norm_eq]
  exact hC ⟨μ, hμ, rfl⟩
theorem integrable_eq_gt_mul2 (γ γ' : ImpGeZeroDivMeasurable (p := p)) : Integrable (fun μ => (γ.1 μ * γ'.1 μ : ℝ)) B.m :=
  (B.memLp5 γ).integrable_mul (B.memLp5 γ')
theorem integral_mul_one_sub (s t : ℝ) (γ γ' : ImpGeZeroDivMeasurable (p := p)) : ∫ μ, (s * γ.1 μ - t * γ'.1 μ : ℝ) ^ 2 ∂B.m =
    s ^ 2 * eq63 (B.field44 γ) (B.field44 γ) + t ^ 2 * eq63 (B.field44 γ') (B.field44 γ') -
      2 * s * t * eq63 (B.field44 γ) (B.field44 γ') := by
  have h₁ := (B.integrable_eq_gt_mul2 γ γ).const_mul (s ^ 2)
  have h₂ := (B.integrable_eq_gt_mul2 γ' γ').const_mul (t ^ 2)
  have h₃ := (B.integrable_eq_gt_mul2 γ γ').const_mul (2 * s * t)
  simp only [B.inner__eq, ← integral_const_mul]
  rw [← integral_add h₁ h₂]
  exact (B.integral_eq_integral3 fun μ _ => by ring).trans (integral_sub (h₁.add h₂) h₃)
theorem integral_sub_pow (γ γ' : ImpGeZeroDivMeasurable (p := p)) : ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m =
    eq63 (B.field44 γ) (B.field44 γ) + eq63 (B.field44 γ') (B.field44 γ') - 2 * eq63 (B.field44 γ) (B.field44 γ') := by
  simpa using B.integral_mul_one_sub 1 1 γ γ'
theorem dist_pow_eq_integral_pow (γ γ') : dist ((B.field44 γ).f 0) ((B.field44 γ').f 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m ∧
    dist ((B.field44 γ).h 0) ((B.field44 γ').h 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  rw [dist_zero_eq_dist_zero (B.zeroAnd11 γ γ'), dist_zero_pow_eq, integral_sub_pow, and_self]
theorem eqv_field {γ γ' : ImpGeZeroDivMeasurable} (h : γ.1 =ᵐ[B.m] γ'.1) : Eqv (B.field44 γ) (B.field44 γ') := by
  refine eqv5 (B.zeroAnd11 γ γ') (le_of_eq ?_)
  rw [← integral_sub_pow]
  exact integral_eq_zero_of_ae (h.mono fun μ hμ => by simp [hμ])
theorem field178 {γ γ' arg49 : ImpGeZeroDivMeasurable} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, arg49.1 μ = γ.1 μ + γ'.1 μ) :
    Eq4 (B.field44 γ) (B.field44 γ') (B.field44 arg49) :=
  aux378 (B.add γ γ' (γ.add γ') fun _ => rfl) (eqv10 _) (eqv10 _)
    (B.eqv_field (B.mem_ico_one.mono fun μ hμ => (h μ hμ).symm))
theorem eqv_field_smul_field {c : ℝ≥0} {γ γ' : ImpGeZeroDivMeasurable} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ'.1 μ = c * γ.1 μ) :
    Eqv (B.field44 γ') (c • B.field44 γ) :=
  eqv3 (B.eqv_field (γ' := γ.smul c) (B.mem_ico_one.mono h)) (B.smul c γ _ fun _ => rfl)
theorem field177 {γ γ' : ImpGeZeroDivMeasurable} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ ≤ γ'.1 μ) : Le (B.field44 γ) (B.field44 γ') :=
  ⟨B.field44 (γ'.defEqZeroEq γ), B.field178 fun μ hμ => (add_tsub_cancel_of_le (h μ hμ)).symm⟩
def fn162 (γ γ' : ImpGeZeroDivMeasurable (p := p)) (i : ℕ) : M.F := (B.field44 γ).f i ⊞₂ (B.field44 γ').h i
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem inner__eq5 {A C : VecImpCovec a} (h : ZeroAndZero A C) (i : ℕ) : inner_ (A.f i) (C.h i) = -eq63 A C := by
  rw [h.inner__eq_sub (isFinCovec_coordFn i) (ne_zero12 i), ite_eq_right (by simp)]
theorem opposite17 (γ γ' i) : RFiltration.Opposite (B.fn162 γ γ' i) (B.fn162 γ' γ i) := by
  have hc := B.zeroAnd11 γ γ'
  have opposite2 : ∀ A : VecImpCovec a, RFiltration.Opposite (A.f i) (A.h i) := fun A => A.aux482 (isFinCovec_coordFn i) (by simp)
  rw [RFiltration.Opposite, fn162, fn162, eq70 ((B.field44 γ').f i)]
  refine (aux447 (opposite2 _).symm (opposite2 _) ?_ ?_).1
  · rw [Struct39, inner__eq5 hc, hc.inner__eq3 (ne_zero12 i), neg_add_cancel]
  · rw [Struct39, hc.inner__eq4 (isFinCovec_coordFn i), inner__eq_inner_, inner__eq5 hc.symm, eq535, add_neg_cancel]
theorem nrm_pow_eq_integral_one_sub_one (γ γ' i) : nrm (B.fn162 γ γ' i) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  rw [fn162, nrm_pow_eq_nrm_pow_add_nrm, nrm_eq2 _ (ne_zero12 i), nrm_eq_nrm6 _ (isFinCovec_coordFn i), inner__eq5 (B.zeroAnd11 γ γ'), integral_sub_pow,
    eq519, eq519]
  ring
variable [IsAlgClosed K] (hM : M.totalOf = 1)
private def fn164 {b : SysAction (GLfin p) N} (Φ : VecImpCovec a → VecImpCovec b) (eqv : ∀ {A C}, Eqv A C → Eqv (Φ A) (Φ C))
    (sum : ∀ {A C D}, Eq4 A C D → Eq4 (Φ A) (Φ C) (Φ D)) (smul : ∀ (c : ℝ≥0) A, Φ (c • A) = c • Φ A)
    (eq260 : ∀ {A C}, ZeroAndZero A C → eq63 (Φ A) (Φ C) = eq63 A C) (field124 : ∀ {A}, A.NrmStarOne → (Φ A).NrmStarOne) :
    MeasureFinIsFiniteMeasureSuppIco (Φ X) where
  m := B.m
  fin := B.fin
  supp := B.supp
  field44 γ := Φ (B.field44 γ)
  add γ γ' arg49 h := sum (B.add γ γ' arg49 h)
  smul c γ γ' h := smul c _ ▸ eqv (B.smul c γ γ' h)
  inner__eq γ γ' := (eq260 (B.zeroAnd11 γ γ')).trans (B.inner__eq γ γ')
  one := eqv B.one
  setImpGeOne I γ h := field124 (B.setImpGeOne I γ h)
include hM in
theorem eq491 (i : HomTov747052DimOf a b) :
    ∃ B' : MeasureFinIsFiniteMeasureSuppIco (X.fn266 i), B'.m = B.m ∧ ∀ γ, B'.field44 γ = (B.field44 γ).fn266 i :=
  ⟨B.fn164 (·.fn266 i) (fun h => ⟨congrArg i.unit2 h.1, congrArg i.unit2 h.2⟩)
    (fun h => ⟨(zeroAnd_iff_zeroAnd2 i).2 h.1, (congrArg i.unit2 h.2.1).trans (eq551 _ _ _ _),
      (congrArg i.unit2 h.2.2).trans (eq551 _ _ _ _)⟩)
    (smul_eq_smul37 i) (fun _ => inner__eq_inner_15 _ (i.dimOf Unit) _ _) (nrmStar_iff_nrmStar hM i).2, rfl, fun _ => rfl⟩
include hM in
theorem and_eq : ∃ B' : MeasureFinIsFiniteMeasureSuppIco X.aux44, B'.m = B.m ∧ ∀ γ, B'.field44 γ = (B.field44 γ).aux44 :=
  ⟨B.fn164 VecImpCovec.aux44 (fun h => ⟨by simpa using h.2, by simpa using h.1⟩)
    (fun h => ⟨h.1.aux44, by simpa using h.2.2, by simpa using h.2.1⟩) smul_aux_eq_smul
    (fun h => by rw [eq63, eq487, eq487, h.inner__eq4 (isFinCovec_coordFn 0)]) (NrmStarOne.aux44 hM), rfl, fun _ => rfl⟩
include hM in
theorem aux180 (ι) : ∃ B' : MeasureFinIsFiniteMeasureSuppIco (X.eq52 ι), B'.m = B.m ∧ ∀ γ, B'.field44 γ = (B.field44 γ).eq52 ι :=
  ⟨B.fn164 (·.eq52 ι) (fun h => ⟨by simpa using h.F (ne_zero12 _), by simpa using h.H (isFinCovec_coordFn _)⟩)
    (fun h => ⟨h.1.eq52 ι, by simpa using h.F (ne_zero12 _), by simpa using h.H (isFinCovec_coordFn _)⟩)
    (fun c A => smul_eq_smul32 c A ι) (fun h => by rw [eq63, eq436, eq436, h.inner__eq3 (ne_zero12 _)])
    (fun h => h.eq52 hM ι), rfl, fun _ => rfl⟩
def map (i : HomTov747052DimOf a b) : MeasureFinIsFiniteMeasureSuppIco (X.fn266 i) := (B.eq491 hM i).choose
def aux44 : MeasureFinIsFiniteMeasureSuppIco X.aux44 := (B.and_eq hM).choose
def eq52 (ι : ℕ ↪ ℕ) : MeasureFinIsFiniteMeasureSuppIco (X.eq52 ι) := (B.aux180 hM ι).choose
@[simp] theorem map_eq8 (i : HomTov747052DimOf a b) : (B.map hM i).m = B.m := (B.eq491 hM i).choose_spec.1
@[simp] theorem map_field_eq_field (i : HomTov747052DimOf a b) (γ) : (B.map hM i).field44 γ = (B.field44 γ).fn266 i :=
  (B.eq491 hM i).choose_spec.2 γ
@[simp] theorem aux_eq10 : (B.aux44 hM).m = B.m := (B.and_eq hM).choose_spec.1
@[simp] theorem aux_field_eq_field (γ) : (B.aux44 hM).field44 γ = (B.field44 γ).aux44 := (B.and_eq hM).choose_spec.2 γ
@[simp] theorem eq483 (ι) : (B.eq52 hM ι).m = B.m := (B.aux180 hM ι).choose_spec.1
@[simp] theorem field_eq_field2 (ι γ) : (B.eq52 hM ι).field44 γ = (B.field44 γ).eq52 ι := (B.aux180 hM ι).choose_spec.2 γ
end MeasureFinIsFiniteMeasureSuppIco

end CoreLib.ModP
