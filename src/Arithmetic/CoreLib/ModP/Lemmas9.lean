module

public import Arithmetic.CoreLib.ModP.ImpGeZeroDivMeasurable
import Arithmetic.CoreLib.ModP.RealIciEqRealIciAddOne
import Arithmetic.CoreLib.ModP.TendstoEqGtMulAdd
import Arithmetic.CoreLib.ModP.LiftIcoSubOne

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable {p : ℕ} [Fact p.Prime]
theorem eq349 {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (e : ∀ l : ℝ≥0, 0 < l → (ImpGeZeroDivMeasurable.const (p := p) l).integralMulAdd m = (ImpGeZeroDivMeasurable.const (p := p) l).integralMulAdd m') : m = m' :=
  NSClosed2.eq349 h h' e
theorem ge_zero_abs_not_zeroLt_countable (m : Measure ℝ) [IsFiniteMeasure m] : {l : ℝ≥0 | ¬ZeroLtAndAbsEq p m l}.Countable :=
  NSClosed2.ge_zero_abs_not_zeroLt_countable m
theorem tendsto_ge_zero_eq_gt_const_add (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {l : ℝ≥0}
    (hl : ZeroLtAndAbsEq p m l) (γ : ImpGeZeroDivMeasurable (p := p)) :
    Tendsto (fun ε : ℝ≥0 => (((ImpGeZeroDivMeasurable.const l).add (γ.smul ε)).integralMulAdd m + ((ImpGeZeroDivMeasurable.const l).defEqZeroEq (γ.smul ε)).integralMulAdd m -
      2 * (ImpGeZeroDivMeasurable.const (p := p) l).integralMulAdd m) / ε) (𝓝[>] 0) (𝓝 0) :=
  NSClosed2.tendsto_ge_zero_eq_gt_const_add m h hl γ
theorem aux270 (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (R : ImpGeZeroDivMeasurable (p := p) → ImpGeZeroDivMeasurable (p := p) → Prop)
    (congr : ∀ γ γ' δ δ', (∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) → R γ γ' → R δ δ')
    (add : ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ'))
    (smul : ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)) (neg : ∀ γ γ', R γ γ' → R γ' γ)
    (pos : ∀ γ γ', R γ γ' → R (γ.defEqZeroEq γ') (.const 0))
    (lim : ∀ γ γ', (∀ ε > 0, ∃ δ δ', R δ δ' ∧
      ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε) → R γ γ')
    (one : R (.const 1) (.const 0))
    (star : ∀ l, 0 < l → R ((ImpGeZeroDivMeasurable.const l).defEqSmulAdd.add (ImpGeZeroDivMeasurable.const l).smulAddOne) (.const 0)) (γ γ') : R γ γ' :=
  lim γ γ' fun _ hε => NSClosed2.Closed2.aux85 ⟨add, smul, neg, pos, one, star⟩ h γ γ' hε

end CoreLib.ModP
