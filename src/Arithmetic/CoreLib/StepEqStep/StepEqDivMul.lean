module

public import Arithmetic.CoreLib.GlobalSystem.StepEqOneIffIntegralIn
public import Arithmetic.CoreLib.RFiltration.AverageEqAverageAddAverage

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

namespace StepEqStep
variable {L : Type} [ValLattice L] {y : RFiltration L} {δ R R' : ℝ}

theorem aux241 (hy : StepEqStep y δ R) : y.Eq5 R :=
  ⟨fun _ ha => top_le_iff.1 (hy.2.1 ▸ y.anti ha), hy.2.2⟩

theorem aux406 (h : ∀ a, y.step a = y.step (δ * ⌈a / δ⌉)) (hR : y.Eq5 R) : StepEqStep y δ R :=
  ⟨h, hR.low _ le_rfl, hR.high⟩

theorem stepEq2 (hy : StepEqStep y δ R) (h : R ≤ R') : StepEqStep y δ R' :=
  ⟨hy.1, hy.aux241.low _ (neg_le_neg h), fun a ha => hy.2.2 a (h.trans_lt ha)⟩

theorem stepEq_div_mul (hδ : 0 < δ) (hy : StepEqStep y δ R) : StepEqStep y δ (⌊R / δ⌋₊ * δ) := by
  rcases le_or_gt 0 R with hR | hR
  · refine ⟨hy.1, ?_, fun a ha => ?_⟩
    · rw [← hy.2.1, hy.1 (-R), neg_div, Int.ceil_neg, ← Int.natCast_floor_eq_floor (div_nonneg hR hδ.le)]
      simp [mul_comm]
    · rw [hy.1 a]
      refine hy.2.2 _ ?_
      have h₁ : ((⌊R / δ⌋₊ : ℤ) : ℝ) < a / δ := by rwa [lt_div_iff₀ hδ]
      have h₂ : ((⌊R / δ⌋₊ : ℤ) : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast Int.lt_ceil.2 h₁
      have h₃ := Nat.lt_floor_add_one (R / δ)
      rw [gt_iff_lt, ← div_lt_iff₀' hδ]
      exact h₃.trans_le h₂
  · exact hy.stepEq2 (hR.le.trans (by positivity))

theorem range_finite2 (hδ : 0 < δ) (hy : StepEqStep y δ R) : (range y.step).Finite := by
  refine (((finite_Icc ⌈-R / δ⌉ ⌈R / δ⌉).image fun k : ℤ => y.step (δ * k)).insert ⊥ |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  rcases le_or_gt a (-R) with h₁ | h₁
  · simp [hy.aux241.low a h₁]
  rcases le_or_gt a R with h₂ | h₂
  · refine .inr (.inr ⟨⌈a / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, (hy.1 a).symm⟩) <;> gcongr
  · simp [hy.2.2 a h₂]

theorem pushforward {L' : Type} [ValLattice L'] (f : L →o L') (fn94) (ht) (hy : StepEqStep y δ R) :
    StepEqStep (RFiltration.pushforward f fn94 ht y) δ R := by
  refine ⟨fun a => congrArg f (hy.1 a), (congrArg f hy.2.1).trans ht, fun a ha => ?_⟩
  rw [RFiltration.pushforward_step_eq_step, hy.2.2 a ha]
  exact ValLattice.eq_bot10 (by rw [fn94, ValLattice.val_bot])
end StepEqStep

namespace RFiltration
variable {L : Type} [ValLattice L] {y : RFiltration L} {δ R : ℝ}

theorem stepEq_aux_sub_add (hδ : 0 < δ) (hR : y.Eq5 R) {θ : ℝ} (hθ : θ ∈ Ico 0 δ) :
    StepEqStep ((y.aux26 δ θ hδ).aux30 (-θ)) δ (R + 2 * δ) := by
  have step : ∀ a, ((y.aux26 δ θ hδ).aux30 (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := fun a => by simp
  refine .aux406 (fun a => ?_) ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [step, step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · have := Int.ceil_lt_add_one (a / δ)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
    exact (step a).trans (hR.low _ (by linarith [hθ.2]))
  · have := Int.le_ceil (a / δ)
    rw [div_le_iff₀ hδ] at this
    exact (step a).trans (hR.high _ (by linarith [hθ.1]))

theorem integral_aux_step_le (hy : (range y.step).Finite) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (hχ : ∀ a, 0 ≤ χ (y.step a)) :
    ∃ θ ∈ Ico 0 δ, ∫ a, χ ((y.aux26 δ θ hδ).step a) ≤ ∫ a, χ (y.step a) := by
  obtain ⟨R, hR⟩ := aux152 hy
  obtain ⟨r, hr⟩ := exists_nat_ge ((R + 2 * δ) / δ)
  rw [div_le_iff₀ hδ] at hr
  set g : ℝ → ℝ := fun u => χ (y.step (δ * u)) with hg
  have int : Integrable g := (integrable_eq_gt_step hy χ h₀ h₁).comp_mul_left' hδ.ne'
  set G : ℝ → ℝ := fun u => ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, g (u + i) with hG
  have h6 : ∀ i : ℤ, IntegrableOn (fun u => g (u + i)) (Ico 0 1) := fun i => (int.comp_add_right i).integrableOn
  have mean : ∫ u in Ico 0 1, G u ≤ ∫ u, g u := by
    rw [hG, integral_finsetSum _ fun i _ => h6 i]
    simp only [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact sum_le_hasSum _ (fun i _ => intervalIntegral.integral_nonneg zero_le_one fun u _ => hχ _)
      int.hasSum_intervalIntegral_comp_add_int
  obtain ⟨u, hu, le⟩ := exists_le_setAverage (μ := volume) (s := Ico (0 : ℝ) 1) (f := G) (by simp) (by simp)
    (integrable_finsetSum _ fun i _ => h6 i)
  have hθ : δ * u ∈ Ico 0 δ := ⟨mul_nonneg hδ.le hu.1, mul_lt_of_lt_one_right hδ hu.2⟩
  refine ⟨δ * u, hθ, ?_⟩
  have sum := (stepEq_aux_sub_add hδ hR hθ).integral_eq hδ χ h₀ h₁ hr
  have mulAddTheoremComm : δ * ∫ u, g u = ∫ a, χ (y.step a) := by
    rw [hg, Measure.integral_comp_mul_left (fun a => χ (y.step a)), abs_of_pos (inv_pos.2 hδ), smul_eq_mul,
      mul_inv_cancel_left₀ hδ.ne']
  simp only [aux_step_eq_step_sub] at sum
  rw [integral_sub_right_eq_self (fun a => χ ((y.aux26 δ (δ * u) hδ).step a))] at sum
  rw [setAverage_eq] at le
  rw [sum, ← mulAddTheoremComm]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (le.trans (by simpa using mean))) hδ.le
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hg, hδ.ne', mul_add]
end RFiltration

namespace DegreeFn
variable {A : GlobalSystem} (d : DegreeFn A) {y z : A.M.F} {δ R : ℝ}
include d

theorem integral_step_add_integral (hδ : 0 < δ) (hR : δ ≤ R) (r3 : A.RangeStepFinite y) (r4 : A.RangeStepFinite z) (hy : StepEqStep y δ R)
    (hz : StepEqStep z δ R) (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) (w : Nat.Primes → ℝ) (c : ℝ)
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.Struct70 S → A.Struct70 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.relInclOfToReal ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    (∫ a, χ (y.step a)) + (∫ a, χ (z.step a)) + ∑' ℓ, w ℓ * A.along ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      ∫ a, χ ((y ⊞₂ z).step a) := by
  have h := d.fn25 hδ hR r3 r4 hy hz χ h₀ w c hw e he hχ
  have hy' := hy.stepEq_div_mul hδ
  have hz' := hz.stepEq_div_mul hδ
  rw [hy'.integral_eq hδ χ h₀ h₁ le_rfl, hz'.integral_eq hδ χ h₀ h₁ le_rfl,
    (hy'.box hδ hz').integral_eq hδ χ h₀ h₁ (r := 2 * ⌊R / δ⌋₊) (by push_cast; linarith), ← mul_add,
    ← Finset.sum_add_distrib]
  exact_mod_cast h

end DegreeFn
end CoreLib
