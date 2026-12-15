module

public import Arithmetic.CoreLib.RFiltration.AverageEqAverageAddAverage

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace RFiltration
variable {L : Type*} [ValLattice L] {x : RFiltration L}

theorem integralIoi_indic_eq {χ : L → ℝ} (h₀ : χ ⊥ = 0) (S : L) : integralIoiZeroStepAdd χ (indic S) = χ S := by
  have pos : ∫ a in Ioi (0 : ℝ), χ ((indic S).step a) = ∫ _ in Ioc (0 : ℝ) 1, χ S := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun a ha => ?_).trans (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_)
    · rw [indic_step_eq_bot S (not_le.1 fun h => ha.2 ⟨ha.1, h⟩), h₀]
    · rw [indic_step_eq S ha.1 ha.2]
  have neg : ∫ a in Iic (0 : ℝ), (χ ((indic S).step a) - χ ⊤) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => by rw [indic_step_eq_top S ha, sub_self]
  rw [integralIoiZeroStepAdd, pos, neg]
  simp

theorem integralIoi_pushforward_eq_integralIoi {L' : Type*} [ValLattice L'] (f : L →o L') (fn94 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (χ : L' → ℝ) (x : RFiltration L) : integralIoiZeroStepAdd χ (pushforward f fn94 ht x) = integralIoiZeroStepAdd (fun S => χ (f S)) x := by
  simp only [integralIoiZeroStepAdd, pushforward_step_eq_step, ht]

theorem range_pushforward_step_finite {L' : Type*} [ValLattice L'] (f : L →o L') (fn94 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (hx : (range x.step).Finite) : (range (pushforward f fn94 ht x).step).Finite :=
  (hx.image f).subset (range_subset_iff.2 fun a => mem_image_of_mem f (mem_range_self a))

variable (hx : (range x.step).Finite)
include hx

theorem integrableOn_eq_gt_step (χ : L → ℝ) {s : Set ℝ} (hs : volume s ≠ ∞) :
    IntegrableOn (fun a => χ (x.step a)) s := by
  classical
  have split : (fun a => χ (x.step a)) = fun a => ∑ S ∈ hx.toFinset, (x.step ⁻¹' {S}).indicator (fun _ => χ S) a := by
    funext a
    rw [Finset.sum_eq_single (x.step a) (fun S _ hS => indicator_of_notMem (fun h => hS h.symm) _) (by simp),
      indicator_of_mem (by exact rfl)]
  rw [split]
  exact integrable_finsetSum _ fun S _ => (integrableOn_const hs).indicator
    (ordConnected_singleton.preimage_anti x.anti).measurableSet

theorem integrableOn_eq_gt_step_ioi_zero {χ : L → ℝ} (h₀ : χ ⊥ = 0) : IntegrableOn (fun a => χ (x.step a)) (Ioi 0) := by
  obtain ⟨R, hR⟩ := aux152 hx
  refine (integrableOn_eq_gt_step hx χ (s := Ioc 0 R) measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero
    measurableSet_Ioi fun a ha => ?_
  rw [hR.high a (not_le.1 fun h => ha.2 ⟨ha.1, h⟩), h₀]

theorem integrableOn_eq_gt_step_sub_top_iic (χ : L → ℝ) : IntegrableOn (fun a => χ (x.step a) - χ ⊤) (Iic 0) := by
  obtain ⟨R, hR⟩ := aux152 hx
  refine (integrableOn_eq_gt_step hx (fun S => χ S - χ ⊤) (s := Ioc (-(R : ℝ)) 0)
    measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero measurableSet_Iic fun a ha => ?_
  rw [hR.low a (not_lt.1 fun h => ha.2 ⟨h, ha.1⟩), sub_self]

theorem integralIoi_eq_gt_sub_eq_integralIoi_sub {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    integralIoiZeroStepAdd (fun S => χ S - ψ S) x = integralIoiZeroStepAdd χ x - integralIoiZeroStepAdd ψ x := by
  simp only [integralIoiZeroStepAdd, sub_sub_sub_comm (χ _) (ψ _) (χ ⊤)]
  rw [integral_sub (integrableOn_eq_gt_step_ioi_zero hx h₀) (integrableOn_eq_gt_step_ioi_zero hx h₀'),
    integral_sub (integrableOn_eq_gt_step_sub_top_iic hx χ) (integrableOn_eq_gt_step_sub_top_iic hx ψ)]
  ring

theorem integralIoi_eq_gt_sum {ι : Type*} (s : Finset ι) {χ : ι → L → ℝ} (h₀ : ∀ i, χ i ⊥ = 0) :
    integralIoiZeroStepAdd (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, integralIoiZeroStepAdd (χ i) x := by
  simp only [integralIoiZeroStepAdd, ← Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [integral_finsetSum _ fun i _ => integrableOn_eq_gt_step_ioi_zero hx (h₀ i),
    integral_finsetSum _ fun i _ => integrableOn_eq_gt_step_sub_top_iic hx (χ i)]

theorem integralIoi_eq_integral_step {χ : L → ℝ} (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) : integralIoiZeroStepAdd χ x = ∫ a, χ (x.step a) := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) (integrable_eq_gt_step hx χ h₀ h₁), compl_Ioi, integralIoiZeroStepAdd]
  simp only [h₁, sub_zero]

theorem integralIoi_le_integralIoi {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) (h₁ : χ ⊤ = ψ ⊤)
    (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) : integralIoiZeroStepAdd χ x ≤ integralIoiZeroStepAdd ψ x := by
  rw [← sub_nonneg, ← integralIoi_eq_gt_sub_eq_integralIoi_sub hx h₀' h₀, integralIoi_eq_integral_step hx (by rw [h₀, h₀', sub_zero]) (by rw [h₁, sub_self])]
  exact integral_nonneg fun a => sub_nonneg.2 (le a)

end RFiltration
end CoreLib
