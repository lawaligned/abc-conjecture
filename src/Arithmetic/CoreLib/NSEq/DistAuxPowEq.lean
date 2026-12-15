module

public import Arithmetic.CoreLib.RFiltration.IffConstSubRFiltration
public import Arithmetic.CoreLib.ImpContinuousImp

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.NSEq18
universe u
open MetricCone RFiltration

section One
variable {L : Type*} [ValLattice L]

theorem integrable_eq_gt_norm_pow_lawOn (x : RFiltration L) : Integrable (fun a : ℝ => ‖a‖ ^ 2) x.lawOn := by
  simpa only [Real.norm_eq_abs, sq_abs] using (memLp_lawOn x).integrable_sq

theorem dist_aux_pow_eq (A : ℝ≥0) (x : RFiltration L) : dist x (x.aux11 A) ^ 2 = ∫ a, fn198 A a ∂x.lawOn := dist_aux_pow_eq_integral_max_abs A x

theorem comp_lawOn_eq_map {φ : ℝ → ℝ} (h : Struct34 φ) (x : RFiltration L) : (comp φ h x).lawOn = x.lawOn.map φ := by
  have hm := h.mono.measurable
  rw [lawOn, joint_comp_eq_joint_map_eq_gt, ← joint_map_eq_lawOn2 x x, Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map hm measurable_fst]
  rfl

theorem dist_comp_aux_mul {φ : ℝ → ℝ} (h : Struct34 φ) {K : ℝ≥0} (hK : ∀ a, |φ a| ≤ K * (1 + |a|)) (A : ℝ≥0)
    (x : RFiltration L) : dist (comp φ h x) ((comp φ h x).aux11 (K * (1 + A))) ≤ K * dist x (x.aux11 A) := by
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [mul_pow, dist_aux_pow_eq, dist_aux_pow_eq, comp_lawOn_eq_map,
    integral_map h.mono.measurable.aemeasurable (continuous_imp _).aestronglyMeasurable, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun a => sq_nonneg _)
    ((integrable6 (integrable_eq_gt_norm_pow_lawOn x) A).const_mul _) (ae_of_all _ fun a => ?_)
  simp only [fn198, ← mul_pow, Real.norm_eq_abs]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
  have := mul_le_mul_of_nonneg_left (le_max_left (|a| - A) 0) K.coe_nonneg
  push_cast
  linarith [hK a]

theorem aux398 {x : RFiltration L} {R : ℝ} (h₁ : const (-R) ≤ x) (h₂ : x ≤ const R) : Eq5 x R :=
  iff_const_sub_rFiltration.2 ⟨h₁, h₂⟩

theorem add10 {x y : RFiltration L} {R R' : ℝ} (hx : Eq5 x R) (hy : Eq5 y R') : Eq5 (x ⊞₂ y) (R + R') := by
  have sum : ∀ c d : ℝ, (const c : RFiltration L) ⊞₂ const d = const (c + d) := fun c d => by
    rw [const_eq_aux, ← zero_rFiltration_aux_eq, aux_eq_aux_add, zero_rFiltration_aux_eq]
  refine aux398 ?_ ?_
  · rw [neg_add, ← sum]; exact le250 (iff_const_sub_rFiltration.1 hx).1 (iff_const_sub_rFiltration.1 hy).1
  · rw [← sum]; exact le250 (iff_const_sub_rFiltration.1 hx).2 (iff_const_sub_rFiltration.1 hy).2

end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, ValLattice (L i)] {x y : ∀ i, RFiltration (L i)}

def GtZeroExistsZero (𝒰 : Ultrafilter I) (x : ∀ i, RFiltration (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).aux11 A) ≤ ε

namespace GtZeroExistsZero

theorem aux406 {R : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), Eq5 (x i) R) : GtZeroExistsZero 𝒰 x :=
  fun _ hε => ⟨R.toNNReal, h.mono fun _ hi => by
    rw [(hi.mono (Real.le_coe_toNNReal R)).aux_eq4, dist_self]; exact hε.le⟩

theorem aux474 (h : ∀ ε > 0, ∃ y, GtZeroExistsZero 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) : GtZeroExistsZero 𝒰 x := by
  intro ε hε
  obtain ⟨y, hy, imp2⟩ := h (ε / 4) (by positivity)
  obtain ⟨A, hA⟩ := hy (ε / 4) (by positivity)
  refine ⟨A, (imp2.and hA).mono fun i hi => ?_⟩
  linarith [dist_aux_le_mul_dist (x := x i) (aux323 (y i) A), dist_triangle (x i) (y i) ((y i).aux11 A),
    hi.1, hi.2]

theorem congr (hx : GtZeroExistsZero 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : GtZeroExistsZero 𝒰 y :=
  fun ε hε => (hx ε hε).imp fun _ hA => (hA.and h).mono fun _ hi => hi.2 ▸ hi.1

theorem aux461 {L' : I → Type u} [∀ i, ValLattice (L' i)] {x' : ∀ i, RFiltration (L' i)} (hx : GtZeroExistsZero 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).lawOn = (x i).lawOn) : GtZeroExistsZero 𝒰 x' := fun ε hε =>
  (hx ε hε).imp fun A hA => (hA.and h).mono fun i hi => le_trans (le_of_eq <|
    (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_aux_pow_eq_integral_max_abs, dist_aux_pow_eq_integral_max_abs, hi.2])) hi.1

theorem gtZero15 {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).lawOn = μ) : GtZeroExistsZero 𝒰 x := by
  obtain ⟨j, hj⟩ := h.exists
  intro ε hε
  obtain ⟨A, hA⟩ := (Metric.tendsto_nhds.1 (tendsto_eq_gt_aux_atTop (x j)) ε hε).exists
  refine ⟨A, h.mono fun i hi => le_trans (le_of_eq ?_) (dist_comm (x j) _ ▸ hA).le⟩
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_aux_pow_eq_integral_max_abs, dist_aux_pow_eq_integral_max_abs, hi, hj])

theorem and10 {ι : Type*} (s : Finset ι) {z : ι → ∀ i, RFiltration (L i)} (h : ∀ k ∈ s, GtZeroExistsZero 𝒰 (z k)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ s, dist (z k i) ((z k i).aux11 A) ≤ ε := by
  choose! A hA using fun k hk => h k hk (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun k hk => (hA k hk).mono fun i hi => ?_⟩
  linarith [dist_aux_le_mul_dist_aux (z k i) (Finset.le_sup (f := A) hk)]

theorem paired (hx : GtZeroExistsZero 𝒰 x) (hy : GtZeroExistsZero 𝒰 y) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I),
    dist (x i) ((x i).aux11 A) ≤ ε ∧ dist (y i) ((y i).aux11 A) ≤ ε := by
  obtain ⟨A, hA⟩ := and10 Finset.univ (z := fun b : Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy, hx]) hε
  exact ⟨A, hA.mono fun i hi => ⟨hi true (Finset.mem_univ _), hi false (Finset.mem_univ _)⟩⟩

theorem comp (hx : GtZeroExistsZero 𝒰 x) {φ : ℝ → ℝ} (h : Struct34 φ) : GtZeroExistsZero 𝒰 fun i => (x i).comp φ h := by
  obtain ⟨C, hC⟩ := h.field116
  have hK : ∀ a, |φ a| ≤ C.toNNReal * (1 + |a|) := fun a =>
    (hC a).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (by positivity))
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (C.toNNReal + 1)) (by positivity)
  refine ⟨_, hA.mono fun i hi => (dist_comp_aux_mul h hK A (x i)).trans ?_⟩
  rw [le_div_iff₀ (by positivity)] at hi
  nlinarith [dist_nonneg (x := x i) (y := (x i).aux11 A)]

theorem box (hx : GtZeroExistsZero 𝒰 x) (hy : GtZeroExistsZero 𝒰 y) : GtZeroExistsZero 𝒰 fun i => x i ⊞₂ y i := by
  refine aux474 fun ε hε => ?_
  obtain ⟨A, hA⟩ := hx.paired hy (half_pos hε)
  refine ⟨fun i => (x i).aux11 A ⊞₂ (y i).aux11 A, aux406 (.of_forall fun i =>
    add10 (aux323 _ A) (aux323 _ A)), hA.mono fun i hi => (dist_dist2 _ _ _ _).trans ?_⟩
  linarith [hi.1, hi.2]

end GtZeroExistsZero
end CoreLib.NSEq18
