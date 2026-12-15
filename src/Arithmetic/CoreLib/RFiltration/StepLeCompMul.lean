module

public import Arithmetic.CoreLib.RFiltration.StepLeStepAdd

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace RFiltration
open MetricCone
variable {L : Type*} [ValLattice L]

theorem Struct34.aux166 {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (h : ∀ a, |φ a| ≤ C) : Struct34 φ :=
  ⟨mono, C, fun a => (h a).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h a)) (by simp))⟩

theorem struct_eq_gt_mul2 (t : ℝ≥0) : Struct34 fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by simp) t.2⟩

theorem smul_eq_add_smul2 (x V : RFiltration L) (s t : ℝ≥0) : x ⊞₂ s • V ⊞₂ t • V = x ⊞₂ (s + t) • V := by
  have e : ((fun a => (t : ℝ) * a) + fun a => (s : ℝ) * a) = fun a => ((s + t : ℝ≥0) : ℝ) * a := by
    funext a; simp only [Pi.add_apply, NNReal.coe_add]; ring
  rw [eq70, eq70 x, eq70 x, smul_eq_comp t (struct_eq_gt_mul2 t), smul_eq_comp s (struct_eq_gt_mul2 s),
    comp_eq_comp_add2 _ _ _ _ (e ▸ struct_eq_gt_mul2 (s + t)), smul_eq_comp (s + t) (struct_eq_gt_mul2 _)]
  simp only [e]

theorem dist_smul_le_dist_comp {φ : ℝ → ℝ} (hφ : Struct34 φ) {K : ℝ≥0} (h : Monotone fun a => K * a - φ a) (V x y : RFiltration L) :
    dist (x ⊞₂ K • V) (y ⊞₂ K • V) ≤ dist (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) := by
  have hρ : Struct34 fun a => K * a - φ a := by
    obtain ⟨C, hC⟩ := hφ.field116
    obtain ⟨C', hC'⟩ := (struct_eq_gt_mul2 K).field116
    exact ⟨h, C' + C, fun a => (abs_sub _ _).trans (by linarith [hC a, hC' a])⟩
  have e : (fun a => K * a - φ a) + φ = fun a => (K : ℝ) * a := by funext a; simp
  have split : ∀ z : RFiltration L, z ⊞₂ K • V = comp _ hρ V ⊞₂ (z ⊞₂ comp φ hφ V) := fun z => by
    rw [eq70 z (comp φ hφ V), comp_eq_comp_add2 _ _ _ _ (e ▸ struct_eq_gt_mul2 K), eq70 z,
      smul_eq_comp K (struct_eq_gt_mul2 K)]
    simp only [e]
  rw [split x, split y]
  simpa only [dist_self, zero_add] using dist_dist2 (comp _ hρ V) _ (comp _ hρ V) _

def fn196 (s : Finset ℝ) (ρ : ℝ≥0) (a : ℝ) : ℝ := ∑ g ∈ s, if g ≤ a then (ρ : ℝ) else 0
def sumMemMul (s : Finset ℝ) (ρ : ℝ≥0) (n : ℕ) (a : ℝ) : ℝ := ∑ g ∈ s, ρ * max 0 (min 1 (n * (a - g) + 1))

variable (s : Finset ℝ) (ρ : ℝ≥0)

theorem monotone13 : Monotone (fn196 s ρ) := fun a b h => Finset.sum_le_sum fun g _ => by
  split_ifs with h₁ h₂ <;> first | rfl | exact absurd (h₁.trans h) h₂ | exact ρ.2

theorem abs_le_card_mul (a : ℝ) : |fn196 s ρ a| ≤ s.card * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun g _ => ?_).trans_eq (by simp))
  split_ifs <;> simp

theorem struct45 : Struct34 (fn196 s ρ) := .aux166 (monotone13 s ρ) (abs_le_card_mul s ρ)

theorem add_le7 {g a : ℝ} (hg : g ∈ s) (h : a < g) : fn196 s ρ a + ρ ≤ fn196 s ρ g := by
  classical
  rw [fn196, fn196, ← Finset.add_sum_erase s _ hg, ← Finset.add_sum_erase s _ hg, ite_eq_right h.not_ge,
    ite_eq_left le_rfl]
  have := monotone13 (s.erase g) ρ h.le
  simp only [fn196] at this
  linarith

theorem abs_sumMem_abs_le (n : ℕ) (a : ℝ) : |sumMemMul s ρ n a| ≤ s.card * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun g _ => ?_).trans_eq (by simp))
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right ρ.2 (max_le zero_le_one (min_le_left _ _))

theorem struct_sumMem (n : ℕ) : Struct34 (sumMemMul s ρ n) :=
  .aux166 (fun a b h => Finset.sum_le_sum fun g _ => by gcongr) (abs_sumMem_abs_le s ρ n)

theorem monotone_eq_gt_card (n : ℕ) : Monotone fun a => ((s.card * (ρ * n) : ℝ≥0) : ℝ) * a - sumMemMul s ρ n a := by
  intro a b h
  have projIccZeroOne : ∀ u v : ℝ, u ≤ v → max 0 (min 1 v) - max 0 (min 1 u) ≤ v - u := fun u v huv => by
    simp only [max_def, min_def]; split_ifs <;> linarith
  have : sumMemMul s ρ n b - sumMemMul s ρ n a ≤ ∑ _g ∈ s, (ρ : ℝ) * (n * (b - a)) := by
    rw [sumMemMul, sumMemMul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left ((projIccZeroOne _ _ (by gcongr)).trans_eq (by ring)) ρ.2
  simp only [Finset.sum_const, nsmul_eq_mul] at this
  push_cast
  linarith

theorem tendsto_eq_gt_sumMem (a : ℝ) : Tendsto (fun n => sumMemMul s ρ n a) atTop (𝓝 (fn196 s ρ a)) := by
  refine tendsto_finsetSum s fun g _ => tendsto_const_nhds.congr' ?_
  split_ifs with h
  · refine .of_forall fun n => ?_
    have : (0 : ℝ) ≤ n * (a - g) := by have := sub_nonneg.2 h; positivity
    simp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  · have neg : a - g < 0 := by linarith
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg neg).eventually_le_atBot (-1)] with n hn
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]

theorem tendsto_eq_gt_comp (V : RFiltration L) :
    Tendsto (fun n => comp _ (struct_sumMem s ρ n) V) atTop (𝓝 (comp _ (struct45 s ρ) V)) := by
  have lim : Tendsto (fun n => ∫ a, (sumMemMul s ρ n a - fn196 s ρ a) ^ 2 ∂V.lawOn) atTop (𝓝 (∫ _, (0 : ℝ) ∂V.lawOn)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * (s.card * ρ)) ^ 2) (fun n => ?_)
      (integrable_const _) (fun n => .of_forall fun a => ?_) (.of_forall fun a => ?_)
    · exact (((struct_sumMem s ρ n).mono.measurable.sub (monotone13 s ρ).measurable).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (by linarith [abs_sumMem_abs_le s ρ n a, abs_le_card_mul s ρ a])) 2
    · simpa using ((tendsto_eq_gt_sumMem s ρ a).sub_const (fn196 s ρ a)).pow 2
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  simp only [← dist_comp_pow_eq_integral_sub_pow _ _ (struct_sumMem s ρ _) (struct45 s ρ), integral_zero] at lim
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using lim.sqrt

private theorem _root_.Filter.Tendsto.tendsto_eq_gt_atTop5 {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X] {W : ℕ → X}
    {W₀ : X} (h : Tendsto W atTop (𝓝 W₀)) (z : X) : Tendsto (fun n => z ⊞₂ W n) atTop (𝓝 (z ⊞₂ W₀)) :=
  ((continuous_eq_gt_one.comp (Continuous.prodMk_right z)).tendsto W₀).comp h

theorem iInf_ge_zero_dist_smul_le_dist (V x y : RFiltration L) : ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤
    dist (x ⊞₂ comp _ (struct45 s ρ) V) (y ⊞₂ comp _ (struct45 s ρ) V) := by
  refine ge_of_tendsto' (((tendsto_eq_gt_comp s ρ V).tendsto_eq_gt_atTop5 x).dist ((tendsto_eq_gt_comp s ρ V).tendsto_eq_gt_atTop5 y))
    fun n => ?_
  exact ciInf_le_of_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ _
    (dist_smul_le_dist_comp _ (monotone_eq_gt_card s ρ n) V x y)

theorem step_le_comp_step2 {φ : ℝ → ℝ} (hφ : Struct34 φ) (V : RFiltration L) (g : ℝ) : V.step g ≤ (comp φ hφ V).step (φ g) :=
  le_iSup₂_of_le (f := fun b (_ : b ∈ {b | φ g ≤ φ b}) => V.step b) g (le_refl (φ g)) le_rfl

theorem comp_step_le_step {φ : ℝ → ℝ} (hφ : Struct34 φ) (V : RFiltration L) {g a : ℝ} (h : ∀ b < g, φ b < a) :
    (comp φ hφ V).step a ≤ V.step g :=
  iSup₂_le fun b hb => V.anti (not_lt.1 fun l => (h b l).not_ge hb)

theorem step_le_comp_step_or_comp_step {φ : ℝ → ℝ} (hφ : Struct34 φ) (V : RFiltration L) (g a : ℝ) :
    V.step g ≤ (comp φ hφ V).step a ∨ (comp φ hφ V).step a ≤ V.step g :=
  (le_or_gt a (φ g)).imp (fun h => (step_le_comp_step2 hφ V g).trans ((comp φ hφ V).anti h))
    fun h => comp_step_le_step hφ V fun _ hb => (hφ.mono hb.le).trans_lt h

theorem le_step_or_step {x Z : RFiltration L} {A α β : ℝ} (hx : Eq5 x A) {c : L} (hβ : c ≤ Z.step β)
    (hα : ∀ a > α, Z.step a ≤ c) (field32 : α + 2 * A ≤ β) (t : ℝ) : c ≤ (x ⊞₂ Z).step t ∨ (x ⊞₂ Z).step t ≤ c := by
  refine (le_or_gt t (-A + β)).imp (fun h => ?_) fun h => ?_
  · refine le_trans ?_ ((step_le_step_add x Z (-A) β).trans ((x ⊞₂ Z).anti h))
    rwa [hx.low _ le_rfl, top_inf_eq]
  · obtain ⟨t', h₁, h₂⟩ := exists_between h
    rw [step_eq_step7]
    refine iInf₂_le_of_le t' h₂ (iSup_le fun a => ?_)
    rcases le_or_gt a A with ha | ha
    · exact inf_le_right.trans (hα _ (by linarith))
    · rw [hx.high a ha, bot_inf_eq]; exact bot_le

theorem step_le_comp_mul {x : RFiltration L} {A : ℝ≥0} (hx : Eq5 x A) (V : RFiltration L) {g : ℝ} (hg : g ∈ s) (t : ℝ) :
    V.step g ≤ (x ⊞₂ comp _ (struct45 s (2 * A)) V).step t ∨
      (x ⊞₂ comp _ (struct45 s (2 * A)) V).step t ≤ V.step g := by
  refine le_step_or_step hx (α := fn196 s (2 * A) g - 2 * A) (step_le_comp_step2 _ V g)
    (fun a ha => comp_step_le_step _ V fun b hb => ?_) (by simp) t
  have := add_le7 s (2 * A) hg hb
  push_cast at this
  linarith
end RFiltration

end CoreLib
