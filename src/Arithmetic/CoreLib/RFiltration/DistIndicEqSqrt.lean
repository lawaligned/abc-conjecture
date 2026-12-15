module

public import Arithmetic.CoreLib.RFiltration.EqVolume
public import Arithmetic.CoreLib.Convexity.ProjMem

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.RFiltration.NSAbsZeroAbs
open MetricCone
variable {L : Type*} [ValLattice L]

theorem inner__indic_add_inner__indic_le_inner_ (x : RFiltration L) (S T : L) :
    inner_ (indic S) x + inner_ (indic T) x ≤ inner_ (indic (S ⊔ T)) x + inner_ (indic (S ⊓ T)) x := by
  have int := fun U => integrable_eq_gt_step_sub_le_zero2 U x
  simp only [inner__indic_eq_integral_step_sub_le]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine integral_mono ((int _).add (int _)) ((int _).add (int _)) fun a => ?_
  have h₁ := ModularVal.add_le_add9 (x.step a) S T
  have h₂ := ModularVal.modular S T
  simp only [inf_comm (x.step a)] at h₁
  dsimp only
  split_ifs <;> linarith

theorem dist_indic_eq_sqrt (S T : L) : dist (indic S) (indic T) = √(ModularVal.spread S T) := by
  rw [← dist_indic_pow_eq_spread, Real.sqrt_sq dist_nonneg]

theorem aux478 (S T : L) (x : RFiltration L) :
    |inner_ (indic S) x - inner_ (indic T) x| ≤ nrm x * √(ModularVal.spread S T) := by
  rw [inner__eq_inner_ _ x, inner__eq_inner_ _ x, ← dist_indic_eq_sqrt]
  exact abs_inner__sub_inner_ x _ _

private theorem le_le2 (S : L) {x y : RFiltration L} (h : x ≤ y) (a : ℝ) :
    val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤ val (S ⊓ y.step a) - if a ≤ 0 then val S else 0 :=
  sub_le_sub_right (le79 (inf_le_inf_left S (h a))) _

theorem inner__indic_le_inner__indic (S : L) {x y : RFiltration L} (h : x ≤ y) : inner_ (indic S) x ≤ inner_ (indic S) y := by
  rw [inner__indic_eq_integral_step_sub_le, inner__indic_eq_integral_step_sub_le]
  exact integral_mono (integrable_eq_gt_step_sub_le_zero2 S x) (integrable_eq_gt_step_sub_le_zero2 S y) (le_le2 S h)

theorem eq465 {x y : RFiltration L} (h : x ≤ y) (hm : y.average ≤ x.average) : x = y := by
  rw [← inner__indic_top_eq_average, ← inner__indic_top_eq_average, inner__indic_eq_integral_step_sub_le, inner__indic_eq_integral_step_sub_le] at hm
  have ae := eq_volume2 (integrable_eq_gt_step_sub_le_zero2 ⊤ x) (integrable_eq_gt_step_sub_le_zero2 ⊤ y)
    (.of_forall (le_le2 ⊤ h)) hm
  refine eq344 (Measure.dense_of_ae ae) fun a ha => ModularVal.eq179 (h a) ?_
  have : val (⊤ ⊓ x.step a) = val (⊤ ⊓ y.step a) := sub_left_injective ha
  simpa only [top_inf_eq] using this.ge

private theorem inner__indic_le_inner_ (x : RFiltration L) (S : L) : inner_ (indic S) x ≤ inner_ (indic (x.step 0)) x ∧
    (inner_ (indic (x.step 0)) x ≤ inner_ (indic S) x → S ≤ x.step 0) := by
  have int := fun U => integrable_eq_gt_step_sub_le_zero2 U x
  have low : ∀ a ≤ 0, x.step 0 ⊓ x.step a = x.step 0 := fun a ha => inf_eq_left.2 (x.anti ha)
  have le : ∀ a, val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step a) - if a ≤ 0 then val (x.step 0) else 0 := fun a => by
    split_ifs with ha
    · rw [low a ha, sub_self]
      exact sub_nonpos.2 (le79 inf_le_left)
    · rw [inf_eq_right.2 (x.anti (not_le.1 ha).le)]
      exact sub_le_sub_right (le79 inf_le_right) _
  simp only [inner__indic_eq_integral_step_sub_le]
  refine ⟨integral_mono (int _) (int _) le, fun h => ?_⟩
  have ae := eq_volume2 (int _) (int _) (.of_forall le) h
  rw [x.left]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc, hc₀⟩ := (Measure.dense_of_ae ae).exists_between (mem_Iio.1 hb)
  have e : val (S ⊓ x.step c) - val S = 0 := by simpa [hc₀.le, low c hc₀.le] using hc
  exact (ModularVal.le161 (by rw [ModularVal.rel]; linarith)).trans (x.anti hbc.le)

theorem inner__indic_sub_mul_le_inner__indic (x : RFiltration L) (a : ℝ) (S : L) :
    inner_ (indic S) x - a * val S ≤ inner_ (indic (x.step a)) x - a * val (x.step a) ∧
    (inner_ (indic (x.step a)) x - a * val (x.step a) ≤ inner_ (indic S) x - a * val S → S ≤ x.step a) := by
  simpa only [inner__aux_eq_inner__add_mul_average, indic_average_eq, aux_step_eq_step_sub, zero_sub, neg_neg, neg_mul, ← sub_eq_add_neg] using
    inner__indic_le_inner_ (x.aux30 (-a)) S

theorem integral_max_sub_zero_lawOn_le_integral {x y : RFiltration L} (h : ∀ a, 0 ≤ inner_ (indic (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.lawOn ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).lawOn := by
  have integralIn : Integrable (fun p : ℝ × ℝ => max (p.1 - c) 0) (joint x y) :=
    ((integrable_eq_gt_one_joint x y).sub (integrable_const c)).pos_part
  have h6 : Integrable (fun p : ℝ × ℝ => if c ≤ p.1 then p.2 else 0) (joint x y) :=
    ((integrable_eq_gt_joint x y).indicator (measurableSet_le (f := fun _ => c) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  have integralIn5 : Integrable (fun p : ℝ × ℝ => max (p.1 + p.2 - c) 0) (joint x y) :=
    (((integrable_eq_gt_one_joint x y).add (integrable_eq_gt_joint x y)).sub (integrable_const c)).pos_part
  rw [lawOn_eq_joint_map, ← joint_map_eq_lawOn2 x y, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  refine (le_add_of_nonneg_right (h c)).trans ?_
  rw [inner__indic_step_eq_integral_le_one, ← integral_add integralIn h6]
  refine integral_mono (integralIn.add h6) integralIn5 fun p => ?_
  dsimp only
  split_ifs with hp
  · rw [max_eq_left (sub_nonneg.2 hp)]
    exact le_max_of_le_left (by linarith)
  · rw [max_eq_right (sub_nonpos.2 (not_le.1 hp).le), add_zero]
    exact le_max_right _ _

end CoreLib.RFiltration.NSAbsZeroAbs
