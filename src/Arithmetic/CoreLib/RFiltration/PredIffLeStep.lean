module

public import Arithmetic.CoreLib.RFiltration.AverageEqSubAverage

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.RFiltration.NSAbsZeroAbs
open MetricCone
variable {L : Type*} [ValLattice L]

variable {x x' : RFiltration L}

theorem eq_pred_iff (h : Opposite x x') (z : RFiltration L) : Pred64 x x' z ↔ inner_ z x + inner_ z x' = 0 := by
  have split : ∀ a, (inner_ (indic (z.step a)) x - if a ≤ 0 then x.average else 0) +
      (inner_ (indic (z.step a)) x' - if a ≤ 0 then x'.average else 0) =
      inner_ (indic (z.step a)) x + inner_ (indic (z.step a)) x' := fun a => by
    rw [average_eq_sub_average h]
    split_ifs <;> ring
  have int : Integrable fun a => inner_ (indic (z.step a)) x + inner_ (indic (z.step a)) x' :=
    ((integrable_eq_gt3 z x).add (integrable_eq_gt3 z x')).congr (.of_forall split)
  have h6 : inner_ z x + inner_ z x' = ∫ a, (inner_ (indic (z.step a)) x + inner_ (indic (z.step a)) x') := by
    rw [inner__eq_inner__indic_step_sub z x, inner__eq_inner__indic_step_sub z x', ← integral_add (integrable_eq_gt3 z x) (integrable_eq_gt3 z x')]
    simp only [split]
  rw [h6]
  refine ⟨fun k => integral_eq_zero_of_ae (.of_forall k), fun e a => ?_⟩
  have ae := eq_volume2 int (integrable_zero ..) (.of_forall fun a => inner__add_inner__le h _) (by simp [e])
  exact eq188 ae ((tendsto_eq_gt_inner__indic_step_lt z x a).add (tendsto_eq_gt_inner__indic_step_lt z x' a))
    tendsto_const_nhds

private theorem eq_sub2 (x x' : RFiltration L) (S : L) :
    Integrable (fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) ∧
    inner_ (indic S) x + inner_ (indic S) x' = ∫ a, (val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) := by
  have int := integrable_eq_gt_step_sub_le_zero2 S x
  have integralIn2 := (integrable_eq_gt_step_sub_le_zero2 S x').comp_neg
  have ae : (fun a => (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) +
      (val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0)) =ᵐ[volume]
      fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
    · rw [ite_eq_left h.le, ite_eq_right (by linarith)]
      ring
    · rw [ite_eq_right h.not_ge, ite_eq_left (by linarith)]
      ring
  refine ⟨(int.add integralIn2).congr ae, ?_⟩
  rw [← integral_congr_ae ae, integral_add int integralIn2, inner__indic_eq_integral_step_sub_le, inner__indic_eq_integral_step_sub_le,
    integral_neg_eq_self fun a => val (S ⊓ x'.step a) - if a ≤ 0 then val S else 0]

private theorem step_sub_eq_step (h : Opposite x x') (S : L) {a : ℝ} (ha : x.lawOn {a} = 0) :
    val (S ⊓ x.step a ⊔ S ⊓ x'.step (-a)) = val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  rw [← ModularVal.modular, ← inf_inf_distrib_left, (isCompl_step_sub h ha).inf_eq_bot, inf_bot_eq, ValLattice.val_bot, add_zero]

theorem pred_iff_le_step (h : Opposite x x') (S : L) :
    Pred37 x x' S ↔ ∀ a, val S ≤ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  obtain ⟨int, eq⟩ := eq_sub2 x x' S
  refine ⟨fun k a => ?_, fun k => (inner__add_inner__le h _).antisymm (eq ▸ integral_nonneg fun a => sub_nonneg.2 (k a))⟩
  have le : ∀ᵐ b, val (S ⊓ x.step b) + val (S ⊓ x'.step (-b)) - val S ≤ (0 : ℝ → ℝ) b := by
    filter_upwards [lawOn_eq_zero x] with b hb
    rw [← step_sub_eq_step h S hb]
    exact sub_nonpos.2 (le79 (sup_le inf_le_left inf_le_left))
  have ae := eq_volume2 int (integrable_zero ..) le (by rw [← eq, k]; simp)
  refine le38 ?_ tendsto_const_nhds ((tendsto_eq_gt_step2 S x a).add_const _)
  filter_upwards [ae] with b hb hba
  have := le79 (inf_le_inf_left S (x'.anti (neg_le_neg hba.le)))
  rw [Pi.zero_apply] at hb
  linarith

theorem pred_iff2 (h : Opposite x x') (S : L) : Pred37 x x' S ↔
    ∀ a, x.lawOn {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := by
  refine ⟨fun k a ha => ?_, fun k => (inner__add_inner__le h _).antisymm ?_⟩
  · refine (ModularVal.eq179 (sup_le inf_le_left inf_le_left) ?_).symm
    rw [step_sub_eq_step h S ha]
    exact (pred_iff_le_step h S).1 k a
  · rw [(eq_sub2 x x' S).2]
    refine integral_nonneg_of_ae ?_
    filter_upwards [lawOn_eq_zero x] with a ha
    rw [← step_sub_eq_step h S ha, ← k a ha, sub_self]
    rfl

theorem pred_and_pred4 (h : Opposite x x') {S T : L} (hS : Pred37 x x' S) (hT : Pred37 x x' T) :
    Pred37 x x' (S ⊔ T) ∧ Pred37 x x' (S ⊓ T) := by
  have h₁ := inner__indic_add_inner__indic_le_inner_ x S T
  have h₂ := inner__indic_add_inner__indic_le_inner_ x' S T
  have h₃ := inner__add_inner__le h (indic (S ⊔ T))
  have h₄ := inner__add_inner__le h (indic (S ⊓ T))
  simp only [Pred37] at *
  constructor <;> linarith

theorem pred_bot_and_pred_top_and_supClosed (h : Opposite x x') : Pred37 x x' ⊥ ∧ Pred37 x x' ⊤ ∧
    SupClosed {S | Pred37 x x' S} ∧ InfClosed {S | Pred37 x x' S} ∧
    ModularVal.absExistsZero {S | Pred37 x x' S} ⊆ {S | Pred37 x x' S} := by
  refine ⟨by simp [Pred37, indic_bot_eq_zero], by simp [Pred37, inner__indic_top_eq_average, average_eq_sub_average h],
    fun _ hS _ hT => (pred_and_pred4 h hS hT).1, fun _ hS _ hT => (pred_and_pred4 h hS hT).2, fun S hS => ?_⟩
  refine (isClosed_abs_struct x x').closure_subset (a := indic S) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨T, hT, d⟩ := hS (ε ^ 2) (by positivity)
  exact ⟨indic T, hT, by rwa [dist_indic_eq_sqrt, Real.sqrt_lt' hε]⟩

private theorem le_add8 (h : Opposite x x') {S A B : L} (hS : Pred37 x x' S) {t : ℝ} (hA : x.step t ≤ A)
    (hB : ∀ c < t, x'.step (-c) ≤ B) : val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
  refine le_trans ?_ (add_le_add_left (le79 (inf_le_inf_left S hA)) _)
  refine le38 (.of_forall fun c hc => ?_) tendsto_const_nhds
    ((tendsto_eq_gt_step2 S x t).add_const _)
  exact ((pred_iff_le_step h S).1 hS c).trans (add_le_add_right (le79 (inf_le_inf_left S (hB c hc))) _)

theorem pred_comp (h : Opposite x x') (φ : ℝ → ℝ) (hφ : Struct34 φ) (hφ' : Struct34 fun a => -φ (-a))
    {S : L} (hS : Pred37 x x' S) : Pred37 (RFiltration.comp φ hφ x) (RFiltration.comp _ hφ' x') S := by
  refine (pred_iff_le_step (opposite_comp h φ hφ hφ') S).2 fun a => ?_
  have up : ∀ b, a ≤ φ b → x.step b ≤ (RFiltration.comp φ hφ x).step a := fun b hb =>
    le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb
  have down : ∀ c, φ c ≤ a → x'.step (-c) ≤ (RFiltration.comp _ hφ' x').step (-a) := fun c hc =>
    le_iSup₂ (f := fun b (_ : b ∈ {b | -a ≤ -φ (-b)}) => x'.step b) (-c) (by simpa using hc)
  by_cases all : ∀ b, a ≤ φ b
  · rw [top_le_iff.1 (x.top.ge.trans (iSup_le fun b => up b (all b))), inf_top_eq]
    exact le_add_of_nonneg_right (zero_le28 _)
  by_cases all' : ∀ c, φ c ≤ a
  · have top : ⊤ ≤ (RFiltration.comp _ hφ' x').step (-a) :=
      x'.top.ge.trans (iSup_le fun b => by simpa using down (-b) (all' _))
    rw [top_le_iff.1 top, inf_top_eq]
    exact le_add_of_nonneg_left (zero_le28 _)
  push Not at all all'
  obtain ⟨c₀, hc₀⟩ := all
  obtain ⟨b₀, hb₀⟩ := all'
  have bdd : BddBelow {b | a ≤ φ b} := ⟨c₀, fun b hb => (hφ.mono.reflect_lt (hc₀.trans_le hb)).le⟩
  have below : ∀ c < sInf {b | a ≤ φ b}, φ c ≤ a := fun c hc =>
    (not_le.1 fun hac => hc.not_ge (csInf_le bdd hac)).le
  have above : ∀ b, sInf {b | a ≤ φ b} < b → a ≤ φ b := fun b hb => by
    obtain ⟨b', hb', lt⟩ := exists_lt_of_csInf_lt ⟨b₀, hb₀.le⟩ hb
    exact hb'.trans (hφ.mono lt.le)
  rcases le_total a (φ (sInf {b | a ≤ φ b})) with ht | ht
  · exact le_add8 h hS (up _ ht) fun c hc => down c (below c hc)
  · rw [add_comm]
    exact le_add8 ((eq70 _ _).trans h) ((add_comm _ _).trans hS) (down _ ht)
      fun c hc => up _ (above _ (lt_neg.1 hc))

end CoreLib.RFiltration.NSAbsZeroAbs
