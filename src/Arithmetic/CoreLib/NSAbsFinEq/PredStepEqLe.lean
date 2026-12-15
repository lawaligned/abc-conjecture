module

public import Arithmetic.CoreLib.NSAbsFinEq.WordDegExists
import Arithmetic.CoreLib.RFiltration.CompStepEqStep
import Arithmetic.CoreLib.ModP.RealIcoEqStep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace CoreLib.NSAbsFinEq.zero2
open MetricCone RFiltration
variable {L : Type*} [ValLattice L] {a : ℝ} {k : ℝ≥0} {y u v : RFiltration L}

def minMaxSub (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := min (max (t - a) 0) k

def maxMinAdd (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := max (min t a) (t + -k)

theorem zero_le_minMax_and (t : ℝ) : 0 ≤ minMaxSub a k t ∧ minMaxSub a k t ≤ k :=
  ⟨le_min (le_max_right _ _) k.coe_nonneg, min_le_right _ _⟩

theorem maxMin_add_minMax_eq : maxMinAdd a k + minMaxSub a k = id := by
  funext t
  have := k.coe_nonneg
  simp only [Pi.add_apply, maxMinAdd, minMaxSub, id, min_def, max_def]
  split_ifs <;> linarith

theorem struct8 : Struct34 id := ⟨monotone_id, 1, fun t => by simp⟩

theorem struct_minMax (a : ℝ) (k : ℝ≥0) : Struct34 (minMaxSub a k) := by
  refine ⟨fun s t h => by unfold minMaxSub; gcongr, k, fun t => ?_⟩
  rw [abs_of_nonneg (zero_le_minMax_and t).1]
  exact (zero_le_minMax_and t).2.trans (le_mul_of_one_le_right k.coe_nonneg (by simp))

theorem struct_maxMin (a : ℝ) (k : ℝ≥0) : Struct34 (maxMinAdd a k) := by
  refine ⟨fun s t h => by unfold maxMinAdd; gcongr, 1 + k, fun t => ?_⟩
  have sum : maxMinAdd a k t + minMaxSub a k t = t := congrFun maxMin_add_minMax_eq t
  obtain ⟨h₀, h₁⟩ := zero_le_minMax_and (a := a) (k := k) t
  have := mul_nonneg k.coe_nonneg (abs_nonneg t)
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self t, neg_abs_le t]

theorem lipschitzWith_one_maxMin (a : ℝ) (k : ℝ≥0) : LipschitzWith 1 (maxMinAdd a k) := by
  have subLe := (LipschitzWith.id.min_const a).max (isometry_add_right (-(k : ℝ))).lipschitzWith
  rwa [max_self] at subLe

def mid (a : ℝ) (k : ℝ≥0) (y : RFiltration L) : RFiltration L := comp (minMaxSub a k) (struct_minMax a k) y

def Pred41 (a : ℝ) (k : ℝ≥0) (y : RFiltration L) : RFiltration L := comp (maxMinAdd a k) (struct_maxMin a k) y

theorem pred_mid_eq (a : ℝ) (k : ℝ≥0) (y : RFiltration L) : Pred41 a k y ⊞₂ mid a k y = y := by
  rw [Pred41, mid, comp_eq_comp_add _ _ _ _ (maxMin_add_minMax_eq ▸ struct8)]
  simpa only [maxMin_add_minMax_eq] using comp_eq3 struct8 y

theorem mid_step_eq_le (c : ℝ) : (mid a k y).step c = if c ≤ 0 then ⊤ else if c ≤ k then y.step (a + c) else ⊥ := by
  split_ifs with h₀ h₁
  · exact NSAuxAverageEq.comp_step_eq_top _ _ fun b => h₀.trans (zero_le_minMax_and b).1
  · refine NSAuxAverageEq.comp_step_eq_step _ _ fun b => ?_
    simp only [minMaxSub, le_min_iff, le_max_iff, h₀, h₁, or_false, and_true, le_sub_iff_add_le']
  · exact NSAuxAverageEq.comp_step_eq_bot _ _ fun b => (zero_le_minMax_and b).2.trans_lt (not_le.1 h₁)

theorem pred_step_eq_le (c : ℝ) : (Pred41 a k y).step c = if c ≤ a then y.step c else y.step (c + k) := by
  have := k.coe_nonneg
  split_ifs with h
  · refine NSAuxAverageEq.comp_step_eq_step _ _ fun b => ?_
    simp only [maxMinAdd, le_min_iff, le_max_iff, h, and_true, or_iff_left_iff_imp]
    exact fun _ => by linarith
  · refine NSAuxAverageEq.comp_step_eq_step _ _ fun b => ?_
    simp only [maxMinAdd, le_min_iff, le_max_iff, h, and_false, false_or, le_add_neg_iff_add_le]

theorem smul_indic_step_eq (T : L) (c : ℝ) : (k • indic T).step c = if c ≤ 0 then ⊤ else if c ≤ k then T else ⊥ := by
  obtain rfl | hk := eq_or_ne k 0
  · rw [MetricCone.zero_ge_zero_smul, zero_rFiltration_step_zero]
    split_ifs with h₀ h₁
    exacts [rfl, absurd h₁ h₀, rfl]
  · have pos : (0 : ℝ) < k := NNReal.coe_pos.2 hk.bot_lt
    simp only [smul_step_step hk, indic_step_eq_le, div_le_iff₀ pos, zero_mul, one_mul]

theorem mid2 : (mid a k y).Eq5 k where
  low c hc := by rw [mid_step_eq_le, ite_eq_left (by linarith [k.coe_nonneg])]
  high c hc := by rw [mid_step_eq_le, ite_eq_right (by linarith [k.coe_nonneg]), ite_eq_right hc.not_ge]

theorem pred_add {r : ℝ} (h : y.Eq5 r) : (Pred41 a k y).Eq5 (r + k) where
  low c hc := by
    rw [pred_step_eq_le]
    split_ifs <;> exact h.low _ (by linarith [k.coe_nonneg])
  high c hc := by
    rw [pred_step_eq_le]
    split_ifs <;> exact h.high _ (by linarith [k.coe_nonneg])

theorem aux_add {r c s : ℝ} (h : y.Eq5 r) (hc : |c| ≤ s) : (y.aux30 c).Eq5 (r + s) :=
  ⟨fun b hb => h.low _ (by linarith [(abs_le.1 hc).1]), fun b hb => h.high _ (by linarith [(abs_le.1 hc).2])⟩

theorem dist_pred_le_dist (u v : RFiltration L) : dist (Pred41 a k u) (Pred41 a k v) ≤ dist u v := by
  simpa only [Pred41, NNReal.coe_one, one_mul] using
    (lipschitzWith_comp_rFiltration_imp_rFiltration (struct_maxMin a k) (lipschitzWith_one_maxMin a k)).dist_le_mul u v

theorem dist_mid_smul_indic {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) :
    dist (mid a k y) (k • indic (y.step j)) ^ 2 ≤ k ^ 2 * (val (y.step a) - val (y.step (a + k))) := by
  have hk := k.coe_nonneg
  have fn162 : Struct34 fun t => if j ≤ t then (k : ℝ) else 0 := by
    refine ⟨fun s t h => ?_, k, fun t => ?_⟩
    · split_ifs with hs ht ht
      exacts [le_rfl, absurd (hs.trans h) ht, hk, le_rfl]
    · refine le_trans ?_ (le_mul_of_one_le_right hk (by simp))
      split_ifs <;> simp
  have jump : k • indic (y.step j) = comp _ fn162 y := by
    ext c
    rw [smul_indic_step_eq]
    split_ifs with c₀ c₁
    · exact (NSAuxAverageEq.comp_step_eq_top _ _ fun b => by split_ifs <;> linarith).symm
    · exact (NSAuxAverageEq.comp_step_eq_step _ _ fun b => by split_ifs with hb <;> simp [hb, c₀, c₁]).symm
    · exact (NSAuxAverageEq.comp_step_eq_bot _ _ fun b => by split_ifs <;> linarith).symm
  rw [jump, mid, dist_comp_pow_eq_integral_sub_pow, ← ModP.NSPred6.real_ico_eq_step y (by linarith), mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_Ico]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_const _).indicator measurableSet_Ico) (.of_forall fun t => ?_)
  obtain ⟨m₀, m₁⟩ := zero_le_minMax_and (a := a) (k := k) t
  by_cases ht : t ∈ Set.Ico a (a + k)
  · rw [Set.indicator_of_mem ht]
    refine sq_le_sq' ?_ ?_ <;> split_ifs <;> linarith
  · rw [Set.indicator_of_notMem ht]
    rcases not_and_or.1 ht with h | h
    · simp [minMaxSub, max_eq_right (show t - a ≤ 0 by linarith), show ¬j ≤ t by linarith]
    · simp [minMaxSub, show (k : ℝ) ≤ t - a by linarith, show j ≤ t by linarith]

def StepEqTop (y u : RFiltration L) : Prop := ∀ c, u.step c = ⊤ ∨ u.step c = ⊥ ∨ ∃ b, y.step b = u.step c

theorem stepEq_mid : StepEqTop y (mid a k y) := fun c => by
  rw [mid_step_eq_le]
  split_ifs <;> simp

theorem stepEq_pred : StepEqTop y (Pred41 a k y) := fun c => by
  rw [pred_step_eq_le]
  split_ifs <;> simp

theorem StepEqTop.aux30 (h : StepEqTop y u) (c : ℝ) : StepEqTop y (u.aux30 c) := fun _ => h _

theorem StepEqTop.stepLe (h : StepEqTop y u) (h' : StepEqTop y v) : StepLeStep u v := fun b c => by
  rcases h b with e | e | ⟨s, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' c with e' | e' | ⟨t, e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · rw [← e, ← e']
    exact (le_total t s).imp (fun l => y.anti l) fun l => y.anti l

theorem dist_aux_le_mul_dist2 {r : ℝ≥0} (h : v.Eq5 r) (u : RFiltration L) : dist u (u.aux11 r) ≤ 2 * dist u v := by
  have short := (lipschitzWith_one_aux r).dist_le_mul u v
  rw [h.aux_eq4, NNReal.coe_one, one_mul] at short
  linarith [dist_triangle_right u (u.aux11 r) v]

end CoreLib.NSAbsFinEq.zero2
