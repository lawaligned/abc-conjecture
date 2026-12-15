module

public import Arithmetic.CoreLib.EqOfDataAverage

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.NSAlongEqGt2
universe u

theorem tendsto_eq_gt_zero {I : Type*} {l : Filter I} {g : I → ℝ → ℝ} {G : ℝ → ℝ} (hg : ∀ i, Antitone (g i))
    (hG : Antitone G) (cont : ContinuousAt G 0)
    (h : ∀ a b, Tendsto (fun i => ∫ t in a..b, g i t) l (𝓝 (∫ t in a..b, G t))) :
    Tendsto (fun i => g i 0) l (𝓝 (G 0)) := by
  have low : ∀ {f : ℝ → ℝ}, Antitone f → ∀ {a b}, a ≤ b → (b - a) * f b ≤ ∫ t in a..b, f t := fun hf a b hab => by
    simpa using intervalIntegral.integral_mono_on (μ := volume) hab intervalIntegrable_const hf.intervalIntegrable
      fun t ht => hf ht.2
  have high : ∀ {f : ℝ → ℝ}, Antitone f → ∀ {a b}, a ≤ b → ∫ t in a..b, f t ≤ (b - a) * f a := fun hf a b hab => by
    simpa using intervalIntegral.integral_mono_on (μ := volume) hab hf.intervalIntegrable intervalIntegrable_const
      fun t ht => hf ht.1
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨δ, hc', hδ⟩ := (((cont.eventually (lt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have h6 : 0 < δ - 0 := sub_pos.2 hδ
    filter_upwards [(h 0 δ).eventually (lt_mem_nhds ((mul_lt_mul_of_pos_left hc' h6).trans_le (low hG hδ.le)))]
      with i hi using lt_of_mul_lt_mul_left (hi.trans_le (high (hg i) hδ.le)) h6.le
  · obtain ⟨δ, hc', hδ⟩ := (((cont.eventually (gt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    have h6 : 0 < 0 - δ := sub_pos.2 hδ
    filter_upwards [(h δ 0).eventually (gt_mem_nhds ((high hG hδ.le).trans_lt (mul_lt_mul_of_pos_left hc' h6)))]
      with i hi using lt_of_mul_lt_mul_left ((low (hg i) hδ.le).trans_lt hi) h6.le

variable {K : Type} [Field K] {M : FinSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def dimOfEqGt2 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  FinSystem.dimOf (iSupAlongEq v fun i => (y i).step (b - β i))

omit [Fintype κ] in
theorem antitone_dimOf (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (dimOfEqGt2 v y β) :=
  fun _ _ h => dimOf_le_dimOf2 (monotone_iSup_eq v fun i => (y i).anti (sub_le_sub_right h _))

theorem continuousAt_dimOf (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) {b : ℝ}
    (h : ∀ i, ContinuousAt (fun c => val ((y i).step c)) (b - β i)) : ContinuousAt (dimOfEqGt2 v y β) b := by
  have bound : ∀ c c', c ≤ c' → dimOfEqGt2 v y β c - dimOfEqGt2 v y β c' ≤
      ∑ i, |val ((y i).step (c - β i)) - val ((y i).step (c' - β i))| := fun c c' hc =>
    (dimOf_iSup_sub_dimOf v _ _ fun i => (y i).anti (sub_le_sub_right hc _)).trans
      (Finset.sum_le_sum fun i _ => le_abs_self _)
  have lim := tendsto_finsetSum Finset.univ fun i _ => (((h i).tendsto.comp
    ((continuous_sub_right (β i)).tendsto b)).sub_const (val ((y i).step (b - β i)))).abs
  simp only [sub_self, abs_zero, Finset.sum_const_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun c => ?_) lim)
  rw [Real.dist_eq]
  rcases le_total c b with hc | hc
  · rw [abs_of_nonneg (sub_nonneg.2 (antitone_dimOf v y β hc))]
    exact bound c b hc
  · rw [abs_of_nonpos (sub_nonpos.2 (antitone_dimOf v y β hc)), neg_sub]
    exact (bound b c hc).trans_eq (Finset.sum_congr rfl fun i _ => abs_sub_comm _ _)

variable [DecidableEq ρ]

omit [Fintype ρ] [Fintype κ] in
theorem existsEq_fromCols_one_matrix (v : Matrix ρ κ ℤ) : ExistsEqOne (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) :=
  fun j => ⟨.inr j, fun _ => Matrix.one_apply⟩

omit [Fintype κ] in
theorem dimOf_fromCols_one_matrix (hm : M.totalOf = 1) (v : Matrix ρ κ ℤ) {y : κ ⊕ ρ → M.F} (hy : ∀ j, y (.inr j) = 0)
    (β : κ → ℝ) (φ b : ℝ) : dimOfEqGt2 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => φ) b =
      if b ≤ φ then (Fintype.card ρ : ℝ) else dimOfEqGt2 v (fun i => y (.inl i)) β b := by
  simp only [dimOfEqGt2, iSup_fromCols_eq_iSup, hy, Sum.elim_inl, Sum.elim_inr, RFiltration.zero_rFiltration_step_zero, sub_nonpos]
  split_ifs
  · rw [show iSupAlongEq (1 : Matrix ρ ρ ℤ) (fun _ => ⊤) = ⊤ from iSup_eq_top_eq fun j => ⟨j, fun _ => Matrix.one_apply⟩,
      sup_top_eq, FinSystem.dimOf_top_sub_eq, hm, mul_one]
  · rw [show iSupAlongEq (1 : Matrix ρ ρ ℤ) (fun _ => ⊥) = ⊥ from iSup_eq_bot_eq _, sup_bot_eq]

theorem integral_dimOf_eq_gt (hm : M.totalOf = 1) (v : Matrix ρ κ ℤ) {y : κ ⊕ ρ → M.F} (hy : ∀ j, y (.inr j) = 0)
    (β : κ → ℝ) (a b : ℝ) : ∫ t in a..b, dimOfEqGt2 v (fun i => y (.inl i)) β t = (b - a) * Fintype.card ρ -
      (fn254 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => b) -
        fn254 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => a)) := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this b a (not_le.1 hab).le]
    ring
  have int : ∀ φ : ℝ, Integrable (dimOfEqGt (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => φ)) := fun φ =>
    dimOf_eq_sub_lt hm (existsEq_fromCols_one_matrix v) y _ ▸ RFiltration.integrable_eq_gt_step_sub_lt_zero _
  have diff : ∀ t, dimOfEqGt (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => b) t -
      dimOfEqGt (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => a) t =
      (Ioc a b).indicator (fun t => Fintype.card ρ - dimOfEqGt2 v (fun i => y (.inl i)) β t) t := fun t => by
    refine (sub_sub_sub_cancel_right _ _ _).trans ?_
    change dimOfEqGt2 _ _ _ t - dimOfEqGt2 _ _ _ t = _
    rw [dimOf_fromCols_one_matrix hm v hy, dimOf_fromCols_one_matrix hm v hy]
    rcases le_or_gt t a with h₁ | h₁
    · simp [h₁, h₁.trans hab, h₁.not_gt]
    · by_cases h₂ : t ≤ b <;> simp [h₁, h₁.not_ge, h₂]
  rw [fn254, fn254, ← integral_sub (int b) (int a)]
  simp only [diff]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub intervalIntegrable_const (antitone_dimOf _ _ _).intervalIntegrable]
  simp

end CoreLib.NSAlongEqGt2
