module

public import Arithmetic.CoreLib.NSAlongLePow.AverageEqCardMul
public import Arithmetic.CoreLib.FiniteEqEqGt
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.NSAlongLePow
open MetricCone NSAlongEqGt2 FinSystem
universe u

section Sec39
variable {L : Type*} [ValLattice L] {Z y : RFiltration L} {ξ : ℝ}

theorem step_add_le_step (hy : y.Eq5 ξ) (b : ℝ) : Z.step (b + ξ) ≤ (Z ⊞₂ y).step b := by
  have h := RFiltration.step_le_step_add Z y (b + ξ) (-ξ)
  rwa [hy.low _ le_rfl, inf_top_eq, add_neg_cancel_right] at h

theorem step_le_step_sub2 (hy : y.Eq5 ξ) (b : ℝ) : (Z ⊞₂ y).step b ≤ Z.step (b - ξ) := by
  refine RFiltration.step_le_step3 (z := Z.aux30 ξ) (fun a c => ?_) b
  rcases le_or_gt c ξ with h | h
  · exact inf_le_left.trans (Z.anti (by linarith))
  · rw [hy.high c h, inf_bot_eq]
    exact bot_le

def eq48 (z : RFiltration L) (g r : ℝ) : ℝ := val (z.step (g - r)) - val (z.step (g + r))

theorem zero_le54 (z : RFiltration L) (g : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ eq48 z g r :=
  sub_nonneg.2 (RFiltration.le79 (z.anti (by linarith)))

theorem tendsto_zero {z : RFiltration L} {g : ℝ} (field57 : z.lawOn {g} = 0) : Tendsto (eq48 z g) (𝓝 0) (𝓝 0) := by
  have cont := (z.continuousAt_eq_gt_step field57).tendsto
  have low : Tendsto (fun r : ℝ => g - r) (𝓝 0) (𝓝 g) := Continuous.tendsto' (by fun_prop) _ _ (sub_zero g)
  have high : Tendsto (fun r : ℝ => g + r) (𝓝 0) (𝓝 g) := Continuous.tendsto' (by fun_prop) _ _ (add_zero g)
  have lim := (cont.comp low).sub (cont.comp high)
  rwa [sub_self] at lim
end Sec39

variable {K : Type} [Field K] {M : FinSystem.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} (C : M.FinAddOne) {z : M.F} {g : Fin (C.n + 1) → ℝ}
  (hg : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step (g j)) {y : κ → M.F} {ξ : ℝ} (hy : ∀ i, (y i).Eq5 ξ)
  {ϱ : ℝ≥0} (h6 : ϱ ≠ 0)
include hg hy h6

omit [Fintype κ] in
theorem le_smul_step_or {b : ℝ} (j : Fin (C.n + 1)) (field35 : b ∉ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)) :
    (∀ i, C.c j ≤ (ϱ • z ⊞₂ y i).step b) ∨ ∀ i, (ϱ • z ⊞₂ y i).step b ≤ C.c j := by
  have cut : z.step (g j) = (ϱ • z).step (ϱ * g j) := by
    rw [RFiltration.smul_step_step h6, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 h6)]
  rcases hg j with e | e | e <;> rw [e]
  · exact .inr fun _ => le_top
  · exact .inl fun _ => bot_le
  rw [cut]
  rcases le_or_gt b (ϱ * g j - ξ) with h | h
  · exact .inl fun i => ((ϱ • z).anti (by linarith)).trans (step_add_le_step (hy i) b)
  · have h' : ϱ * g j + ξ ≤ b := not_lt.1 fun l => field35 ⟨h, l⟩
    exact .inr fun i => (step_le_step_sub2 (hy i) b).trans ((ϱ • z).anti (by linarith))

theorem dimOf_iSup_eq_gt (fn94 : ExistsEqOne v) (hξ : 0 ≤ ξ) (b : ℝ) :
    dimOf (iSupAlongEq v fun i => (ϱ • z ⊞₂ y i).step b) - dimOf (iSupAlongEq v fun i => C.defFinAddEq Unit ((ϱ • z ⊞₂ y i).step b)) ≤
      ∑ j, (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator (fun _ => Fintype.card κ * eq48 z (g j) (2 * ξ / ϱ)) b := by
  have pos : (0 : ℝ) < ϱ := NNReal.coe_pos.2 h6.bot_lt
  have nonneg : ∀ j, 0 ≤ (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      (fun _ => Fintype.card κ * eq48 z (g j) (2 * ξ / ϱ)) b := fun j =>
    indicator_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (zero_le54 z _ (by positivity))) b
  by_cases imp2 : ∃ j, b ∈ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)
  · obtain ⟨j, hj⟩ := imp2
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ j))
    rw [indicator_of_mem hj]
    refine dimOf_iSup_sub_dimOf_iSup_eq_gt fn94 C (fun i => le_trans ?_ (step_add_le_step (hy i) b))
      (fun i => (step_le_step_sub2 (hy i) b).trans ?_) fun k => ?_
    · rw [RFiltration.smul_step_step h6]
      refine z.anti ?_
      rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.2]
    · rw [RFiltration.smul_step_step h6]
      refine z.anti ?_
      rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.1]
    · rcases hg k with e | e | e <;> rw [e]
      exacts [.inr le_top, .inl bot_le, (le_total _ _).imp (z.anti ·) (z.anti ·)]
  · rw [dimOf_iSup_eq_gt_defFin_unit_eq fn94 C fun j => le_smul_step_or C hg hy h6 j fun hj => imp2 ⟨j, hj⟩, sub_self]
    exact Finset.sum_nonneg fun j _ => nonneg j

theorem eq_gt_smul_zero_sub_eq_gt (hm : M.totalOf = 1) (fn94 : ExistsEqOne v) (hξ : 0 ≤ ξ) :
    fn254 v (fun i => ϱ • z ⊞₂ y i) 0 - fn254 v (fun i => C.fn239 (ϱ • z ⊞₂ y i)) 0 ≤
      ∑ j, 2 * ξ * (Fintype.card κ * eq48 z (g j) (2 * ξ / ϱ)) := by
  have int := integrable_dimOf2 hm fn94 (fun i => ϱ • z ⊞₂ y i) 0
  have integralIn2 := integrable_dimOf2 (C.eq54.totalOf.trans hm) fn94 (fun i => C.fn239 (ϱ • z ⊞₂ y i)) 0
  have h8 : ∀ j, Integrable ((Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      fun _ => Fintype.card κ * eq48 z (g j) (2 * ξ / ϱ)) := fun j =>
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  rw [fn254, fn254, ← integral_sub int integralIn2]
  refine le_of_le_of_eq (integral_mono (int.sub integralIn2) (integrable_finsetSum Finset.univ fun j _ => h8 j)
    fun b => ?_) ?_
  · refine (sub_sub_sub_cancel_right _ _ _).trans_le ?_
    simp only [Pi.zero_apply, sub_zero]
    exact dimOf_iSup_eq_gt C hg hy h6 fn94 hξ b
  · rw [integral_finsetSum _ fun j _ => h8 j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    ring

omit hg hy h6 [Fintype ρ] [DecidableEq ρ] in
theorem tendsto_ge_zero_eq (field57 : ∀ a, z.lawOn {a} = 0) :
    Tendsto (fun ϱ : ℝ≥0 => ∑ j, 2 * ξ * (Fintype.card κ * eq48 z (g j) (2 * ξ / ϱ))) atTop (𝓝 0) := by
  have radius : Tendsto (fun ϱ : ℝ≥0 => 2 * ξ / ϱ) atTop (𝓝 0) :=
    (NNReal.tendsto_coe_atTop.2 tendsto_id).const_div_atTop _
  simpa using tendsto_finsetSum Finset.univ fun j _ =>
    (((tendsto_zero (field57 (g j))).comp radius).const_mul (Fintype.card κ : ℝ)).const_mul (2 * ξ)

end CoreLib.NSAlongLePow
