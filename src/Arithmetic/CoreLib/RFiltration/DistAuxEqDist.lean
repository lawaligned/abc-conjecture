module

public import Arithmetic.CoreLib.RFiltration.StepLeStepAdd
public import Arithmetic.CoreLib.RFiltration.TendstoEqGtDistAuxAtTopZero
public import Arithmetic.CoreLib.RFiltration.IntegrableEqGtStepSubLtZero

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace RFiltration
open MetricCone ModularVal
variable {L : Type*} [ValLattice L] {x x' n n' y : RFiltration L} {S T : L}

theorem Opposite.pred_and_pred5 (hx : Opposite x x') (hn : Opposite n n') (h : Pred64 n n' x) (h' : Pred64 n n' x') :
    Pred64 x x' n ∧ Pred64 x x' n' := by
  rw [hn.eq_pred_iff, inner__eq_inner_ x, inner__eq_inner_ x] at h
  rw [hn.eq_pred_iff, inner__eq_inner_ x', inner__eq_inner_ x'] at h'
  rw [hx.eq_pred_iff, hx.eq_pred_iff]
  constructor <;> linarith [hx.inner__inner__le n, hx.inner__inner__le n']

theorem Opposite.pred_and_pred4 (h : Opposite x x') (hS : Pred37 x x' S) (hT : Pred37 x x' T) :
    Pred37 x x' (S ⊔ T) ∧ Pred37 x x' (S ⊓ T) := by
  unfold Pred37 at *
  constructor <;> linarith [h.inner__inner__le (indic (S ⊔ T)), h.inner__inner__le (indic (S ⊓ T)), inner__indic_add_inner__indic_le_inner_ x S T,
    inner__indic_add_inner__indic_le_inner_ x' S T]

theorem pred_bot (x x' : RFiltration L) : Pred37 x x' ⊥ := by simp [Pred37, indic_bot_eq_zero]

theorem Opposite.average_add_average_eq_zero (h : Opposite x x') : x.average + x'.average = 0 := by rw [← average_eq_average_add_average, h, zero_average_eq_zero]

theorem Opposite.pred_top3 (h : Opposite x x') : Pred37 x x' ⊤ := by
  simpa [Pred37, indic_top_eq_const, inner__const_eq_mul] using h.average_add_average_eq_zero

theorem Opposite.pred_sup3 (h : Opposite x x') {J : Type*} (s : Finset J) {A : J → L}
    (hA : ∀ j ∈ s, Pred37 x x' (A j)) : Pred37 x x' (s.sup A) :=
  Finset.sup_induction (pred_bot x x') (fun _ a _ b => (h.pred_and_pred4 a b).1) hA

theorem Pred37.smul (h : Pred37 x x' S) (c : ℝ≥0) : Pred37 (c • x) (c • x') S := by
  rw [Pred37, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, ← mul_add, h, mul_zero]

theorem Opposite.eq315 (h : Opposite x x') (h' : Opposite x y) (hy : Pred64 x x' y) : y = x' :=
  h.aux340 hy h.pred81 (Eq.trans h'.symm (Eq.symm h.symm))

theorem Opposite.step_eq2 (h : Opposite x x') {a b : ℝ} (hab : 0 < a + b) : x.step a ⊓ x'.step b = ⊥ := by
  have := step_le_step_add x x' a b
  rwa [h, zero_eq_zero15, const_rFiltration_step_eq hab, le_bot_iff] at this

theorem opposite3 (h : ∀ a b, 0 < a + b → x.step a ⊓ x'.step b = ⊥) (hm : 0 ≤ x.average + x'.average) : Opposite x x' := by
  refine eq259 (fun a b => ?_) (by rwa [zero_average_eq_zero])
  rcases le_or_gt (a + b) 0 with hab | hab
  · rw [zero_eq_zero15, const_rFiltration_step_eq_top hab]; exact le_top
  · rw [h a b hab]; exact bot_le

theorem Opposite.aux30 (h : Opposite x x') (c : ℝ) : Opposite (x.aux30 c) (x'.aux30 (-c)) :=
  opposite3 (fun a b hab => h.step_eq2 (by linarith))
    (by rw [aux_average_eq_average, aux_average_eq_average]; linarith [h.average_add_average_eq_zero])

theorem Opposite.dist_eq_dist10 (hx : Opposite x x') (hn : Opposite n n') (h : Pred64 n n' x') (h' : Pred64 x x' n) :
    dist x' n' = dist x n := by
  rw [hn.eq_pred_iff] at h
  rw [hx.eq_pred_iff, inner__eq_inner_ n, inner__eq_inner_ n] at h'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_pow_eq_pow_add, dist_pow_eq_pow_add, (nrm_eq_nrm_and hx).1, (nrm_eq_nrm_and hn).1]
  linarith

theorem smul_aux_mul_eq {c : ℝ≥0} (hc : c ≠ 0) (A : ℝ≥0) (x : RFiltration L) : (c • x).aux11 (c * A) = c • x.aux11 A := by
  have hc' : (0 : ℝ) < c := by positivity
  ext a
  rw [aux_step_eq_le, smul_step_step hc, smul_step_step hc, aux_step_eq_le]
  refine if_congr ?_ rfl (if_congr ?_ rfl rfl) <;> rw [div_le_iff₀' hc', NNReal.coe_mul]
  rw [mul_neg]

theorem dist_le_mul_sqrt2 {R η : ℝ} (hR : 0 ≤ R) (hx : Eq5 x R) (hy : Eq5 y R)
    (h : ∀ a, spread (x.step a) (y.step a) ≤ η) : dist x y ≤ 2 * R * √η := by
  have hη : 0 ≤ η := (zero_le_spread2 _ _).trans (h 0)
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (joint x y) := (integrable_eq_gt_one_joint x y).sub (integrable_eq_gt_joint x y)
  have integralIn2 : Integrable (fun p : ℝ × ℝ => p.2 - p.1) (joint x y) := (integrable_eq_gt_joint x y).sub (integrable_eq_gt_one_joint x y)
  have swap : ∫ p, max (p.2 - p.1) 0 ∂joint x y = ∫ a, rel (y.step a) (x.step a) := by
    rw [← integral_max_one_sub, joint_eq_joint_map x y, integral_map measurable_swap.aemeasurable (by fun_prop)]
    rfl
  have abs : ∫ p, |p.1 - p.2| ∂joint x y = ∫ a, spread (x.step a) (y.step a) := by
    simp only [spread_eq_rel_add]
    rw [integral_add (integrable_eq_gt_rel x y) (integrable_eq_gt_rel y x), ← swap, ← integral_max_one_sub,
      ← integral_add int.pos_part integralIn2.pos_part]
    congr 1
    ext p
    rw [← neg_sub p.1 p.2, max_zero_add_max_neg_zero_eq_abs_self]
  have bound : ∫ a, spread (x.step a) (y.step a) ≤ 2 * R * η := by
    have e : ∫ a, (Ioc (-R) R).indicator (fun _ => η) a = 2 * R * η := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
        smul_eq_mul]
      ring
    rw [← e]
    refine integral_mono_of_nonneg (ae_of_all _ fun a => zero_le_spread2 _ _)
      ((integrable_indicator_iff measurableSet_Ioc).2 (by simp)) (ae_of_all _ fun a => ?_)
    by_cases ha : a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a
    · simp only [indicator_of_notMem ha]
      rcases not_and_or.1 ha with l | l
      · rw [hx.low a (not_lt.1 l), hy.low a (not_lt.1 l), spread_eq_zero]
      · rw [hx.high a (not_le.1 l), hy.high a (not_le.1 l), spread_eq_zero]
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ((dist_pow_le_mul_integral_abs_one hx hy).1.trans ?_)
  rw [abs, mul_pow, Real.sq_sqrt hη, sq, mul_assoc (2 * R)]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

theorem dist_le_dist_aux_add_dist_aux {η : ℝ} (h : ∀ a, spread (x.step a) (y.step a) ≤ η) (A : ℝ≥0) :
    dist x y ≤ dist x (x.aux11 A) + dist y (y.aux11 A) + 2 * A * √η := by
  have imp2 : dist (x.aux11 A) (y.aux11 A) ≤ 2 * A * √η :=
    dist_le_mul_sqrt2 A.2 (aux323 x A) (aux323 y A) fun a => by
      rw [aux_step_eq_le, aux_step_eq_le]
      split_ifs
      exacts [(spread_eq_zero _).trans_le ((zero_le_spread2 _ _).trans (h a)), h a,
        (spread_eq_zero _).trans_le ((zero_le_spread2 _ _).trans (h a))]
  linarith [dist_triangle4 x (x.aux11 A) (y.aux11 A) y, dist_comm y (y.aux11 A)]

theorem dist_aux_eq_dist {L' : Type*} [ValLattice L'] {y : RFiltration L'} (h : x.lawOn = y.lawOn) (A : ℝ≥0) :
    dist x (x.aux11 A) = dist y (y.aux11 A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_aux_pow_eq_integral_max_abs, dist_aux_pow_eq_integral_max_abs, h]

section Map
variable {L' : Type*} [ValLattice L'] (f : L →o L') (fn94 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

theorem inner__indic_step_pushforward {V : RFiltration L} (h : inner_ (pushforward f fn94 ht V) (pushforward f fn94 ht y) ≤ inner_ V y) (a : ℝ) :
    inner_ (indic (f (V.step a))) (pushforward f fn94 ht y) = inner_ (indic (V.step a)) y := by
  rw [← pushforward_step_eq_step f fn94 ht, inner__indic_step_eq_integral_le_one, inner__indic_step_eq_integral_le_one, joint_pushforward_eq_joint f fn94 ht h]

theorem inner__pushforward_eq_inner_ {V : RFiltration L} (h : inner_ (pushforward f fn94 ht V) (pushforward f fn94 ht y) ≤ inner_ V y)
    (hx : ∀ a, x.step a = ⊤ ∨ x.step a = ⊥ ∨ ∃ b, x.step a = V.step b) :
    inner_ (pushforward f fn94 ht x) (pushforward f fn94 ht y) = inner_ x y := by
  rw [inner__eq_inner__indic_step_sub, inner__eq_inner__indic_step_sub x y, pushforward_average_eq_average]
  congr 1
  ext a
  congr 1
  rcases hx a with e | e | ⟨b, e⟩ <;> rw [pushforward_step_eq_step, e]
  · rw [ht, indic_top_eq_const, indic_top_eq_const, inner__const_eq_mul, inner__const_eq_mul, pushforward_average_eq_average]
  · rw [bot_eq_bot4 f fn94, indic_bot_eq_zero, indic_bot_eq_zero, inner__zero_eq_zero4, inner__zero_eq_zero4]
  · exact inner__indic_step_pushforward f fn94 ht h b
end Map

end RFiltration
end CoreLib
