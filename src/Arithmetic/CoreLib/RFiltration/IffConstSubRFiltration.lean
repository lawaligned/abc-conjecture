module

public import Arithmetic.CoreLib.TopMemBot.PowMulRelStep
public import Arithmetic.CoreLib.RFiltration.InnerIndicStepEqInnerIndicStep
public import Arithmetic.CoreLib.RFiltration.StepLeStep
public import Arithmetic.CoreLib.RFiltration.DistAuxEqAbs

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace RFiltration
open MetricCone ModularVal
variable {L L' : Type*} [ValLattice L] [ValLattice L']

theorem rel_le_rel5 {f : L → L'} (hf : Monotone f)
    (subLe : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  have h₁ := subLe a (a ⊓ b) inf_le_left
  have h₂ := le79 (hf.map_inf_le a b)
  rw [rel, rel]
  linarith

theorem step_le_step2 {f : L → L'} (hf : Monotone f)
    (subLe : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → RFiltration L} {y : α → RFiltration L'} {x₀ : RFiltration L} {y₀ : RFiltration L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, f ((x n).step a) ≤ (y n).step a) (a : ℝ) : f (x₀.step a) ≤ y₀.step a := by
  rw [y₀.left a]
  refine le_iInf₂ fun b hb => le161 ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = a - r - r := ⟨(a - b) / 2, by linarith [mem_Iio.1 hb], by ring⟩
  have bound : ∀ n, r ^ 2 * rel (f (x₀.step a)) (y₀.step (a - r - r)) ≤ dist x₀ (x n) ^ 2 + dist (y n) y₀ ^ 2 := by
    intro n
    have h₁ := rel_le_rel_add_rel (f (x₀.step a)) (f ((x n).step (a - r))) (y₀.step (a - r - r))
    have h₂ := rel_le_rel5 hf subLe (x₀.step a) ((x n).step (a - r))
    have h₃ := rel_le_rel7 (h n (a - r)) (y₀.step (a - r - r))
    have h₄ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h₂ h₃)) (sq_nonneg r)
    linarith [pow_mul_rel_step x₀ (x n) a hr, pow_mul_rel_step (y n) y₀ (a - r) hr]
  have lim : Tendsto (fun n => dist x₀ (x n) ^ 2 + dist (y n) y₀ ^ 2) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := x₀)).dist hx).pow 2).add ((hy.dist (tendsto_const_nhds (x := y₀))).pow 2)
  have := ge_of_tendsto' lim bound
  exact nonpos_of_mul_nonpos_right this (by positivity)

theorem dist_pow_le_mul_average_sub_average {x y : RFiltration L} {R : ℝ} (hx : Eq5 x R) (hy : Eq5 y R)
    (h : ∀ a, x.step a ≤ y.step a) : dist x y ^ 2 ≤ 2 * R * (y.average - x.average) := by
  have e : ∫ p, |p.1 - p.2| ∂joint x y = y.average - x.average := by
    rw [average_eq_integral_one_joint x y, average_eq_integral_joint x y, ← integral_sub (integrable_eq_gt_joint x y) (integrable_eq_gt_one_joint x y)]
    refine integral_congr_ae ((one_le7 h).mono fun p hp => ?_)
    simp only [abs_sub_comm p.1, abs_of_nonneg (sub_nonneg.2 hp)]
  exact e ▸ (dist_pow_le_mul_integral_abs_one hx hy).1

theorem dist_aux_le_mul_dist {x y : RFiltration L} {R : ℝ≥0} (hy : Eq5 y R) : dist x (x.aux11 R) ≤ 2 * dist x y := by
  have h₁ := (lipschitzWith_one_aux (L := L) R).dist_le_mul y x
  rw [hy.aux_eq4, NNReal.coe_one, one_mul, dist_comm y x] at h₁
  linarith [dist_triangle x y (x.aux11 R)]

theorem dist_aux_le_mul_dist_aux (x : RFiltration L) {A B : ℝ≥0} (h : A ≤ B) : dist x (x.aux11 B) ≤ 2 * dist x (x.aux11 A) :=
  dist_aux_le_mul_dist ((aux323 x A).mono h)

theorem iff_const_sub_rFiltration {x : RFiltration L} {R : ℝ} : Eq5 x R ↔
    (∀ a, (const (-R) : RFiltration L).step a ≤ x.step a) ∧ ∀ a, x.step a ≤ (const R : RFiltration L).step a := by
  constructor
  · refine fun h => ⟨fun a => ?_, fun a => ?_⟩ <;> rw [const_rFiltration_step_eq_le_top_bot] <;> split_ifs with ha
    exacts [(h.low a ha).ge, bot_le, le_top, (h.high a (not_le.1 ha)).le]
  · exact fun h => ⟨fun a ha => top_unique ((const_rFiltration_step_eq_top ha).ge.trans (h.1 a)),
      fun a ha => bot_unique ((h.2 a).trans (const_rFiltration_step_eq ha).le)⟩

theorem Eq5.nrm_le_mul_sqrt_totalOf {x : RFiltration L} {R : ℝ} (h : Eq5 x R) (hR : 0 ≤ R) : nrm x ≤ R * √(totalOf L) := by
  refine (pow_le_pow_iff_left₀ (zero_le_nrm x) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt ValLattice.zero_le_totalOf]
  exact nrm_pow_le_pow (h.low _ le_rfl) h.high

theorem inner__indic_step_le_sum_mem_inner_ {J : Type*} (s : Finset J) {V y : RFiltration L} {z : J → RFiltration L}
    (pos : ∀ a, ∑ j ∈ s, inner_ (indic (V.step a)) (z j) ≤ inner_ (indic (V.step a)) y) (hm : y.average = ∑ j ∈ s, (z j).average)
    (h : inner_ V y ≤ ∑ j ∈ s, inner_ V (z j)) (a : ℝ) : inner_ (indic (V.step a)) y ≤ ∑ j ∈ s, inner_ (indic (V.step a)) (z j) := by
  obtain ⟨finPowDefEq, h6⟩ : ∃ finPowDefEq : RFiltration L → ℝ → ℝ,
      ∀ w b, finPowDefEq w b = inner_ (indic (V.step b)) w - if b ≤ 0 then w.average else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ → ℝ, ∀ b, ε b = inner_ (indic (V.step b)) y - ∑ j ∈ s, inner_ (indic (V.step b)) (z j) :=
    ⟨_, fun _ => rfl⟩
  have int : ∀ w, Integrable (finPowDefEq w) := fun w => funext (h6 w) ▸ integrable_eq_gt3 V w
  have eq : ∀ w, ∫ b, finPowDefEq w b = inner_ V w := fun w => by simp only [h6, ← inner__eq_inner__indic_step_sub]
  have split : ε = fun b => finPowDefEq y b - ∑ j ∈ s, finPowDefEq (z j) b := funext fun b => by
    simp only [hε, h6, hm, Finset.sum_sub_distrib]
    split_ifs <;> simp
  have integralIn : Integrable fun b => ∑ j ∈ s, finPowDefEq (z j) b := integrable_finsetSum s fun j _ => int _
  have i1 : Integrable ε := split ▸ (int y).sub integralIn
  have nonneg : 0 ≤ ε := fun b => hε b ▸ sub_nonneg.2 (pos b)
  have zero : ∫ b, ε b = 0 := by
    refine le_antisymm ?_ (integral_nonneg nonneg)
    rw [split, integral_sub (int _) integralIn, integral_finsetSum s fun j _ => int _]
    simpa only [eq, sub_nonpos] using h
  have ae := (integral_eq_zero_iff_of_nonneg nonneg i1).1 zero
  have cont : ∀ w : RFiltration L, Tendsto (fun b => inner_ (indic (V.step b)) w) (𝓝[<] a) (𝓝 (inner_ (indic (V.step a)) w)) :=
    fun w => ((continuous_eq_gt_inner__one.comp (Continuous.prodMk_left w)).tendsto _).comp (tendsto_eq_gt_indic_step_lt_indic V a)
  have h8 : Tendsto ε (𝓝[<] a) (𝓝 (ε a)) := by
    rw [funext hε]
    exact (cont y).sub (tendsto_finsetSum s fun j _ => cont _)
  have : ε a = 0 := by
    refine tendsto_nhds_unique_of_frequently_eq h8 tendsto_const_nhds
      ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
    by_contra! x2
    have := measure_mono_null (s := Ioo l a) (fun b hb => x2 b hb) ae
    simp [hl.not_ge] at this
  exact (sub_eq_zero.1 (hε a ▸ this)).le

end RFiltration
end CoreLib
