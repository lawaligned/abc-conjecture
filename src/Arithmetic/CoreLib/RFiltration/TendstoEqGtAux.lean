module

public import Arithmetic.CoreLib.TopMemBot.PowMulRelStep
public import Arithmetic.CoreLib.RFiltration.DistAuxEqDist

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace CoreLib
namespace RFiltration
open MetricCone ModularVal
variable {L : Type*} [ValLattice L]

theorem step_le_step_sub (x y : RFiltration L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    val (x.step a) ≤ val (y.step (a - r)) + dist x y ^ 2 / r ^ 2 := by
  have h : rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 / r ^ 2 :=
    (le_div_iff₀' (by positivity)).2 (pow_mul_rel_step x y a hr)
  have := le79 (inf_le_right : x.step a ⊓ y.step (a - r) ≤ _)
  rw [rel] at h
  linarith

theorem step_le_step {L' : Type*} [ValLattice L'] {α : Type*} {l : Filter α} [l.NeBot] {x : α → RFiltration L}
    {y : α → RFiltration L'} {x₀ : RFiltration L} {y₀ : RFiltration L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) ≤ val ((y n).step a)) (a : ℝ) : val (x₀.step a) ≤ val (y₀.step a) := by
  refine ge_of_tendsto (tendsto_eq_gt_step_lt_step y₀ a) (eventually_nhdsWithin_of_forall fun b (hb : b < a) => ?_)
  have hr : 0 < (a - b) / 2 := by linarith
  set r := (a - b) / 2 with hrd
  have lim : Tendsto (fun n => val (y₀.step b) + dist (y n) y₀ ^ 2 / r ^ 2 + dist x₀ (x n) ^ 2 / r ^ 2) l
      (𝓝 (val (y₀.step b) + dist y₀ y₀ ^ 2 / r ^ 2 + dist x₀ x₀ ^ 2 / r ^ 2)) :=
    ((((hy.dist tendsto_const_nhds).pow 2).div_const _).const_add _).add
      (((tendsto_const_nhds.dist hx).pow 2).div_const _)
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := step_le_step_sub x₀ (x n) a hr
  have h₂ := step_le_step_sub (y n) y₀ (a - r) hr
  rw [show a - r - r = b by rw [hrd]; ring] at h₂
  linarith [h n (a - r)]

theorem lawOn_eq_lawOn2 {L' : Type*} [ValLattice L'] {α : Type*} {l : Filter α} [l.NeBot] {x : α → RFiltration L}
    {y : α → RFiltration L'} {x₀ : RFiltration L} {y₀ : RFiltration L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) = val ((y n).step a)) : x₀.lawOn = y₀.lawOn :=
  lawOn_eq _ fun a => by
    rw [real_ici_eq_step]
    exact le_antisymm (step_le_step hy hx (fun n b => (h n b).ge) a)
      (step_le_step hx hy (fun n b => (h n b).le) a)

theorem smul_le_smul (t : ℝ≥0) {x y : RFiltration L} (h : x ≤ y) : t • x ≤ t • y := fun a => by
  rw [smul_eq11, smul_eq11, rescaleBy_step_eq_zero, rescaleBy_step_eq_zero]
  split_ifs
  exacts [le_rfl, h _]

theorem aux_le_aux2 (A : ℝ≥0) {x y : RFiltration L} (h : x ≤ y) : x.aux11 A ≤ y.aux11 A := fun a => by
  rw [aux_step_eq_le, aux_step_eq_le]
  split_ifs
  exacts [le_rfl, h _, le_rfl]

theorem smul_aux_eq_smul_aux_mul {t : ℝ≥0} (ht : t ≠ 0) (x : RFiltration L) (c : ℝ) :
    t • x.aux30 c = (t • x).aux30 (t * c) := by
  refine RFiltration.ext (funext fun a => ?_)
  rw [smul_step_step ht, aux_step_eq_step_sub, aux_step_eq_step_sub, smul_step_step ht, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)]

theorem tendsto_eq_gt_aux {α : Type*} {l : Filter α} {x : α → RFiltration L} {c : α → ℝ} {x₀ : RFiltration L} {c₀ : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => (x n).aux30 (c n)) l (𝓝 (x₀.aux30 c₀)) := by
  have bound : ∀ n, dist ((x n).aux30 (c n)) (x₀.aux30 c₀) ≤ dist (x n) x₀ + |c n - c₀| * √(totalOf L) :=
    fun n => (dist_triangle _ (x₀.aux30 (c n)) _).trans (add_le_add (dist_aux_eq_dist2 _ _ _).le
      (dist_le_mul_sqrt_totalOf (abs_nonneg _) (fun a => x₀.anti (by linarith [le_abs_self (c n - c₀)]))
        fun a => x₀.anti (by linarith [neg_abs_le (c n - c₀)])))
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) bound ?_)
  simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add ((hc.sub_const c₀).abs.mul_const √(totalOf L))

end RFiltration
end CoreLib
