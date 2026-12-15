module

public import Arithmetic.CoreLib.ProjLine.ConstEqEqEqInner
public import Arithmetic.CoreLib.ProjLine.InnerFinEqIndic

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem NS313.inner__inner__add_nrm {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X] (p p' y y' : X) :
    inner_ y y' - √(dist p p' ^ 2 + nrm y ^ 2 - 2 * (inner_ p' y - inner_ p y)) * nrm y' ≤ inner_ p' y' - inner_ p y' := by
  have imp2 : dist (p ⊞₂ y) p' ≤ √(dist p p' ^ 2 + nrm y ^ 2 - 2 * (inner_ p' y - inner_ p y)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := inner__add_inner__inner_ p' p y
    rw [dist_pow_eq_pow_add, dist_pow_eq_pow_add, nrm_pow_eq_nrm_pow_add_nrm, inner__eq_inner_ _ p', inner__eq_inner_ p p']
    linarith
  have h₁ := (inner__sub_inner__le_nrm_mul_dist y' _ _).trans (mul_le_mul_of_nonneg_left imp2 (zero_le_nrm y'))
  have h₂ := inner__add_inner__inner_ y' p y
  rw [inner__eq_inner_ y y', inner__eq_inner_ p' y', inner__eq_inner_ p y']
  linarith

namespace Struct21
variable (c : Struct21 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

def inner_Inner_ (z z' : M.F) (q : ℕ) : ℝ := inner_ (finEqGtAuxDef z' q) (c.fn125 g hg q) - inner_ (finEqGtAuxDef z q) (c.fn125 g hg q)

theorem tendsto_eq_gt_innerInner (z z' : M.F) :
    Tendsto (fun q : ℕ => c.inner_Inner_ hg z z' q / q) atTop (𝓝 (c.eqEq3 g z' - c.eqEq3 g z)) := by
  simpa only [inner_Inner_, ← sub_div, sub_sub_sub_cancel_right] using (c.tendsto_eq_gt14 hg z').sub (c.tendsto_eq_gt14 hg z)
end Struct21

theorem NS313.le94 {u v : ℕ → ℝ} {a b : ℝ} (hu : Tendsto (fun q : ℕ => u q / q) atTop (𝓝 a))
    (fn94 : Tendsto (fun q : ℕ => v q / q) atTop (𝓝 b)) (h : ∀ q, u q ≤ v q) : a ≤ b :=
  le_of_tendsto_of_tendsto' hu fn94 fun q => div_le_div_of_nonneg_right (h q) q.cast_nonneg

theorem NS313.tendsto2 (a : ℝ) : Tendsto (fun q : ℕ => q * a / q) atTop (𝓝 a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [mul_div_cancel_left₀ _ (by positivity)]

theorem NS313.sqrt_mul_sqrt_mul (q : ℕ) (a b : ℝ) : √q * a * (√q * b) = q * (a * b) := by
  rw [mul_mul_mul_comm, Real.mul_self_sqrt q.cast_nonneg]

end ProjLine
end CoreLib
