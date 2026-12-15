module

public import Arithmetic.CoreLib.ConvexityImports

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq

class MetricSpaceZeroMulAction (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where
  box : X → X → X
  inner_ : X → X → ℝ
  inner__eq_inner_ : ∀ x y, inner_ x y = inner_ y x
  dist_pow_eq_integral_pow : ∀ x y, dist x y ^ 2 = inner_ x x + inner_ y y - 2 * inner_ x y
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  inner__smul_eq_inner_ : ∀ (t : ℝ≥0) x y, inner_ (t • x) y = t * inner_ x y
  inner_AddInner_ : ∀ z x y, inner_ z x + inner_ z y ≤ inner_ z (box x y)
  eq70 : ∀ x y, box x y = box y x
  zero_eq : ∀ x, box x 0 = x
  smul_eq_smul : ∀ (t : ℝ≥0) x y, t • box x y = box (t • x) (t • y)
  geZeroBox : ∀ (s t : ℝ≥0) (x : X), box (s • x) (t • x) = (s + t) • x
  inner_BoxEq : ∀ x y, inner_ (box x y) (box x y) = inner_ x x + inner_ y y + 2 * inner_ x y
  distBoxLe : ∀ x y y', dist (box x y) (box x y') ≤ dist y y'

export MetricSpaceZeroMulAction (inner_)
infixl:65 " ⊞ " => MetricSpaceZeroMulAction.box

noncomputable abbrev nrm {X : Type*} [MetricSpaceZeroMulAction X] (x : X) : ℝ := dist x 0

section Sec126
variable {Y : Type*} [MetricSpace Y] [MetricCone Y] [Convexity Y]
theorem inner__eq_inner_16 (x y : Y) : MetricCone.inner_ x y = MetricCone.inner_ y x := MetricCone.inner__eq_inner_ x y
theorem dist_pow_eq_inner_ (x y : Y) : dist x y ^ 2 = MetricCone.inner_ x x + MetricCone.inner_ y y - 2 * MetricCone.inner_ x y := by
  rw [MetricCone.inner__eq_nrm_pow2, MetricCone.inner__eq_nrm_pow2, MetricCone.dist_pow_eq_pow_add]
theorem inner__smul_eq_mul3 (t : ℝ≥0) (x y : Y) : MetricCone.inner_ (t • x) y = t * MetricCone.inner_ x y := MetricCone.inner__smul_eq_mul_inner_ t x y
theorem box_eq_box (x y : Y) : MetricCone.box x y = MetricCone.box y x := MetricCone.eq70 x y
theorem box_zero_eq (x : Y) : MetricCone.box x 0 = x := MetricCone.zero_eq x
theorem smul_box_eq_box (t : ℝ≥0) (x y : Y) : t • MetricCone.box x y = MetricCone.box (t • x) (t • y) :=
  MetricCone.smul_eq_smul t x y
theorem box_smul_eq_add (s t : ℝ≥0) (x : Y) : MetricCone.box (s • x) (t • x) = (s + t) • x :=
  MetricCone.smul_eq_add_smul5 s t x
theorem inner__box_eq_inner_ (x y : Y) : MetricCone.inner_ (MetricCone.box x y) (MetricCone.box x y) =
    MetricCone.inner_ x x + MetricCone.inner_ y y + 2 * MetricCone.inner_ x y := by
  rw [MetricCone.inner__eq_nrm_pow2, MetricCone.inner__eq_nrm_pow2, MetricCone.inner__eq_nrm_pow2, MetricCone.nrm_pow_eq_nrm_pow_add_nrm]
theorem dist_box_le_dist (x y y' : Y) : dist (MetricCone.box x y) (MetricCone.box x y') ≤ dist y y' := by
  simpa only [dist_self, zero_add] using MetricCone.dist_dist2 x y x y'
end Sec126

@[reducible] noncomputable def MetricSpaceZeroMulAction.toMetricSpaceEqMetricSpace {Y : Type*} [MetricSpace Y] [MetricCone Y] [Convexity Y] (S : Set Y)
    (h0 : (0 : Y) ∈ S) (hs : ∀ (t : ℝ≥0), ∀ x ∈ S, t • x ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, MetricCone.box x y ∈ S) :
    MetricSpaceZeroMulAction S where
  toMetricSpace := Subtype.metricSpace
  zero := ⟨0, h0⟩
  smul t x := ⟨t • x.1, hs t x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul ℝ≥0 x.1)
  mul_smul s t x := Subtype.ext (mul_smul s t x.1)
  box x y := ⟨MetricCone.box x.1 y.1, hb _ x.2 _ y.2⟩
  inner_ x y := MetricCone.inner_ x.1 y.1
  inner__eq_inner_ x y := inner__eq_inner_16 x.1 y.1
  dist_pow_eq_integral_pow x y := dist_pow_eq_inner_ x.1 y.1
  zero_smul' x := Subtype.ext (MetricCone.zero_smul' x.1)
  inner__smul_eq_inner_ t x y := inner__smul_eq_mul3 t x.1 y.1
  inner_AddInner_ z x y := MetricCone.inner__add_inner__inner_ z.1 x.1 y.1
  eq70 x y := Subtype.ext (box_eq_box x.1 y.1)
  zero_eq x := Subtype.ext (box_zero_eq x.1)
  smul_eq_smul t x y := Subtype.ext (smul_box_eq_box t x.1 y.1)
  geZeroBox s t x := Subtype.ext (box_smul_eq_add s t x.1)
  inner_BoxEq x y := inner__box_eq_inner_ x.1 y.1
  distBoxLe x y y' := dist_box_le_dist x.1 y.1 y'.1

namespace MetricSpaceZeroMulAction
variable {X : Type*} [MetricSpaceZeroMulAction X]
@[simp] theorem inner__zero_eq_zero (x : X) : inner_ 0 x = 0 := by
  rw [← zero_smul' x, inner__smul_eq_inner_, NNReal.coe_zero, zero_mul]
@[simp] theorem inner__zero_eq_zero2 (x : X) : inner_ x 0 = 0 := by rw [inner__eq_inner_, inner__zero_eq_zero]
theorem nrm_pow_eq (x : X) : nrm x ^ 2 = inner_ x x := by
  rw [dist_pow_eq_integral_pow, inner__zero_eq_zero2, inner__zero_eq_zero2, mul_zero, add_zero, sub_zero]
@[simp] theorem smul_zero_eq_zero2 (t : ℝ≥0) : t • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]
theorem inner__smul_eq_mul2 (t : ℝ≥0) (x y : X) : inner_ x (t • y) = t * inner_ x y := by rw [inner__eq_inner_, inner__smul_eq_inner_, inner__eq_inner_]
theorem inner__eq (x y : X) : inner_ x y = (nrm x ^ 2 + nrm y ^ 2 - dist x y ^ 2) / 2 := by
  rw [nrm_pow_eq, nrm_pow_eq, dist_pow_eq_integral_pow]
  ring
theorem abs_inner__abs_le_nrm_mul_nrm (x y : X) : |inner_ x y| ≤ nrm x * nrm y := by
  have h₁ : dist x y ≤ nrm x + nrm y := dist_triangle_right x y 0
  have h₂ : |nrm x - nrm y| ≤ dist x y := abs_dist_sub_le x y 0
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₄
  rw [inner__eq, abs_le]
  constructor <;> linarith
theorem dist_smul_eq_mul_dist (t : ℝ≥0) (x y : X) : dist (t • x) (t • y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_pow_eq_integral_pow, dist_pow_eq_integral_pow]
  simp only [inner__smul_eq_inner_, inner__smul_eq_mul2]
  ring
theorem nrm_smul_eq_mul_nrm (t : ℝ≥0) (x : X) : nrm (t • x) = t * nrm x := by
  rw [nrm, nrm, ← dist_smul_eq_mul_dist, smul_zero_eq_zero2]
theorem dist_smul_eq_abs_sub_abs_mul (s t : ℝ≥0) (x : X) : dist (s • x) (t • x) = |(s : ℝ) - t| * nrm x := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, dist_pow_eq_integral_pow, nrm_pow_eq]
  simp only [inner__smul_eq_inner_, inner__smul_eq_mul2]
  ring
theorem inner__sub_inner__le (x y y' : X) : inner_ x y - inner_ x y' ≤ nrm x * dist y y' := by
  have field35 : ∀ t : ℝ≥0, t * (2 * (inner_ x y - inner_ x y' - nrm x * dist y y')) ≤
      inner_ y y + 2 * nrm y * dist y y' + dist y y' ^ 2 := fun t => by
    have h₁ := pow_le_pow_left₀ dist_nonneg (dist_triangle (t • x) y y') 2
    have h₂ : dist (t • x) y ≤ t * nrm x + nrm y := nrm_smul_eq_mul_nrm t x ▸ dist_triangle_right (t • x) y 0
    have h₃ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := y) (y := y'))
    have h₄ : 0 ≤ inner_ y' y' := nrm_pow_eq y' ▸ sq_nonneg _
    rw [add_sq, dist_pow_eq_integral_pow (t • x) y, dist_pow_eq_integral_pow (t • x) y', inner__smul_eq_inner_ t x y, inner__smul_eq_inner_ t x y'] at h₁
    linarith
  by_contra h
  have hpos : 0 < 2 * (inner_ x y - inner_ x y' - nrm x * dist y y') := by linarith
  obtain ⟨t, ht⟩ := exists_nat_gt
    ((inner_ y y + 2 * nrm y * dist y y' + dist y y' ^ 2) / (2 * (inner_ x y - inner_ x y' - nrm x * dist y y')))
  rw [div_lt_iff₀ hpos] at ht
  exact absurd (field35 t) (not_le.2 ht)
theorem dist_le_dist_add (x x' y y' : X) : dist (x ⊞ y) (x' ⊞ y') ≤ dist x x' + dist y y' := by
  refine (dist_triangle _ (x' ⊞ y) _).trans (add_le_add ?_ (distBoxLe x' y y'))
  rw [eq70 x y, eq70 x' y]
  exact distBoxLe y x x'
theorem dist_le_nrm (x y : X) : dist x (x ⊞ y) ≤ nrm y := by
  simpa only [zero_eq, dist_comm (0 : X) y] using distBoxLe x 0 y
theorem fn50 (z x y : X) : dist z ((1 / 2 : ℝ≥0) • (x ⊞ y)) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have h := inner_AddInner_ z x y
  simp only [dist_pow_eq_integral_pow, inner__smul_eq_inner_, inner__smul_eq_mul2, inner_BoxEq]
  push_cast
  linarith
theorem continuous_eq_gt_inner__one : Continuous fun p : X × X => inner_ p.1 p.2 := by
  simp only [inner__eq]
  fun_prop
theorem continuous_eq_gt_one : Continuous fun p : X × X => p.1 ⊞ p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => dist_le_dist_add q.1 p.1 q.2 p.2) ?_
  exact (by fun_prop : Continuous fun q : X × X => dist q.1 p.1 + dist q.2 p.2).tendsto' p 0 (by simp)
theorem continuous_ge_zero_eq : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => dist_triangle _ (q.1 • p.2) _) ?_
  simp only [dist_smul_eq_mul_dist, dist_smul_eq_abs_sub_abs_mul]
  exact (by fun_prop : Continuous fun q : ℝ≥0 × X =>
    q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * nrm p.2).tendsto' p 0 (by simp)
end MetricSpaceZeroMulAction

structure CombImpGe (X : Type*) [MetricSpaceZeroMulAction X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
  comb : (ι → ℝ≥0) → X
  add_eq_add : ∀ a b, comb (a + b) = comb a ⊞ comb b
  smulEq2 : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
  inner__eq_sum_mul : ∀ a b, inner_ (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j

namespace CombImpGe
variable {X : Type*} [MetricSpaceZeroMulAction X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : CombImpGe X ι Γ)
theorem zero_eq_zero7 : c.comb 0 = 0 := by
  rw [← MetricSpaceZeroMulAction.zero_smul' (c.comb 0), ← c.smulEq2, smul_zero]
theorem dist_comb_pow_eq (a b : ι → ℝ≥0) :
    dist (c.comb a) (c.comb b) ^ 2 = ∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j) := by
  rw [MetricSpaceZeroMulAction.dist_pow_eq_integral_pow, two_mul]
  nth_rw 2 [MetricSpaceZeroMulAction.inner__eq_inner_ (c.comb a) (c.comb b)]
  simp only [c.inner__eq_sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem continuous_comb : Continuous c.comb := by
  refine continuous_iff_continuousAt.2 fun b => tendsto_iff_dist_tendsto_zero.2 ?_
  have h : (fun a => dist (c.comb a) (c.comb b)) =
      fun a => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by
    funext a
    rw [← c.dist_comb_pow_eq, Real.sqrt_sq dist_nonneg]
  rw [h]
  exact (by fun_prop : Continuous fun a : ι → ℝ≥0 =>
    √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j))).tendsto' b 0 (by simp)
theorem inner__comb_sum_smul {κ : Type*} [Fintype κ] (b : κ → ℝ≥0) (e : κ → ι → ℝ≥0) (a : ι → ℝ≥0) :
    inner_ (c.comb (∑ k, b k • e k)) (c.comb a) = ∑ k, b k * inner_ (c.comb (e k)) (c.comb a) := by
  simp only [c.inner__eq_sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_sum, NNReal.coe_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
theorem eq_sum_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ≥0) :
    ∃ c' : CombImpGe X κ fun k l => inner_ (c.comb (e k)) (c.comb (e l)),
      (∀ b, c'.comb b = c.comb (∑ k, b k • e k)) ∧ ∀ k, c'.comb (Pi.single k 1) = c.comb (e k) := by
  refine ⟨⟨fun b => c.comb (∑ k, b k • e k), fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, fun _ => rfl, fun k => ?_⟩
  · simp only [← c.add_eq_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · simp only [← c.smulEq2, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  · rw [c.inner__comb_sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MetricSpaceZeroMulAction.inner__eq_inner_, c.inner__comb_sum_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [MetricSpaceZeroMulAction.inner__eq_inner_]
    ring
  · simp [Pi.single_apply]
end CombImpGe

end CoreLib.NSAbsFinEq
