module

public import Arithmetic.CoreLib.MetricCone.InnerSubInnerLeNrmMulDist

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace MetricCone
variable {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X] {n n' x y z : X}
theorem nrm_eq_nrm_and (h : n ⊞₂ n' = 0) : nrm n' = nrm n ∧ inner_ n n' = -nrm n ^ 2 ∧ dist n n' = 2 * nrm n := by
  have h₁ : nrm n' = nrm n := by rw [← dist_eq_nrm2 n n', h, nrm]
  have h₂ : inner_ n n' = -nrm n ^ 2 := by
    have := nrm_pow_eq_nrm_pow_add_nrm n n'
    rw [h, h₁, nrm_zero_eq_zero] at this
    linarith
  refine ⟨h₁, h₂, ?_⟩
  rw [← pow_left_inj₀ dist_nonneg (mul_nonneg zero_le_two (zero_le_nrm n)) two_ne_zero, dist_pow_eq_pow_add, h₁, h₂]
  ring
theorem eq_zero49 (h : nrm n' = nrm n) (h' : inner_ n n' ≤ -nrm n ^ 2) : n ⊞₂ n' = 0 := by
  have h₁ : nrm (n ⊞₂ n') ^ 2 ≤ 0 := by rw [nrm_pow_eq_nrm_pow_add_nrm, h]; linarith
  exact nrm_eq_zero_iff.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₁ (sq_nonneg _)))
theorem smul_zero2 (h : n ⊞₂ n' = 0) (a : ℝ≥0) : a • n ⊞₂ a • n' = 0 := by rw [← smul_eq_smul, h, smul_zero_eq_zero]
theorem inner__add_inner__le (h : n ⊞₂ n' = 0) (z : X) : inner_ z n + inner_ z n' ≤ 0 := by simpa [h] using inner__add_inner__inner_ z n n'
theorem Struct39.symm (h : Struct39 n n' z) : Struct39 n' n z := (add_comm _ _).trans h
theorem struct_zero3 (n n' : X) : Struct39 n n' 0 := by simp [Struct39]
theorem struct50 (h : n ⊞₂ n' = 0) : Struct39 n n' n := by simp [Struct39, inner__eq_nrm_pow2, (nrm_eq_nrm_and h).2.1]
theorem Struct39.smul (hz : Struct39 n n' z) (a : ℝ≥0) : Struct39 n n' (a • z) := by
  rw [Struct39, inner__smul_eq_mul_inner_, inner__smul_eq_mul_inner_, ← mul_add, hz, mul_zero]
theorem Struct39.smul8 (hz : Struct39 n n' z) (a : ℝ≥0) : Struct39 (a • n) (a • n') z := by
  rw [Struct39, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, ← mul_add, hz, mul_zero]
theorem Struct39.box (h : n ⊞₂ n' = 0) (hx : Struct39 n n' x) (hy : Struct39 n n' y) : Struct39 n n' (x ⊞₂ y) := by
  have h₁ := inner__add_inner__inner_ n x y
  have h₂ := inner__add_inner__inner_ n' x y
  rw [inner__eq_inner_ n, inner__eq_inner_ n, inner__eq_inner_ n] at h₁
  rw [inner__eq_inner_ n', inner__eq_inner_ n', inner__eq_inner_ n'] at h₂
  exact le_antisymm (inner__add_inner__le h _) (by linarith [hx.ge, hy.ge])
theorem isClosed_abs_struct (n n' : X) : IsClosed {z | Struct39 n n' z} :=
  isClosed_eq ((continuous_eq_gt_inner__one.comp (.prodMk_left n)).add (continuous_eq_gt_inner__one.comp (.prodMk_left n'))) continuous_const
theorem isClosedConvex_abs_struct (h : n ⊞₂ n' = 0) : Convexity.IsClosedConvex {z | Struct39 n n' z} :=
  ⟨isClosed_abs_struct n n', memIcc2 (fun a _ hx => Struct39.smul hx a) fun _ hx _ hy => Struct39.box h hx hy, 0, struct_zero3 n n'⟩
theorem Struct39.inner__eq_inner__add_inner_2 (h : n ⊞₂ n' = 0) (hx : Struct39 n n' x) (hy : Struct39 n n' y) :
    inner_ n (x ⊞₂ y) = inner_ n x + inner_ n y := by
  have h₁ := inner__add_inner__inner_ n' x y
  have h₂ := inner__add_inner__le h (x ⊞₂ y)
  rw [inner__eq_inner_ n', inner__eq_inner_ n', inner__eq_inner_ n'] at h₁
  refine le_antisymm ?_ (inner__add_inner__inner_ n x y)
  rw [inner__eq_inner_ n, inner__eq_inner_ n, inner__eq_inner_ n]
  linarith [hx.ge, hy.ge]
theorem Struct39.aux340 (h : n ⊞₂ n' = 0) (hx : Struct39 n n' x) : x ⊞₂ n ⊞₂ n' = x := by
  obtain ⟨hn, hi, -⟩ := nrm_eq_nrm_and h
  have h₁ : nrm (x ⊞₂ n ⊞₂ n') ^ 2 = nrm x ^ 2 := by
    rw [nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm, inner__eq_inner_ _ n', Struct39.inner__eq_inner__add_inner_2 ((eq70 n' n).trans h) hx.symm (struct50 h).symm,
      inner__eq_inner_ n', inner__eq_inner_ n', hn, hi]
    linarith [hx.ge, hx.le]
  have h₂ := inner__add_inner__inner_ x (x ⊞₂ n) n'
  have h₃ := inner__add_inner__inner_ x x n
  have h₄ : dist x (x ⊞₂ n ⊞₂ n') ^ 2 ≤ 0 := by
    rw [inner__eq_nrm_pow2] at h₃
    rw [dist_pow_eq_pow_add, h₁]
    linarith [hx.ge]
  exact (eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₄ (sq_nonneg _)))).symm
theorem Struct39.inner__add_inner__inner_ (h : n ⊞₂ n' = 0) (hx : Struct39 n n' x) (hz : Struct39 n n' z) :
    inner_ z (x ⊞₂ n) = inner_ z x + inner_ z n := by
  have h₁ := MetricCone.inner__add_inner__inner_ z (x ⊞₂ n) n'
  rw [hx.aux340 h] at h₁
  exact le_antisymm (by linarith [hz.ge]) (MetricCone.inner__add_inner__inner_ z x n)
theorem Struct39.dist_dist2 (h : n ⊞₂ n' = 0) (hx : Struct39 n n' x) (hy : Struct39 n n' y) :
    dist (x ⊞₂ n) (y ⊞₂ n) = dist x y := by
  have h₁ := MetricCone.dist_dist2 x n y n
  have h₂ := MetricCone.dist_dist2 (x ⊞₂ n) n' (y ⊞₂ n) n'
  rw [hx.aux340 h, hy.aux340 h] at h₂
  rw [dist_self, add_zero] at h₁ h₂
  exact le_antisymm h₁ h₂
theorem Struct39.eq520 (h : n ⊞₂ n' = 0) (hx : Struct39 n n' x) (hy : Struct39 n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) := by
  have hn : nrm (x ⊞₂ y ⊞₂ n) ^ 2 = nrm (x ⊞₂ (y ⊞₂ n)) ^ 2 := by
    rw [nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm, inner__eq_inner_ _ n, hx.inner__eq_inner__add_inner_2 h hy, hy.inner__add_inner__inner_ h hx,
      inner__eq_inner_ n, inner__eq_inner_ n]
    ring
  refine eq298 (le_of_sq_le_sq hn.le (zero_le_nrm _)) ?_
  have h₁ := MetricCone.inner__add_inner__inner_ (x ⊞₂ y ⊞₂ n) y n
  have h₂ : ∀ z, inner_ z x + inner_ z y + inner_ z n ≤ inner_ (x ⊞₂ y ⊞₂ n) z := fun z => by
    rw [inner__eq_inner_ _ z]
    linarith [MetricCone.inner__add_inner__inner_ z (x ⊞₂ y) n, MetricCone.inner__add_inner__inner_ z x y]
  have hx' := h₂ x
  have hy' := h₂ y
  have hn' := h₂ n
  rw [inner__eq_nrm_pow2] at hx' hy' hn'
  rw [inner__eq_inner_ y x] at hy'
  rw [inner__eq_inner_ n x, inner__eq_inner_ n y] at hn'
  rw [nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm, hy.inner__add_inner__inner_ h hx]
  linarith
theorem Struct39.smul_eq_add_smul_and_add_smul (h : n ⊞₂ n' = 0) (hx : Struct39 n n' x) (a b : ℝ≥0) :
    x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n ∧ x ⊞₂ (a + b) • n ⊞₂ b • n' = x ⊞₂ a • n := by
  have ha := (struct50 h).smul a
  have h₁ : x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n := by
    rw [(hx.smul8 b).eq520 (smul_zero2 h b) (ha.smul8 b), smul_eq_add_smul5]
  exact ⟨h₁, by rw [← h₁, ((hx.box h ha).smul8 b).aux340 (smul_zero2 h b)]⟩
theorem aux447 {m m' : X} (h : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (h₁ : Struct39 n n' m) (h₂ : Struct39 n n' m') :
    (m ⊞₂ n) ⊞₂ (m' ⊞₂ n') = 0 ∧ ∀ z, Struct39 n n' z → Struct39 m m' z → Struct39 (m ⊞₂ n) (m' ⊞₂ n') z := by
  have h' : n' ⊞₂ n = 0 := (eq70 n' n).trans h
  obtain ⟨hn, hi, -⟩ := nrm_eq_nrm_and h
  obtain ⟨hn', hi', -⟩ := nrm_eq_nrm_and hm
  have h₃ : inner_ m n + inner_ m' n = 0 := by
    rw [inner__eq_inner_ m, inner__eq_inner_ m', ← h₁.inner__eq_inner__add_inner_2 h h₂, hm, inner__zero_eq_zero3]
  have e₁ : inner_ m n + inner_ m n' = 0 := h₁
  have e₂ : inner_ m' n + inner_ m' n' = 0 := h₂
  have hsq : nrm (m' ⊞₂ n') ^ 2 = nrm (m ⊞₂ n) ^ 2 := by
    rw [nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm, hn, hn']
    linarith
  refine ⟨eq_zero49 ((pow_left_inj₀ (zero_le_nrm _) (zero_le_nrm _) two_ne_zero).1 hsq) (le_of_eq ?_),
    fun z hz hz' => ?_⟩
  · rw [h₂.symm.inner__add_inner__inner_ h' (h₁.box h (struct50 h)).symm, inner__eq_inner_ _ m', inner__eq_inner_ _ n', h₁.inner__add_inner__inner_ h h₂,
      h₁.symm.inner__eq_inner__add_inner_2 h' (struct50 h).symm, nrm_pow_eq_nrm_pow_add_nrm, inner__eq_inner_ m' m, inner__eq_inner_ n' m, inner__eq_inner_ n' n, hi, hi']
    linarith
  · rw [Struct39, h₁.inner__add_inner__inner_ h hz, h₂.symm.inner__add_inner__inner_ h' hz.symm]
    linarith [hz.ge, hz.le, hz'.ge, hz'.le]
end MetricCone

end CoreLib
