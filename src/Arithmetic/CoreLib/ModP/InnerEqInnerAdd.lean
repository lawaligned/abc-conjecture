module

public import Arithmetic.CoreLib.ModP.DependsOnRV
import Arithmetic.CoreLib.MetricCone.DistEqDist

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFintypeImpZero
open MetricCone Convexity
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X]

private theorem fn230 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num

theorem mid_eq_mid3 {V u u' : X} (h : inner_ V (u ⊞₂ u') = inner_ V u + inner_ V u') :
    mid (u ⊞₂ V) (u' ⊞₂ V) = mid u u' ⊞₂ V := by
  refine (eq_geodPt2 fn230 ?_ ?_).symm
  · rw [dist_eq_dist2 h, ← dist_geodPt_eq_mul_dist u u' fn230]
    exact (dist_dist2 u V (mid u u') V).trans_eq (by rw [dist_self, add_zero, mid])
  · rw [dist_eq_dist2 h, ← dist_geodPt_eq_one_sub_mul_dist u u' fn230]
    exact (dist_dist2 (mid u u') V u' V).trans_eq (by rw [dist_self, add_zero, mid])

omit [MetricCone X] in
theorem mid_eq_mid2 {a b c d : X} (h₁ : dist c b ≤ dist (mid a b) (mid d c))
    (h₂ : dist a d ≤ dist (mid a b) (mid d c)) : mid a c = mid (mid a b) (mid d c) := by
  refine eq_geodPt2 fn230 ?_ ?_
  · have := dist_geodPt_le_one_sub_mul_dist a b a c fn230
    rw [dist_self, dist_comm b c] at this
    change dist (geodPt a b (1 / 2)) (geodPt a c (1 / 2)) ≤ _
    linarith
  · have := dist_geodPt_le_one_sub_mul_dist a c d c fn230
    rw [dist_self] at this
    change dist (geodPt a c (1 / 2)) (geodPt d c (1 / 2)) ≤ _
    linarith

omit [MetricCone X] in
theorem mul_dist_pow_add {a b c d : X} {β : ℝ} (h₀ : dist (mid a b) (mid d c) = β) (h₁ : dist c b = β)
    (h₂ : dist a d = β) : 2 * (dist a b ^ 2 + β ^ 2) ≤ dist a c ^ 2 + dist b d ^ 2 := by
  have ac : mid a c = mid (mid a b) (mid d c) := mid_eq_mid2 (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have field34 : mid b d = mid (mid a b) (mid d c) := by
    rw [mid_eq_mid a b, mid_eq_mid d c] at h₀ ⊢
    exact mid_eq_mid2 ((dist_comm _ _).trans (h₂.trans h₀.symm)).le ((dist_comm _ _).trans (h₁.trans h₀.symm)).le
  have cn := dist_mid_pow_le_dist_pow_add a b (mid (mid a b) (mid d c))
  have e₀ : dist (mid (mid a b) (mid d c)) (mid a b) = 1 / 2 * β := by
    rw [dist_comm, ← h₀]; exact dist_geodPt_eq_mul_dist _ _ fn230
  have e₁ : dist (mid (mid a b) (mid d c)) a = 1 / 2 * dist a c := by
    rw [dist_comm, ← ac]; exact dist_geodPt_eq_mul_dist _ _ fn230
  have e₂ : dist (mid (mid a b) (mid d c)) b = 1 / 2 * dist b d := by
    rw [dist_comm, ← field34]; exact dist_geodPt_eq_mul_dist _ _ fn230
  rw [e₀, e₁, e₂] at cn
  linarith

theorem inner__add_inner__add_inner__add_inner_ (x y x' y' : X) : inner_ x x' + inner_ x y' + (inner_ y x' + inner_ y y') ≤ inner_ (x ⊞₂ y) (x' ⊞₂ y') := by
  have h := inner__add_inner__inner_ (x' ⊞₂ y') x y
  rw [inner__eq_inner_ _ x, inner__eq_inner_ _ y, inner__eq_inner_ _ (x ⊞₂ y)] at h
  linarith [inner__add_inner__inner_ x x' y', inner__add_inner__inner_ y x' y']

section Prod
variable {𝒦 S2 : Set X} (h6 : ZeroZero 𝒦) (h8 : ZeroZero S2) (h : ∀ x ∈ 𝒦, ∀ y ∈ S2, inner_ x y = 0)

include h in
theorem nrm_pow_eq_nrm_pow_nrm {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ S2) : nrm (x ⊞₂ y) ^ 2 = nrm x ^ 2 + nrm y ^ 2 := by
  rw [nrm_pow_eq_nrm_pow_add_nrm, h x hx y hy, mul_zero, add_zero]

include h in
theorem dist_pow_le_dist_pow_add_dist {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ S2) (hy' : y' ∈ S2) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  have := inner__add_inner__add_inner__add_inner_ x y x' y'
  rw [h x hx y' hy', inner__eq_inner_ y x', h x' hx' y hy] at this
  rw [dist_pow_eq_pow_add, dist_pow_eq_pow_add x, dist_pow_eq_pow_add y, nrm_pow_eq_nrm_pow_nrm h hx hy, nrm_pow_eq_nrm_pow_nrm h hx' hy']
  linarith

include h8 h in
theorem dist_eq_dist8 {x y y' : X} (hx : x ∈ 𝒦) (hy : y ∈ S2) (hy' : y' ∈ S2) :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  rw [eq70 x, eq70 x]
  exact dist_eq_dist2 (by rw [h x hx _ (h8.box y hy y' hy'), h x hx y hy, h x hx y' hy', add_zero])

include h6 h8 h
theorem dist_pow_eq_dist3 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ S2) (hy' : y' ∈ S2) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have add : ∀ z ∈ S2, inner_ z (x ⊞₂ x') = inner_ z x + inner_ z x' := fun z hz => by
    rw [inner__eq_inner_ z, inner__eq_inner_ z, inner__eq_inner_ z, h _ (h6.box x hx x' hx') z hz, h x hx z hz, h x' hx' z hz, add_zero]
  have mem : mid x x' ∈ 𝒦 := by rw [mid_eq_one_div]; exact h6.smul _ _ (h6.box x hx x' hx')
  have low := mul_dist_pow_add (a := x ⊞₂ y) (b := x' ⊞₂ y) (c := x' ⊞₂ y') (d := x ⊞₂ y') (β := dist y y')
    (by rw [mid_eq_mid3 (add y hy), mid_eq_mid3 (add y' hy'), dist_eq_dist8 h8 h mem hy hy'])
    (by rw [dist_eq_dist8 h8 h hx' hy' hy, dist_comm]) (dist_eq_dist8 h8 h hx hy hy')
  rw [dist_eq_dist2 (add y hy)] at low
  have up := dist_pow_le_dist_pow_add_dist h hx' hx hy hy'
  rw [dist_comm x' x] at up
  linarith [dist_pow_le_dist_pow_add_dist h hx hx' hy hy']

theorem inner__eq_inner__add {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ S2) (hy' : y' ∈ S2) :
    inner_ (x ⊞₂ y) (x' ⊞₂ y') = inner_ x x' + inner_ y y' := by
  rw [inner_, dist_pow_eq_dist3 h6 h8 h hx hx' hy hy', nrm_pow_eq_nrm_pow_nrm h hx hy, nrm_pow_eq_nrm_pow_nrm h hx' hy', inner_, inner_]
  ring

theorem eq335 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ S2) (hy' : y' ∈ S2) :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have hxx := h6.box x hx x' hx'
  have h9 := h8.box y hy y' hy'
  have sq : nrm ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ^ 2 = nrm ((x ⊞₂ x') ⊞₂ (y ⊞₂ y')) ^ 2 := by
    rw [nrm_pow_eq_nrm_pow_nrm h hxx h9, nrm_pow_eq_nrm_pow_add_nrm, nrm_pow_eq_nrm_pow_add_nrm x x', nrm_pow_eq_nrm_pow_add_nrm y y', nrm_pow_eq_nrm_pow_nrm h hx hy,
      nrm_pow_eq_nrm_pow_nrm h hx' hy', inner__eq_inner__add h6 h8 h hx hx' hy hy']
    ring
  refine (eq298 ((sq_eq_sq₀ (zero_le_nrm _) (zero_le_nrm _)).1 sq).ge ?_).symm
  rw [sq, inner__eq_inner__add h6 h8 h hxx hx h9 hy, inner__eq_inner__add h6 h8 h hxx hx' h9 hy', nrm_pow_eq_nrm_pow_nrm h hxx h9,
    nrm_pow_eq_nrm_pow_add_nrm x x', nrm_pow_eq_nrm_pow_add_nrm y y']
  have h₁ := inner__add_inner__inner_ x x x'
  have h₂ := inner__add_inner__inner_ x' x x'
  have h₃ := inner__add_inner__inner_ y y y'
  have h₄ := inner__add_inner__inner_ y' y y'
  rw [inner__eq_nrm_pow2, inner__eq_inner_ _ (_ ⊞₂ _)] at h₁ h₂ h₃ h₄
  linarith [inner__eq_inner_ x x', inner__eq_inner_ y y']

end Prod

end CoreLib.ModP.NSFintypeImpZero
