module

public import Arithmetic.CoreLib.Convexity.IsClosedConvex
public import Arithmetic.CoreLib.Convexity.DistPowLe

@[expose] public section

open Filter Topology Set
namespace CoreLib.Convexity.NSDistPowLe
variable {X : Type*} [MetricSpace X] [Convexity X]

theorem distPow_geodPt (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : DistPowLe x y t (geodPt x y t) := fun z => dist_geodPt_pow_le_one_sub_mul x y z ht

theorem one_div_mem_icc_zero_one : (1 / 2 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem dist_geodPt_eq_mul_dist (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist x (geodPt x y t) = t * dist x y :=
  (distPow_geodPt x y ht).left ht

theorem dist_geodPt_eq_one_sub_mul_dist (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist (geodPt x y t) y = (1 - t) * dist x y :=
  (distPow_geodPt x y ht).right ht

theorem dist_geodPt_eq_abs (x y : X) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (geodPt x y s) (geodPt x y t) = |s - t| * dist x y := (distPow_geodPt x y hs).dist_eq_dist10 (distPow_geodPt x y ht) hs ht

theorem eq_geodPt2 {x y p : X} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = geodPt x y t := by
  have e₁ : dist p x = t * dist x y := by linarith [dist_triangle x p y, dist_comm p x]
  have e₂ : dist p y = (1 - t) * dist x y := by linarith [dist_triangle x p y]
  have h := dist_geodPt_pow_le_one_sub_mul x y p ht
  rw [e₁, e₂] at h
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem geodPt_zero_eq (x y : X) : geodPt x y 0 = x := (eq_geodPt2 (by simp) (by simp) (by simp)).symm

theorem geodPt_eq_geodPt_one (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : geodPt x y t = geodPt y x (1 - t) := by
  refine eq_geodPt2 ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_ ?_
  · rw [dist_comm, dist_geodPt_eq_one_sub_mul_dist x y ht, dist_comm]
  · rw [dist_comm, dist_geodPt_eq_mul_dist x y ht, dist_comm, sub_sub_cancel]

theorem mid_eq_mid (x y : X) : mid x y = mid y x := by
  rw [mid, geodPt_eq_geodPt_one x y one_div_mem_icc_zero_one, mid]
  norm_num

theorem dist_mid_pow_le_dist_pow_add (x y z : X) : dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  linarith [show dist z (mid x y) ^ 2 ≤ _ from dist_geodPt_pow_le_one_sub_mul x y z one_div_mem_icc_zero_one]

theorem mem62 {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (1 - t) * r + t * s ∈ Icc (0:ℝ) 1 :=
  convex_Icc (0:ℝ) 1 hr hs (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

theorem geodPt_eq_geodPt_one_sub_mul_add (x y : X) {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : geodPt (geodPt x y r) (geodPt x y s) t = geodPt x y ((1 - t) * r + t * s) := by
  have hu := mem62 hr hs ht
  refine (eq_geodPt2 ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · rw [dist_geodPt_eq_abs x y hr hu, dist_geodPt_eq_abs x y hr hs, show r - ((1 - t) * r + t * s) = t * (r - s) by ring,
      abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · rw [dist_geodPt_eq_abs x y hu hs, dist_geodPt_eq_abs x y hr hs,
      show (1 - t) * r + t * s - s = (1 - t) * (r - s) by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2),
      mul_assoc]

theorem geodPt_eq_geodPt2 {Y : Type*} [MetricSpace Y] [Convexity Y] {f : X → Y} (hf : LipschitzWith 1 f) {x y : X}
    (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : f (geodPt x y t) = geodPt (f x) (f y) t := by
  refine eq_geodPt2 ht ?_ ?_
  · simpa [h, dist_geodPt_eq_mul_dist x y ht] using hf.dist_le_mul x (geodPt x y t)
  · simpa [h, dist_geodPt_eq_one_sub_mul_dist x y ht] using hf.dist_le_mul (geodPt x y t) y

theorem dist_geodPt_le_mul (x y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (geodPt x y t) (geodPt x y' t) ≤ t * dist y y' := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ht.1 dist_nonneg)
  have h₁ := dist_geodPt_pow_le_one_sub_mul x y' (geodPt x y t) ht
  have h₂ := mul_le_mul_of_nonneg_left (dist_geodPt_pow_le_one_sub_mul x y y' ht) ht.1
  rw [dist_comm _ x, dist_geodPt_eq_mul_dist x y ht, dist_comm _ y'] at h₁
  rw [dist_comm y' x, dist_comm y' y] at h₂
  linarith

theorem dist_geodPt_le_one_sub_mul_dist (x y x' y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (geodPt x y t) (geodPt x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' := by
  have h₁ := dist_geodPt_le_mul x y y' ht
  have h₂ := dist_geodPt_le_mul y' x x' (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [← geodPt_eq_geodPt_one x y' ht, ← geodPt_eq_geodPt_one x' y' ht] at h₂
  linarith [dist_triangle (geodPt x y t) (geodPt x y' t) (geodPt x' y' t)]

theorem tendsto_eq_gt_geodPt {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ)) (h : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (hτ : τ ∈ Icc (0:ℝ) 1) : Tendsto (fun i => geodPt (x i) (y i) (t i)) l (𝓝 (geodPt a b τ)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx hy ⊢
  have hlim := (((ht.const_sub 1).mul hx).add (ht.mul hy)).add ((ht.sub_const τ).abs.mul_const (dist a b))
  simp only [mul_zero, sub_self, abs_zero, zero_mul, add_zero] at hlim
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hlim
  rw [← dist_geodPt_eq_abs a b (h i) hτ]
  linarith [dist_geodPt_le_one_sub_mul_dist (x i) (y i) a b (h i), dist_triangle (geodPt (x i) (y i) (t i)) (geodPt a b (t i)) (geodPt a b τ)]

theorem mul_one_sub_mul (x x' y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t * (1 - t) * (dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2)
      ≤ (1 - t) ^ 2 * dist x x' ^ 2 + t ^ 2 * dist y y' ^ 2 := by
  have ht' := sub_nonneg.2 ht.2
  have h₁ := mul_le_mul_of_nonneg_left (dist_geodPt_pow_le_one_sub_mul x' y x ht) ht'
  have h₂ := mul_le_mul_of_nonneg_left (dist_geodPt_pow_le_one_sub_mul x' y y' ht) ht.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (dist_triangle_right x y' (geodPt x' y t)) 2)
    (mul_nonneg ht.1 ht')
  rw [dist_comm y' x', dist_comm y' y] at h₂
  linarith [sq_nonneg ((1 - t) * dist x (geodPt x' y t) - t * dist y' (geodPt x' y t))]

theorem add_le5 (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have h := mul_one_sub_mul a b d c one_div_mem_icc_zero_one
  rw [dist_comm a d, dist_comm d c] at h
  linarith

theorem aux22 (x x' y y' : X) : dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' := by
  rcases eq_or_ne x x' with rfl | hx
  · simp
  rcases eq_or_ne y y' with rfl | hy
  · simp
  have ha := dist_pos.2 hx
  have hb := dist_pos.2 hy
  have hab := add_pos ha hb
  have h := mul_one_sub_mul x x' y y' (t := dist x x' / (dist x x' + dist y y'))
    ⟨by positivity, (div_le_one hab).2 (by linarith)⟩
  rw [show 1 - dist x x' / (dist x x' + dist y y') = dist y y' / (dist x x' + dist y y') by field_simp; ring] at h
  refine le_of_mul_le_mul_left (h.trans_eq ?_) (mul_pos (div_pos ha hab) (div_pos hb hab))
  ring

end CoreLib.Convexity.NSDistPowLe
