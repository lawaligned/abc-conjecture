module

public import Arithmetic.CoreLib.Convexity.GeodPtEqGeodPtOneSubMulAdd

@[expose] public section

open Filter Topology Set
namespace CoreLib.Convexity.NSDistPowLe
variable {X : Type*} [MetricSpace X] [Convexity X]

def Pred31 (z x y : X) (t : ℝ) : Prop :=
  dist z (geodPt x y t) ^ 2 = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem Pred31.symm {z x y : X} {t : ℝ} (h : Pred31 z x y t) (ht : t ∈ Icc (0:ℝ) 1) : Pred31 z y x (1 - t) := by
  rw [Pred31, ← geodPt_eq_geodPt_one x y ht, h, dist_comm y x]
  ring

theorem Pred31.aux217 {z x y : X} {τ t : ℝ} (h : Pred31 z x y τ) (h0 : 0 < τ) (hle : τ ≤ t) (h1 : t ≤ 1) :
    Pred31 z x y t := by
  have htp : 0 < t := h0.trans_le hle
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨htp.le, h1⟩
  obtain ⟨r, rfl⟩ : ∃ r, τ = r * t := ⟨τ / t, by field_simp⟩
  have hr0 : 0 < r := (mul_pos_iff_of_pos_right htp).1 h0
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨hr0.le, le_of_mul_le_mul_right (by linarith) htp⟩
  have e := geodPt_eq_geodPt_one_sub_mul_add x y (left_mem_Icc.2 zero_le_one) ht hr
  rw [geodPt_zero_eq, mul_zero, zero_add] at e
  have h6 := dist_geodPt_pow_le_one_sub_mul x (geodPt x y t) z hr
  rw [e, h, dist_geodPt_eq_mul_dist x y ht] at h6
  exact le_antisymm (dist_geodPt_pow_le_one_sub_mul x y z ht) (le_of_mul_le_mul_left (by linarith) hr0)

theorem Pred31.all {z x y : X} {τ t : ℝ} (h : Pred31 z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    Pred31 z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.aux217 hτ.1 hle ht.2
  · have h' := (h.symm (Ioo_subset_Icc_self hτ)).aux217 (t := 1 - t) (by linarith [hτ.2]) (by linarith)
      (by linarith [ht.1])
    simpa using h'.symm ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem Pred31.pred_one_div {z x y : X} (h : Pred31 z x y (1 / 2)) : Pred31 y z x (1 / 2) := by
  have h6 : (1 / 3 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine le_antisymm (dist_geodPt_pow_le_one_sub_mul z x y one_div_mem_icc_zero_one) ?_
  rw [Pred31] at h
  have hzu := dist_geodPt_eq_mul_dist z x one_div_mem_icc_zero_one
  have hxu := dist_geodPt_eq_one_sub_mul_dist z x one_div_mem_icc_zero_one
  generalize geodPt z x (1 / 2) = u at hzu hxu ⊢
  have hz := dist_geodPt_pow_le_one_sub_mul u y z h6
  have hx := dist_geodPt_pow_le_one_sub_mul u y x h6
  have hy := dist_geodPt_eq_one_sub_mul_dist u y h6
  generalize geodPt u y (1 / 3) = q at hz hx hy
  have hq := dist_geodPt_pow_le_one_sub_mul x y q one_div_mem_icc_zero_one
  have h8 := dist_triangle z q (geodPt x y (1 / 2))
  have hP : 0 ≤ dist z (geodPt x y (1 / 2)) := dist_nonneg
  generalize geodPt x y (1 / 2) = p at h hq h8 hP
  rw [hzu] at hz
  rw [dist_comm x u, hxu, dist_comm x q] at hx
  rw [hy] at hq
  rw [dist_comm y u, dist_comm y z, dist_comm y x]
  have hsq := pow_le_pow_left₀ hP h8 2
  have h9 : dist z q - 2 * dist q p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have h3 := pow_le_pow_left₀ hP (show dist z p ≤ 3 * dist q p by linarith) 2
  linarith

theorem one_div_mem_ioo : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem Pred31.aux344 {z x y : X} {τ t : ℝ} (h : Pred31 z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    Pred31 y z x t := (h.all hτ one_div_mem_icc_zero_one).pred_one_div.all one_div_mem_ioo ht

theorem dist_geodPt_pow_eq_pow_mul_dist {x y z : X} {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (h : Pred31 z x y τ) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : dist (geodPt z x s) (geodPt z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2 - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) := by
  have h₁ : Pred31 y z x s := h.aux344 hτ hs
  have h₂ : Pred31 y z x (1 / 2 * s) := h.aux344 hτ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have e := geodPt_eq_geodPt_one_sub_mul_add z x (left_mem_Icc.2 zero_le_one) hs one_div_mem_icc_zero_one
  rw [geodPt_zero_eq, mul_zero, zero_add] at e
  have h₃ : Pred31 y z (geodPt z x s) (1 / 2) := by
    rw [Pred31, e, h₂, h₁, dist_geodPt_eq_mul_dist z x hs]
    ring
  have h₄ := (h₃.aux344 one_div_mem_ioo (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  rw [Pred31, ← geodPt_eq_geodPt_one z y ht, dist_comm (geodPt z x s) y, h₁, dist_comm (geodPt z x s) z,
    dist_geodPt_eq_mul_dist z x hs] at h₄
  rw [h₄, dist_comm y z, dist_comm y x]
  ring

end CoreLib.Convexity.NSDistPowLe
