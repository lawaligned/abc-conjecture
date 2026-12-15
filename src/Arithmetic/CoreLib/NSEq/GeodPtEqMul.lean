module

public import Arithmetic.CoreLib.PlaneEqGtDefSum

@[expose] public section

open Finset Filter Topology

namespace CoreLib

namespace NSEq17
variable {P : Type}

theorem eq285 (F : ImpZeroImp P) {x y : P} (h : F.d x y = 0) (w : P) : F.d x w = F.d y w := by
  have h1 := F.le_add4 x y w
  have h2 := F.le_add4 y x w
  rw [F.eq137 y x] at h2
  linarith

theorem eq294 (F : ImpZeroImp P) {x y : P} (h : F.d x y = 0) (w : P) : F.d w x = F.d w y := by
  rw [F.eq137 w x, F.eq137 w y, eq285 F h]

theorem eq_zero31 (F : ImpZeroImp P) {x y : P} (h : F.d x y ^ 2 ≤ 0) : F.d x y = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))

theorem le92 (F : ImpZeroImp P) {x y : P} {b : ℝ} (hb : 0 ≤ b) (h : F.d x y ^ 2 ≤ b ^ 2) : F.d x y ≤ b :=
  (pow_le_pow_iff_left₀ (F.zero_le22 x y) hb two_ne_zero).1 h

theorem le_one_sub_mul (F : ImpZeroImp P) {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) : F.d c z ≤ (1 - r) * F.d x z + r * F.d v z := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have h6 := F.fn50 hr h₁ h₂ z
  have t1 := F.le_add4 x v z
  have t2 := F.le_add4 v x z
  rw [F.eq137 v x] at t2
  have hsq : (F.d x z - F.d v z) ^ 2 ≤ F.d x v ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hr.1 h0)
  refine le92 F (add_nonneg (mul_nonneg h0 (F.zero_le22 ..)) (mul_nonneg hr.1 (F.zero_le22 ..))) ?_
  nlinarith

variable (G : ImpZero P)

theorem geodPt_eq_mul (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : G.d p (G.geodPt p q r) = r * G.d p q :=
  (G.memIccZero p q r hr).1

theorem geodPt_eq_one_sub (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : G.d (G.geodPt p q r) q = (1 - r) * G.d p q :=
  (G.memIccZero p q r hr).2

theorem geodPt_zero_eq2 (p q : P) : G.d (G.geodPt p q 0) p = 0 := by
  rw [G.eq137, geodPt_eq_mul G p q ⟨le_rfl, zero_le_one⟩, zero_mul]

theorem geodPt_pow_le_one (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : P) :
    G.d (G.geodPt p q r) z ^ 2 ≤ (1 - r) * G.d p z ^ 2 + r * G.d q z ^ 2 - r * (1 - r) * G.d p q ^ 2 :=
  G.fn50 hr (geodPt_eq_mul G p q hr) (geodPt_eq_one_sub G p q hr) z

theorem geodPt_eq_zero {p q c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : G.d p c ≤ r * G.d p q)
    (h₂ : G.d c q ≤ (1 - r) * G.d p q) : G.d c (G.geodPt p q r) = 0 := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have h6 := geodPt_pow_le_one G p q hr c
  rw [G.eq137 q c] at h6
  have s1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.zero_le22 ..) h₁ 2) h0
  have s2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.zero_le22 ..) h₂ 2) hr.1
  rw [G.eq137]
  exact eq_zero31 _ (by nlinarith)

theorem geodPt_eq_abs_sub_abs_mul (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geodPt p q r) (G.geodPt p q s) = |r - s| * G.d p q := by
  have hD := G.zero_le22 p q
  refine le_antisymm (le92 _ (mul_nonneg (abs_nonneg _) hD) ?_) ?_
  · have h6 := geodPt_pow_le_one G p q hr (G.geodPt p q s)
    rw [geodPt_eq_mul G p q hs, G.eq137 q, geodPt_eq_one_sub G p q hs] at h6
    rw [mul_pow, sq_abs]
    linarith
  · have t1 := G.le_add4 p (G.geodPt p q r) (G.geodPt p q s)
    have t2 := G.le_add4 p (G.geodPt p q s) (G.geodPt p q r)
    rw [geodPt_eq_mul G p q hs, geodPt_eq_mul G p q hr] at t1 t2
    rw [G.eq137 (G.geodPt p q s)] at t2
    rw [← abs_of_nonneg hD, ← abs_mul, abs_le]
    constructor <;> linarith

theorem geodPt_le_mul (p q q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geodPt p q r) (G.geodPt p q' r) ≤ r * G.d q q' := by
  have h1 := geodPt_pow_le_one G p q hr (G.geodPt p q' r)
  have h2 := mul_le_mul_of_nonneg_left (geodPt_pow_le_one G p q' hr q) hr.1
  rw [geodPt_eq_mul G p q' hr, G.eq137 q] at h1
  rw [G.eq137 q' q] at h2
  exact le92 _ (mul_nonneg hr.1 (G.zero_le22 ..)) (by linarith)

theorem geodPt_le_one_sub (p p' q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geodPt p q r) (G.geodPt p' q r) ≤ (1 - r) * G.d p p' := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have h1 := geodPt_pow_le_one G p q hr (G.geodPt p' q r)
  have h2 := mul_le_mul_of_nonneg_left (geodPt_pow_le_one G p' q hr p) h0
  rw [G.eq137 q, geodPt_eq_one_sub G p' q hr, G.eq137 p] at h1
  rw [G.eq137 p' p, G.eq137 q p] at h2
  exact le92 _ (mul_nonneg h0 (G.zero_le22 ..)) (by linarith)

theorem geodPt_le_one_sub_mul_add_mul (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geodPt p q r) (G.geodPt p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' := by
  have t := G.le_add4 (G.geodPt p q r) (G.geodPt p q' r) (G.geodPt p' q' r)
  linarith [geodPt_le_mul G p q q' hr, geodPt_le_one_sub G p p' q' hr]

theorem convexOn_icc_zero_one_eq_gt_geodPt (a b q : P) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.geodPt a b s) := by
  refine ⟨convex_Icc 0 1, fun s hs t ht α β hα hβ hsum => ?_⟩
  have hm : α • s + β • t ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hs ht hα hβ hsum
  obtain rfl : α = 1 - β := by linarith
  simp only [smul_eq_mul] at hm ⊢
  rw [G.eq137 q, G.eq137 q, G.eq137 q]
  refine le_one_sub_mul _ ⟨hβ, by linarith⟩ ?_ ?_ q
  · rw [geodPt_eq_abs_sub_abs_mul G a b hs hm, geodPt_eq_abs_sub_abs_mul G a b hs ht, show s - ((1 - β) * s + β * t) = β * (s - t) by ring,
      abs_mul, abs_of_nonneg hβ, mul_assoc]
  · rw [geodPt_eq_abs_sub_abs_mul G a b hm ht, geodPt_eq_abs_sub_abs_mul G a b hs ht,
      show (1 - β) * s + β * t - t = (1 - β) * (s - t) by ring, abs_mul, abs_of_nonneg hα, mul_assoc]

theorem differentiableAt_eq_gt_geodPt (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁) (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.geodPt a b s)) r := by
  have hsub : Set.Ioo r₀ r₁ ⊆ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨h0.trans hs.1.le, hs.2.le.trans h1⟩
  have hlip : LipschitzOnWith ⟨G.d a b, G.zero_le22 a b⟩ (fun s => G.d q (G.geodPt a b s)) (Set.Ioo r₀ r₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    have t1 := G.le_add4 q (G.geodPt a b s) (G.geodPt a b t)
    have t2 := G.le_add4 q (G.geodPt a b t) (G.geodPt a b s)
    rw [G.eq137 (G.geodPt a b t)] at t2
    rw [geodPt_eq_abs_sub_abs_mul G a b (hsub hs) (hsub ht), mul_comm] at t1 t2
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    exact ⟨(by linarith : -(G.d a b * |s - t|) ≤ _), (by linarith : _ ≤ G.d a b * |s - t|)⟩
  have hpos : MeasureTheory.volume (Set.Ioo r₀ r₁) ≠ 0 := by simpa using h
  obtain ⟨r, hr, hd⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (MeasureTheory.ae_restrict_of_ae hlip.ae_differentiableWithinAt_of_mem_real)
  exact ⟨r, hr, (hd hr).differentiableAt (Ioo_mem_nhds hr.1 hr.2)⟩

end NSEq17

end CoreLib
