module

public import Arithmetic.CoreLib.NSEq.GeodPtEqMul

@[expose] public section

open Finset Filter Topology

namespace CoreLib

namespace NSEq17
variable {P : Type}

theorem dist_pow_eq_zero (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem dist_one_sub_smul_add_smul_pow (p q z : Plane) (r : ℝ) : dist ((1 - r) • p + r • q) z ^ 2 =
    (1 - r) * dist p z ^ 2 + r * dist q z ^ 2 - r * (1 - r) * dist p q ^ 2 := by
  simp only [dist_pow_eq_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem dist_zero_plane_zero_eq_abs_sub (s t : ℝ) : dist (!₂[s, 0] : Plane) !₂[t, 0] = |s - t| := by
  refine (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 ?_
  simp [dist_pow_eq_zero]

theorem dist_one_sub_smul (p q : Plane) {r : ℝ} (hr : 0 ≤ r) : dist p ((1 - r) • p + r • q) = r * dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg hr dist_nonneg) two_ne_zero).1 ?_
  rw [dist_comm, dist_one_sub_smul_add_smul_pow, dist_self, dist_comm q p]
  ring

theorem dist_one_sub_smul_add_smul_eq (p q : Plane) {r : ℝ} (hr : r ≤ 1) : dist ((1 - r) • p + r • q) q = (1 - r) * dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg (sub_nonneg.2 hr) dist_nonneg) two_ne_zero).1 ?_
  rw [dist_one_sub_smul_add_smul_pow, dist_self]
  ring

def Eq18 (F : ImpZeroImp P) (γ : ℝ → P) (x : P) (X : Plane) : Prop := ∀ t, F.d x (γ t) = dist X !₂[t, 0]

theorem aux176 (F : ImpZeroImp P) {γ : ℝ → P} (hγ : ∀ s t, F.d (γ s) (γ t) = |s - t|) {x : P} {X : Plane}
    (hle : ∀ t, F.d x (γ t) ^ 2 ≤ dist X !₂[t, 0] ^ 2) (s : ℝ) (hs : F.d x (γ s) = dist X !₂[s, 0]) :
    Eq18 F γ x X := fun t => by
  refine (pow_left_inj₀ (F.zero_le22 ..) dist_nonneg two_ne_zero).1 (le_antisymm (hle t) ?_)
  have h8 : |t - (2 * s - t)| = 2 * |t - s| := by
    rw [show t - (2 * s - t) = 2 * (t - s) by ring, abs_mul, abs_two]
  have h6 := F.fn50 (x := γ t) (v := γ (2 * s - t)) (c := γ s) (r := 1 / 2) (by norm_num)
    (by rw [hγ, hγ, h8]; ring)
    (by rw [hγ, hγ, h8, show s - (2 * s - t) = t - s by ring]; ring) x
  have h9 := hle (2 * s - t)
  rw [F.eq137 (γ s), F.eq137 (γ t), F.eq137 (γ _) x, hs, hγ, sq_abs] at h6
  simp only [dist_pow_eq_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at h6 h9 ⊢
  linarith

variable (G : ImpZero P) {γ : ℝ → P}

theorem Eq18.geodPt (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : Plane} (hq : Eq18 G.toImpZeroImp γ q Q) (s : ℝ)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    Eq18 G.toImpZeroImp γ (G.geodPt (γ s) q l) ((1 - l) • !₂[s, 0] + l • Q) := by
  refine aux176 _ hγ (fun t => ?_) s ?_
  · have := geodPt_pow_le_one G (γ s) q hl (γ t)
    rwa [hγ, hq, G.eq137 (γ s) q, hq, ← dist_zero_plane_zero_eq_abs_sub, dist_comm Q !₂[s, 0], ← dist_one_sub_smul_add_smul_pow] at this
  · rw [G.eq137, geodPt_eq_mul G _ _ hl, G.eq137, hq, dist_comm _ !₂[s, 0], dist_comm _ !₂[s, 0],
      dist_one_sub_smul _ _ hl.1]

theorem Eq18.eq_dist {F : ImpZeroImp P} {x y : P} {X Y : Plane} (hx : Eq18 F γ x X) (hy : Eq18 F γ y Y) (h0 : X 1 = 0) :
    F.d x y = dist X Y := by
  have hX : X = !₂[X 0, 0] := by ext i; fin_cases i <;> simp [h0]
  have hz : F.d x (γ (X 0)) = 0 := by rw [hx, ← hX, dist_self]
  rw [eq285 F hz, F.eq137, hy, ← hX, dist_comm]

theorem Eq18.dist_le4 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {x y : P} {X Y : Plane} (hx : Eq18 G.toImpZeroImp γ x X)
    (hy : Eq18 G.toImpZeroImp γ y Y) (hX : 0 ≤ X 1) (hY : 0 ≤ Y 1) : dist X Y ≤ G.d x y := by
  rcases hX.eq_or_lt with hX | hX
  · exact (hx.eq_dist hy hX.symm).ge
  rcases hY.eq_or_lt with hY | hY
  · rw [dist_comm, G.eq137]; exact (hy.eq_dist hx hY.symm).ge
  obtain ⟨σ, h0, h1, hσ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ (1 - σ) * X 1 = σ * Y 1 :=
    ⟨X 1 / (X 1 + Y 1), by positivity, by rw [div_lt_one (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, (1 - σ) * X 0 + σ * u = σ * Y 0 :=
    ⟨(σ * Y 0 - (1 - σ) * X 0) / σ, by field_simp; ring⟩
  have h8 : (1 - σ) • X + σ • !₂[u, 0] = (1 - (1 - σ)) • Y + (1 - σ) • (!₂[0, 0] : Plane) := by
    ext i; fin_cases i <;> simp [hσ, hu]
  have hσ1 : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
  have hσ2 : 1 - σ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have c0 := geodPt_pow_le_one G x (γ u) hσ1 (G.geodPt y (γ 0) (1 - σ))
  have c1 := mul_le_mul_of_nonneg_left (geodPt_pow_le_one G y (γ 0) hσ2 x) hσ2.1
  have c2 := mul_le_mul_of_nonneg_left (geodPt_pow_le_one G y (γ 0) hσ2 (γ u)) h0.le
  rw [G.eq137 x (G.geodPt ..), G.eq137 (γ u), hx] at c0
  rw [G.eq137 (γ 0), hx, hy, G.eq137 y x] at c1
  rw [hy, hy, hγ, ← dist_zero_plane_zero_eq_abs_sub] at c2
  have e0 := dist_one_sub_smul_add_smul_pow X !₂[u, 0] ((1 - (1 - σ)) • Y + (1 - σ) • (!₂[0, 0] : Plane)) σ
  rw [h8, dist_self, dist_comm X, dist_comm !₂[u, 0], dist_one_sub_smul_add_smul_pow, dist_one_sub_smul_add_smul_pow, dist_comm Y X, dist_comm _ X] at e0
  have h9 : 0 ≤ (1 - σ) * σ * (G.d x y ^ 2 - dist X Y ^ 2) := by
    have := sq_nonneg (G.d (G.geodPt x (γ u) σ) (G.geodPt y (γ 0) (1 - σ)))
    linarith
  have hsq := sub_nonneg.1 (nonneg_of_mul_nonneg_right h9 (mul_pos (sub_pos.2 h1) h0))
  exact (pow_le_pow_iff_left₀ dist_nonneg (G.zero_le22 ..) two_ne_zero).1 hsq

theorem geodPt_eq_dist_one (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : Plane} (hQ : 0 ≤ Q 1)
    (hq : Eq18 G.toImpZeroImp γ q Q) (s t : ℝ) {l m : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geodPt (γ s) q l) (G.geodPt (γ t) q m) =
      dist ((1 - l) • !₂[s, 0] + l • Q : Plane) ((1 - m) • !₂[t, 0] + m • Q) := by
  have h1 := hq.geodPt G hγ s hl
  have h2 := hq.geodPt G hγ t hm
  refine le_antisymm (le92 _ dist_nonneg ?_)
    (h1.dist_le4 G hγ h2 (by simpa using mul_nonneg hl.1 hQ) (by simpa using mul_nonneg hm.1 hQ))
  have h6 := geodPt_pow_le_one G (γ s) q hl (G.geodPt (γ t) q m)
  rw [G.eq137 (γ s), h2, G.eq137 q, geodPt_eq_one_sub G _ _ hm, G.eq137 (γ t), G.eq137 (γ s), hq, hq] at h6
  rw [dist_one_sub_smul_add_smul_pow, dist_comm Q, dist_one_sub_smul_add_smul_eq _ _ hm.2, dist_comm !₂[t, 0], dist_comm !₂[s, 0], dist_comm !₂[s, 0]]
  exact h6

theorem one_sub_smul_zero (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : Plane} (hQ : 0 < Q 1)
    (hq : Eq18 G.toImpZeroImp γ q Q) : ∃ f : Plane → P,
      (∀ p ∈ {w : Plane | 0 ≤ w 1 ∧ w 1 < Q 1}, ∀ p' ∈ {w : Plane | 0 ≤ w 1 ∧ w 1 < Q 1}, G.d (f p) (f p') = dist p p') ∧
      ∀ s l, l < 1 → f ((1 - l) • !₂[s, 0] + l • Q) = G.geodPt (γ s) q l := by
  refine ⟨fun w => G.geodPt (γ ((w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1))) q (w 1 / Q 1), ?_, fun s l hl => ?_⟩
  · have key : ∀ w : Plane, 0 ≤ w 1 ∧ w 1 < Q 1 → w 1 / Q 1 ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 - w 1 / Q 1) • !₂[(w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1), 0] + (w 1 / Q 1) • Q = w := fun w hw => by
      have h1 : w 1 / Q 1 < 1 := (div_lt_one hQ).2 hw.2
      refine ⟨⟨div_nonneg hw.1 hQ.le, h1.le⟩, ?_⟩
      ext i
      fin_cases i
      · simp [mul_div_cancel₀ _ (sub_pos.2 h1).ne']
      · simp [hQ.ne']
    intro p hp p' hp'
    rw [geodPt_eq_dist_one G hγ hQ.le hq _ _ (key p hp).1 (key p' hp').1, (key p hp).2, (key p' hp').2]
  · have h1 : ((1 - l) • !₂[s, 0] + l • Q : Plane) 1 / Q 1 = l := by simp [hQ.ne']
    have h2 : ((1 - l) • !₂[s, 0] + l • Q : Plane) 0 - l * Q 0 = (1 - l) * s := by simp
    simp only [h1, h2, mul_div_cancel_left₀ _ (sub_pos.2 hl).ne']

theorem sum_pow_sum_mul_pow {ι : Type} [Fintype ι] (F : ImpZeroImp P) (f : Plane → P) (H : Set Plane) (hH : Convex ℝ H)
    (hf : ∀ p ∈ H, ∀ q ∈ H, F.d (f p) (f q) = dist p q) (A : ι → Plane) (hA : ∀ i, A i ∈ H) (l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (x2 : ∑ i, l i = 1) (p : P) :
    F.d p (f (∑ j, l j • A j)) ^ 2 ≤ ∑ i, l i * (F.d p (f (A i)) ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) := by
  set w := ∑ j, l j • A j with hw
  have hconv : ConvexOn ℝ H fun u => F.d (f u) p ^ 2 - dist u w ^ 2 := by
    refine ⟨hH, fun u hu v fn94 α β hα hβ hsum => ?_⟩
    have hm := hH hu fn94 hα hβ hsum
    obtain rfl : α = 1 - β := by linarith
    have h8 : β ≤ 1 := by linarith
    have h6 := F.fn50 (x := f u) (v := f v) (c := f ((1 - β) • u + β • v)) ⟨hβ, h8⟩
      (by rw [hf _ hu _ hm, hf _ hu _ fn94, dist_one_sub_smul _ _ hβ])
      (by rw [hf _ hm _ fn94, hf _ hu _ fn94, dist_one_sub_smul_add_smul_eq _ _ h8]) p
    rw [hf _ hu _ fn94] at h6
    simp only [smul_eq_mul, dist_one_sub_smul_add_smul_pow]
    linarith
  have hj := hconv.map_sum_le (t := univ) (fun i _ => hl i) x2 fun i _ => hA i
  simp only [← hw, dist_self, smul_eq_mul] at hj
  simpa only [F.eq137 p, dist_comm w, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] using hj

end NSEq17

end CoreLib
