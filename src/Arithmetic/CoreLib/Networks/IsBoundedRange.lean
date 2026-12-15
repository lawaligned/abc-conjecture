module

public import Arithmetic.CoreLib.Networks.DirProj

@[expose] public section

open Bornology Real
noncomputable section
namespace CoreLib.Networks.NSAbsDirProj

theorem dirProj_add_eq_dirProj (θ : ℝ) (p q : Plane) : dirProj θ (p + q) = dirProj θ p + dirProj θ q := by
  simp only [dirProj, PiLp.add_apply]; ring

theorem dirProj_sub_eq_dirProj (θ : ℝ) (p q : Plane) : dirProj θ (p - q) = dirProj θ p - dirProj θ q := by
  simp only [dirProj, PiLp.sub_apply]; ring

theorem dirProj_smul_eq_mul (θ t : ℝ) (p : Plane) : dirProj θ (t • p) = t * dirProj θ p := by
  simp only [dirProj, PiLp.smul_apply, smul_eq_mul]; ring

theorem dirProj_zero_eq_zero (θ : ℝ) : dirProj θ 0 = 0 := by simp [dirProj]

theorem dirProj_eq_mul_cos (θ a b : ℝ) : dirProj θ !₂[a, b] = a * cos θ + b * sin θ := by simp [dirProj]

theorem dirProj_add_eq_sub (θ : ℝ) (p : Plane) : dirProj (θ + π) p = -dirProj θ p := by
  simp only [dirProj, cos_add_pi, sin_add_pi]; ring

theorem norm_pow_eq_zero (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem norm_eq_sqrt_zero (p : Plane) : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
  rw [← norm_pow_eq_zero, sqrt_sq (norm_nonneg p)]

theorem abs_dirProj_abs_le (θ : ℝ) (p : Plane) : |dirProj θ p| ≤ ‖p‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg p)
  rw [norm_pow_eq_zero, dirProj]
  nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (p 0 * sin θ - p 1 * cos θ)]

theorem dirProj_le_dirProj_add_dist (θ : ℝ) (p q : Plane) : dirProj θ p ≤ dirProj θ q + dist p q := by
  have h := (le_abs_self _).trans (abs_dirProj_abs_le θ (p - q))
  rw [dirProj_sub_eq_dirProj, ← dist_eq_norm] at h
  linarith

theorem continuous_eq_gt_dirProj (p : Plane) : Continuous fun θ => dirProj θ p := by
  unfold dirProj; fun_prop

theorem continuous_dirProj (θ : ℝ) : Continuous (dirProj θ) := by
  unfold dirProj; fun_prop

theorem dirProj_le_dirProj_add (θ θ' : ℝ) (p : Plane) : dirProj θ p ≤ dirProj θ' p + 2 * ‖p‖ * dist θ θ' := by
  have key : ∀ (i : Fin 2) (x : ℝ), |x| ≤ |θ - θ'| → p i * x ≤ ‖p‖ * |θ - θ'| := fun i x hx =>
    (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
      mul_le_mul (PiLp.norm_apply_le p i) hx (abs_nonneg _) (norm_nonneg _)
  have h0 := key 0 _ (abs_cos_sub_cos_le θ θ')
  have h1 := key 1 _ (abs_sin_sub_sin_le θ θ')
  rw [Real.dist_eq, dirProj, dirProj]
  linarith

section sets
variable {K K' : Set Plane} {θ : ℝ}

theorem bddAbove_dirProj (hK : IsBounded K) (θ : ℝ) : BddAbove (dirProj θ '' K) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine ⟨R, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (le_abs_self _).trans ((abs_dirProj_abs_le θ p).trans (hR p hp))

theorem dirProj_le (hK : IsBounded K) {p : Plane} (hp : p ∈ K) (θ : ℝ) : dirProj θ p ≤ fn191 K θ :=
  le_csSup (bddAbove_dirProj hK θ) ⟨p, hp, rfl⟩

theorem le206 (h6 : K.Nonempty) {c : ℝ} (h : ∀ p ∈ K, dirProj θ p ≤ c) : fn191 K θ ≤ c :=
  csSup_le (h6.image _) (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

theorem empty_eq_gt_zero : fn191 ∅ = fun _ => 0 := by
  funext θ; simp [fn191]

theorem le264 (h : K ⊆ K') (h6 : K.Nonempty) (hK' : IsBounded K') (θ : ℝ) : fn191 K θ ≤ fn191 K' θ :=
  le206 h6 fun _ hp => dirProj_le hK' (h hp) θ

theorem eq_dirProj2 (p : Plane) (θ : ℝ) : fn191 {p} θ = dirProj θ p := by simp [fn191]

theorem periodic_mul (K : Set Plane) : Function.Periodic (fn191 K) (2 * π) := fun θ => by
  have : dirProj (θ + 2 * π) = dirProj θ := by
    funext p; simp only [dirProj, cos_add_two_pi, sin_add_two_pi]
  rw [fn191, fn191, this]

theorem continuous7 (hK : IsBounded K) : Continuous (fn191 K) := by
  rcases K.eq_empty_or_nonempty with rfl | h6
  · rw [empty_eq_gt_zero]; exact continuous_const
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine (LipschitzWith.of_le_add_mul' (2 * R) fun θ θ' => le206 h6 fun p hp => ?_).continuous
  have h1 := dirProj_le_dirProj_add θ θ' p
  have h2 := dirProj_le hK hp θ'
  have h3 := mul_le_mul_of_nonneg_right (hR p hp) (dist_nonneg (x := θ) (y := θ'))
  linarith

open Pointwise in
theorem add_eq_add14 (hK : IsBounded K) (hK' : IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty) (θ : ℝ) :
    fn191 (K + K') θ = fn191 K θ + fn191 K' θ := by
  have himage : dirProj θ '' (K + K') = dirProj θ '' K + dirProj θ '' K' :=
    Set.image_image2_distrib (dirProj_add_eq_dirProj θ)
  rw [fn191, himage, csSup_add (h.image _) (bddAbove_dirProj hK θ) (h'.image _) (bddAbove_dirProj hK' θ)]
  rfl

open Pointwise in
theorem smul_eq_mul3 (K : Set Plane) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : fn191 (t • K) θ = t * fn191 K θ := by
  have himage : dirProj θ '' (t • K) = t • dirProj θ '' K := by
    rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
    exact Set.image_congr fun p _ => dirProj_smul_eq_mul θ t p
  rw [fn191, himage, Real.sSup_smul_of_nonneg ht]
  rfl

theorem convexHull_eq (hK : IsBounded K) : fn191 (convexHull ℝ K) = fn191 K := by
  rcases K.eq_empty_or_nonempty with rfl | h6
  · rw [convexHull_empty]
  funext θ
  refine le_antisymm (le206 h6.convexHull fun p hp => ?_)
    (le264 (subset_convexHull ℝ K) h6 (isBounded_convexHull.2 hK) θ)
  have h8 : IsLinearMap ℝ (dirProj θ) := ⟨dirProj_add_eq_dirProj θ, dirProj_smul_eq_mul θ⟩
  exact convexHull_min (fun q hq => dirProj_le hK hq θ) (convex_halfSpace_le h8 (fn191 K θ)) hp

end sets

section families
variable {V : Type} [Fintype V] {θ : ℝ}

theorem isBounded_range2 (y : V → Plane) : IsBounded (Set.range y) := (Set.finite_range y).isBounded

theorem dirProj_le_range (y : V → Plane) (v : V) (θ : ℝ) : dirProj θ (y v) ≤ fn191 (Set.range y) θ :=
  dirProj_le (isBounded_range2 y) ⟨v, rfl⟩ θ

omit [Fintype V] in
theorem range_le2 [Nonempty V] {y : V → Plane} {c : ℝ} (h : ∀ v, dirProj θ (y v) ≤ c) :
    fn191 (Set.range y) θ ≤ c :=
  le206 (Set.range_nonempty y) (by rintro _ ⟨v, rfl⟩; exact h v)

theorem continuous_range (y : V → Plane) : Continuous (fn191 (Set.range y)) :=
  continuous7 (isBounded_range2 y)

omit [Fintype V] in
theorem range_eq_iSup_zero (y : V → Plane) (θ : ℝ) :
    fn191 (Set.range y) θ = ⨆ v, (y v 0 * cos θ + y v 1 * sin θ) := by
  rw [fn191, ← Set.range_comp]
  rfl

theorem range_eq_gt_add [Nonempty V] (y : V → Plane) (c : Plane) (θ : ℝ) :
    fn191 (Set.range fun v => y v + c) θ = fn191 (Set.range y) θ + dirProj θ c := by
  refine le_antisymm (range_le2 fun v => ?_) (le_sub_iff_add_le.1 (range_le2 fun v => ?_))
  · rw [dirProj_add_eq_dirProj]
    exact add_le_add_left (dirProj_le_range y v θ) _
  · rw [le_sub_iff_add_le, ← dirProj_add_eq_dirProj]
    exact dirProj_le_range (fun v => y v + c) v θ

theorem range_option_eq_gt_elim_eq_max [Nonempty V] (y : V → Plane) (b : Plane) (θ : ℝ) :
    fn191 (Set.range fun o : Option V => o.elim b y) θ = max (dirProj θ b) (fn191 (Set.range y) θ) := by
  refine le_antisymm (range_le2 ?_) (max_le ?_ (range_le2 fun v => ?_))
  · rintro (_ | v)
    · exact le_max_left _ _
    · exact (dirProj_le_range y v θ).trans (le_max_right _ _)
  · exact dirProj_le_range (fun o : Option V => o.elim b y) none θ
  · exact dirProj_le_range (fun o : Option V => o.elim b y) (some v) θ

theorem range_eq_max_dirProj2 (p q : Plane) (θ : ℝ) : fn191 (Set.range ![p, q]) θ = max (dirProj θ p) (dirProj θ q) := by
  refine le_antisymm (range_le2 fun i => ?_)
    (max_le (dirProj_le_range ![p, q] 0 θ) (dirProj_le_range ![p, q] 1 θ))
  fin_cases i <;> simp

theorem range_eq_max_dirProj (p q r : Plane) (θ : ℝ) :
    fn191 (Set.range ![p, q, r]) θ = max (dirProj θ p) (max (dirProj θ q) (dirProj θ r)) := by
  refine le_antisymm (range_le2 fun i => ?_) (max_le (dirProj_le_range ![p, q, r] 0 θ)
    (max_le (dirProj_le_range ![p, q, r] 1 θ) (dirProj_le_range ![p, q, r] 2 θ)))
  fin_cases i <;> simp

end families

end CoreLib.Networks.NSAbsDirProj
