module

public import Arithmetic.CoreLib.Networks.StructPlaneEq

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NS
open Flat (halfPerimeter)

variable {a b : Network}

theorem prod_eq_prod {𝕜 J : Type} [CommMonoid 𝕜] [Fintype J] (a b : Network) (q : J → Plane)
    (A : J → (∀ v, a.X v) → (∀ v, b.X v) → 𝕜)
    (loc : ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) → (∀ v, b.y v = q j → x₁' v = x₂' v) →
      A j x₁ x₁' = A j x₂ x₂') :
    ∃ S : FintypePlaceImp 𝕜 a.X b.X a.y b.y, ∀ x x', ∏ z, S.A z x x' = ∏ j, A j x x' := by
  classical
  let P : Finset Plane := univ.image a.y ∪ univ.image b.y ∪ univ.image q
  let q' : J → P := fun j => ⟨q j, by simp [P]⟩
  refine ⟨{ Z := P
            place := Subtype.val
            p := fun v => ⟨a.y v, by simp [P]⟩
            p' := fun v => ⟨b.y v, by simp [P]⟩
            hp := fun _ => rfl
            hp' := fun _ => rfl
            A := fun z x x' => ∏ j with q' j = z, A j x x'
            loc := fun z x₁ x₂ x₁' x₂' h h' => prod_congr rfl fun j hj => ?_ }, fun x x' => ?_⟩
  · have hj' : q' j = z := (mem_filter.1 hj).2
    exact loc j _ _ _ _ (fun v fn94 => h v (hj' ▸ Subtype.ext fn94)) fun v fn94 => h' v (hj' ▸ Subtype.ext fn94)
  · exact prod_fiberwise univ q' _

theorem pred12 {J : Type} [Fintype J] (q : J → Plane) (A : J → (∀ v, a.X v) → (∀ v, b.X v) → ℚ)
    (loc : ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) → (∀ v, b.y v = q j → x₁' v = x₂' v) →
      A j x₁ x₁' = A j x₂ x₂')
    (hT : ∀ x, a.T x = ∑ x', (∏ j, A j x x') * b.T x')
    (hw : ∀ x x', b.T x' ≠ 0 → ∏ j, A j x x' ≠ 0 → a.fn149 x ≤ b.fn149 x') : a.Pred28 b := by
  obtain ⟨S, hS⟩ := prod_eq_prod a b q A loc
  refine ⟨S, fun x => by simp only [hS, hT x], fun x x' h h' => hw x x' h ?_⟩
  rw [← hS]
  exact prod_ne_zero_iff.2 fun z _ => h' z

def Loc (a b : Network) (r : (∀ v, a.X v) → ∀ v, b.X v) : Prop :=
  ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → r x₁ v' = r x₂ v'

theorem aux248 (r : (∀ v, a.X v) → ∀ v, b.X v) (hr : Loc a b r) (hT : ∀ x, a.T x = b.T (r x))
    (hw : ∀ x, a.T x ≠ 0 → a.fn149 x ≤ b.fn149 (r x)) : a.Eq16 b := by
  classical
  have key : ∀ x x', (∏ v, if x' v = r x v then (1 : ℚ) else 0) = if x' = r x then 1 else 0 := fun x x' => by
    rw [prod_ite_zero]; simp [funext_iff]
  refine Network.Pred28.aux23 (pred12 b.y (fun v x x' => if x' v = r x v then 1 else 0) ?_ ?_ ?_)
  · intro v x₁ x₂ x₁' x₂' h h'
    rw [hr v x₁ x₂ h, h' v rfl]
  · intro x
    simp [key, hT]
  · intro x x' h h'
    obtain rfl : x' = r x := by simpa [key] using h'
    exact hw x (hT x ▸ h)

theorem aux221 (m : (∀ v, b.X v) → ∀ v, a.X v) (hm : Loc b a m)
    (inj : ∀ x₁ x₂, b.T x₁ ≠ 0 → b.T x₂ ≠ 0 → m x₁ = m x₂ → x₁ = x₂) (hT : ∀ x, b.T x ≠ 0 → a.T (m x) = b.T x)
    (field49 : ∀ x, a.T x ≠ 0 → ∃ x', b.T x' ≠ 0 ∧ m x' = x) (hw : ∀ x, b.T x ≠ 0 → a.fn149 (m x) ≤ b.fn149 x) :
    a.Eq16 b := by
  classical
  have key : ∀ x x', (∏ v, if x v = m x' v then (1 : ℚ) else 0) = if x = m x' then 1 else 0 := fun x x' => by
    rw [prod_ite_zero]; simp [funext_iff]
  refine Network.Pred28.aux23 (pred12 a.y (fun v x x' => if x v = m x' v then 1 else 0) ?_ ?_ ?_)
  · intro v x₁ x₂ x₁' x₂' h h'
    rw [hm v x₁' x₂' h', h v rfl]
  · intro x
    simp only [key]
    by_cases hx : ∃ x', b.T x' ≠ 0 ∧ m x' = x
    · obtain ⟨x', hx', rfl⟩ := hx
      rw [sum_eq_single x', ite_eq_left rfl, one_mul, hT x' hx']
      · intro x'' _ h6
        by_cases h0 : b.T x'' = 0
        · rw [h0, mul_zero]
        · rw [ite_eq_right fun e => h6 (inj _ _ h0 hx' e.symm), zero_mul]
      · simp
    · rw [not_not.1 fun h => hx (field49 x h)]
      refine (sum_eq_zero fun x' _ => ?_).symm
      by_cases h0 : b.T x' = 0
      · rw [h0, mul_zero]
      · rw [ite_eq_right fun e => hx ⟨x', h0, e.symm⟩, zero_mul]
  · intro x x' h h'
    obtain rfl : x = m x' := by simpa [key] using h'
    exact hw x' h

theorem and7 (r : (∀ v, a.X v) → ∀ v, b.X v) (hr : Loc a b r) (inj : Function.Injective r)
    (hT : ∀ x, a.T x = b.T (r x)) (field49 : ∀ x', b.T x' ≠ 0 → ∃ x, r x = x')
    (hw : ∀ x, a.T x ≠ 0 → a.fn149 x = b.fn149 (r x)) : a.Eq16 b ∧ b.Eq16 a := by
  refine ⟨aux248 r hr hT fun x h => (hw x h).le, aux221 r hr (fun _ _ _ _ e => inj e)
    (fun x _ => (hT x).symm) (fun x' h => ?_) fun x h => (hw x h).ge⟩
  obtain ⟨x, rfl⟩ := field49 x' h
  exact ⟨x, hT x ▸ h, rfl⟩

theorem eqDef_eq_gt_sum_eq_zero_sum (a : Network) (g : ∀ v, a.X v → ℕ) (e : ℕ) (h : ∀ x, a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.eqDefEqField fun x => if ∑ v, g v (x v) = e then a.T x else 0).sum3 a := by
  classical
  have key : ∀ x x' : ∀ v, a.X v, (∏ v, if x' v = x v then (Polynomial.X : Polynomial ℚ) ^ g v (x v) else 0) =
      if x' = x then Polynomial.X ^ ∑ v, g v (x v) else 0 := fun x x' => by
    rw [prod_ite_zero, prod_pow_eq_pow_sum]; simp [funext_iff]
  obtain ⟨S, hS⟩ := prod_eq_prod a a a.y
    (fun v x x' => if x' v = x v then (Polynomial.X : Polynomial ℚ) ^ g v (x v) else 0)
    fun v x₁ x₂ x₁' x₂' h h' => by rw [h v rfl, h' v rfl]
  simp only [key] at hS
  refine ⟨S, e, fun (x : ∀ v, a.X v) i hi => ?_, fun (x : ∀ v, a.X v) x' _ h' => ?_⟩
  · change (∑ x', (∏ z, S.A z x x') * Polynomial.C (a.T x')).coeff i =
      if i = e then (if ∑ v, g v (x v) = e then a.T x else 0) else 0
    simp only [hS, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    by_cases h0 : a.T x = 0
    · simp [h0]
    · have := h x h0
      split_ifs <;> first | omega | simp
  · have h1 : ∏ z, S.A z x x' ≠ 0 := prod_ne_zero_iff.2 fun z (_ : z ∈ univ) => h' z
    rw [hS] at h1
    obtain rfl : x' = x := (ite_ne_right_iff.1 h1).1
    exact le_rfl

section impEqNoneSum
variable {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
  [∀ i l, Fintype (X i l)] {i : ι} {T : (∀ l, X i l) → ℚ} {z : ∀ p : Σ i, L i, Option (X p.1 p.2)}

theorem impEq_eq_eq {x : ∀ l, X i l} (h : ∀ j l, j ≠ i → z ⟨j, l⟩ = none) (hx : ∀ l, z ⟨i, l⟩ = some (x l)) :
    Network.impEqNoneSum i T z = T x := by
  classical
  rw [Network.impEqNoneSum, ite_eq_left h, sum_eq_single x, ite_eq_left hx]
  · intro x' _ h6
    exact ite_eq_right fun h' => h6 (funext fun l => Option.some_injective _ ((h' l).symm.trans (hx l)))
  · simp

theorem ne_imp_eq_none (h : Network.impEqNoneSum i T z ≠ 0) :
    (∀ j l, j ≠ i → z ⟨j, l⟩ = none) ∧ ∃ x, (∀ l, z ⟨i, l⟩ = some (x l)) ∧ T x ≠ 0 := by
  classical
  rw [Network.impEqNoneSum] at h
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h2
  exact ⟨h1, x, ite_ne_right_iff.1 hx⟩

end impEqNoneSum

section addMul_mul_add_one
variable {V : Type} [Fintype V]

theorem dist_le_halfPerimeter (y : V → Plane) (u v : V) : dist (y u) (y v) ≤ halfPerimeter y := by
  rw [halfPerimeter_eq_mul_range2]
  exact dist_le_mul3 (Set.finite_range y).isBounded ⟨u, rfl⟩ ⟨v, rfl⟩

theorem dist_zero_plane_zero {s t : ℝ} (h : s ≤ t) : dist (!₂[0, s] : Plane) !₂[0, t] = t - s := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.2 h)]

theorem zero_eq13 : (!₂[0, 0] : Plane) = 0 := by
  ext i
  fin_cases i <;> rfl

theorem dist_zero_plane_zero_eq {t : ℝ} (h : 0 ≤ t) : dist (0 : Plane) !₂[0, t] = t := by
  rw [← zero_eq13, dist_zero_plane_zero h, sub_zero]

theorem halfPerimeter_le_add_mul (y : V → Plane) {s R : ℝ} (hs : 0 ≤ s) (hR : 0 ≤ R)
    (h : ∀ v, ‖y v‖ ≤ R ∨ ∃ τ ∈ Set.Icc 0 s, y v = !₂[0, τ]) : halfPerimeter y ≤ s + Real.pi * R := by
  have hb : Bornology.IsBounded (Set.range ![(0 : Plane), !₂[0, s]]) := (Set.finite_range _).isBounded
  have h1 : mul6 (convexHull ℝ (Set.range ![(0 : Plane), !₂[0, s]])) = s := by
    rw [mul_convexHull_eq_mul hb, ← halfPerimeter_eq_mul_range2, halfPerimeter_eq_dist, dist_zero_plane_zero_eq hs]
  have h0 : (0 : Plane) ∈ convexHull ℝ (Set.range ![(0 : Plane), !₂[0, s]]) := subset_convexHull _ _ ⟨0, rfl⟩
  have ht : (!₂[0, s] : Plane) ∈ convexHull ℝ (Set.range ![(0 : Plane), !₂[0, s]]) := subset_convexHull _ _ ⟨1, rfl⟩
  rw [halfPerimeter_eq_mul_range2]
  refine (mul_le_mul_add (isBounded_convexHull.2 hb) hR ?_).trans_eq (by rw [h1])
  rintro _ ⟨v, rfl⟩
  rcases h v with fn94 | ⟨τ, hτ, fn94⟩
  · exact ⟨0, h0, by rwa [dist_zero_right]⟩
  · refine ⟨y v, ?_, by rwa [dist_self]⟩
    rcases hs.eq_or_lt with rfl | hs'
    · rw [fn94, le_antisymm hτ.2 hτ.1]
      exact ht
    · have := (convex_convexHull ℝ _).smul_mem_of_zero_mem h0 ht (t := τ / s)
        ⟨div_nonneg hτ.1 hs, div_le_one_of_le₀ hτ.2 hs⟩
      convert this using 1
      rw [fn94]
      ext i
      fin_cases i <;> simp [hs'.ne']

end addMul_mul_add_one
end CoreLib.Networks.NS
