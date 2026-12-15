import Mathlib

noncomputable section

namespace ExplicitBounds2

open Polynomial Module

section
variable {R : Type} [CommRing R]

def sumFinMonomialTheoremFin {n : ℕ} (v : Fin n → R) : R[X] :=
  ∑ j : Fin n, Polynomial.monomial (j : ℕ) (v j)

theorem sumFin_coeff_eq_lt {n : ℕ} (v : Fin n → R) (i : ℕ) :
    (sumFinMonomialTheoremFin v).coeff i = if h : i < n then v ⟨i, h⟩ else 0 := by
  simp only [sumFinMonomialTheoremFin, finsetSum_coeff, coeff_monomial]
  split_ifs with h
  · simpa [Fin.ext_iff, eq_comm] using Finset.sum_ite_eq Finset.univ (⟨i, h⟩ : Fin n) v
  · exact Finset.sum_eq_zero fun j _ ↦ by simp only [ite_eq_right_iff]; omega

theorem sumFin_fin_eq_gt_coeff_eq {n : ℕ} {p : R[X]} (hp : ∀ i, n ≤ i → p.coeff i = 0) :
    sumFinMonomialTheoremFin (fun j : Fin n => p.coeff j) = p := by
  ext i
  rw [sumFin_coeff_eq_lt]
  split_ifs with h
  · rfl
  · exact (hp i (not_lt.1 h)).symm

theorem mul_coeff_eq_zero {p q : R[X]} {a b : ℕ} (hp : ∀ i, a ≤ i → p.coeff i = 0)
    (hq : q.natDegree ≤ b) (i : ℕ) (hi : a + b ≤ i) : (p * q).coeff i = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h : a ≤ x.1
  · rw [hp _ h, zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (p := q) (n := x.2) (by omega), mul_zero]

def addCasesFinEq (e D : ℕ) (δ φ : R[X]) : Fin (e + D) → R[X] :=
  Fin.addCases (fun j : Fin e => X ^ (j : ℕ) * δ) (fun j : Fin D => X ^ (j : ℕ) * φ)

def eqGtAddCases (e D : ℕ) (δ φ : R[X]) : Matrix (Fin (e + D)) (Fin (e + D)) R :=
  Matrix.of fun i j => (addCasesFinEq e D δ φ j).coeff i

theorem eqGt_map_eq_eqGt {S : Type} [CommRing S] (f : R →+* S) (e D : ℕ) (δ φ : R[X]) :
    (eqGtAddCases e D δ φ).map f = eqGtAddCases e D (δ.map f) (φ.map f) := by
  ext i j
  induction j using Fin.addCases <;>
    simp [eqGtAddCases, addCasesFinEq, ← coeff_map, Polynomial.map_mul]

theorem sum_smul_addCases_eq (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) :
    ∑ j, c j • addCasesFinEq e D δ φ j =
      sumFinMonomialTheoremFin (fun j : Fin e => c (Fin.castAdd D j)) * δ +
        sumFinMonomialTheoremFin (fun j : Fin D => c (Fin.natAdd e j)) * φ := by
  simp only [Fin.sum_univ_add, addCasesFinEq, Fin.addCases_left, Fin.addCases_right,
    sumFinMonomialTheoremFin, Finset.sum_mul, ← C_mul_X_pow_eq_monomial, smul_eq_C_mul, mul_assoc]

theorem eqGt_mulVec_eq_sum (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) (i : Fin (e + D)) :
    (eqGtAddCases e D δ φ).mulVec c i = (∑ j, c j • addCasesFinEq e D δ φ j).coeff i := by
  simp [Matrix.mulVec, dotProduct, eqGtAddCases, finsetSum_coeff, mul_comm]

theorem addCases_coeff_eq_zero {e D : ℕ} {δ φ : R[X]} (hδ : δ.natDegree ≤ D)
    (hφ : φ.natDegree ≤ e) (j : Fin (e + D)) {i : ℕ} (hi : e + D ≤ i) :
    (addCasesFinEq e D δ φ j).coeff i = 0 := by
  induction j using Fin.addCases <;>
  · simp only [addCasesFinEq, Fin.addCases_left, Fin.addCases_right, coeff_X_pow_mul']
    split_ifs
    exacts [coeff_eq_zero_of_natDegree_lt (by omega), rfl]

private theorem eqGt_mulVec_eq_zero {e D : ℕ} {δ φ : R[X]}
    (hδ : δ.natDegree ≤ D) (hφ : φ.natDegree ≤ e) (c : Fin (e + D) → R) :
    (eqGtAddCases e D δ φ).mulVec c = 0 ↔
      sumFinMonomialTheoremFin (fun j : Fin e => c (Fin.castAdd D j)) * δ +
        sumFinMonomialTheoremFin (fun j : Fin D => c (Fin.natAdd e j)) * φ = 0 := by
  rw [← sum_smul_addCases_eq]
  refine ⟨fun hc ↦ ?_, fun hc ↦ funext fun i ↦ by simp [eqGt_mulVec_eq_sum, hc]⟩
  ext i
  rw [coeff_zero]
  by_cases hi : i < e + D
  · simpa [eqGt_mulVec_eq_sum] using congrFun hc ⟨i, hi⟩
  · simp [finsetSum_coeff, addCases_coeff_eq_zero hδ hφ _ (not_lt.1 hi)]

private theorem coeff_eq_zero2 {k i : ℕ} {p : R[X]} (hp : p ∈ degreeLT R k)
    (hi : k ≤ i) : p.coeff i = 0 :=
  coeff_eq_zero_of_degree_lt ((mem_degreeLT.1 hp).trans_le (by exact_mod_cast hi))

private def lcoeffSectionVariable (n : ℕ) : R[X] →ₗ[R] Fin n → R :=
  LinearMap.pi fun j ↦ lcoeff R j

end

section
variable {K : Type} [Field K]

theorem natDegree_add_eqGt_rank {e D : ℕ} {δ φ h : K[X]} (hδ : δ.natDegree ≤ D) (h6 : δ ≠ 0)
    (hφ : φ.natDegree ≤ e) (h1 : h ∣ δ) (h2 : h ∣ φ) :
    h.natDegree + (eqGtAddCases e D δ φ).rank ≤ e + D := by
  obtain ⟨δ', rfl⟩ := h1
  obtain ⟨φ', rfl⟩ := h2
  have oneAddListHeight2_2 : h ≠ 0 := left_ne_zero_of_mul h6
  have h8 : δ' ≠ 0 := right_ne_zero_of_mul h6
  set k := h.natDegree
  have h9 : k + δ'.natDegree ≤ D := (natDegree_mul oneAddListHeight2_2 h8).symm.le.trans hδ
  have hu : ∀ w ∈ degreeLT K k, ∀ i, e ≤ i → (w * φ').coeff i = 0 := by
    intro w hw i hi
    rcases eq_or_ne φ' 0 with rfl | x2
    · simp
    · have := (natDegree_mul oneAddListHeight2_2 x2).symm.le.trans hφ
      exact mul_coeff_eq_zero (fun _ ↦ coeff_eq_zero2 hw) le_rfl i (by omega)
  have fn94 : ∀ w ∈ degreeLT K k, ∀ i, D ≤ i → (w * -δ').coeff i = 0 := fun w hw i hi ↦
    mul_coeff_eq_zero (fun _ ↦ coeff_eq_zero2 hw) (natDegree_neg δ').le i
      (by omega)
  let Ψ : degreeLT K k →ₗ[K] Fin (e + D) → K :=
    LinearMap.pi (Fin.addCases
      (fun j : Fin e ↦ lcoeff K j ∘ₗ LinearMap.mulRight K φ' ∘ₗ (degreeLT K k).subtype)
      (fun j : Fin D ↦ lcoeff K j ∘ₗ LinearMap.mulRight K (-δ') ∘ₗ (degreeLT K k).subtype))
  have h10 :
      LinearMap.range Ψ ≤ LinearMap.ker (eqGtAddCases e D (h * δ') (h * φ')).mulVecLin := by
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, eqGt_mulVec_eq_zero hδ hφ]
    simp only [Ψ, LinearMap.pi_apply, Fin.addCases_left, Fin.addCases_right, LinearMap.comp_apply,
      lcoeff_apply, LinearMap.mulRight_apply, Submodule.subtype_apply]
    rw [sumFin_fin_eq_gt_coeff_eq (hu w hw), sumFin_fin_eq_gt_coeff_eq (fn94 w hw)]
    ring
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨w, hw⟩ hw0
    have : w * -δ' = 0 := by
      ext i
      rcases lt_or_ge i D with hi | hi
      · rw [coeff_zero]
        have := congrFun hw0 (Fin.natAdd e ⟨i, hi⟩)
        simpa only [Ψ, LinearMap.pi_apply, Fin.addCases_right, LinearMap.comp_apply, lcoeff_apply,
          LinearMap.mulRight_apply, Submodule.subtype_apply, Pi.zero_apply, mul_neg, coeff_neg,
          neg_eq_zero] using this
      · exact fn94 w hw i hi
    simpa [h8, Subtype.ext_iff] using this
  have hle := (LinearMap.finrank_range_of_inj hinj).symm.trans_le (Submodule.finrank_mono h10)
  have hrn :=
    LinearMap.finrank_range_add_finrank_ker (eqGtAddCases e D (h * δ') (h * φ')).mulVecLin
  rw [(degreeLTEquiv K k).finrank_eq, finrank_fin_fun] at hle
  rw [finrank_fin_fun] at hrn
  rw [Matrix.rank]
  omega

theorem add_le_gcd_natDegree [DecidableEq K] {e D : ℕ} {δ φ : K[X]} (hδ : δ.natDegree = D)
    (h6 : δ ≠ 0) (hφ : φ.natDegree ≤ e) :
    e + D ≤ (gcd φ δ).natDegree + (eqGtAddCases e D δ φ).rank := by
  set g := gcd φ δ
  have hg0 : g ≠ 0 := fun h ↦ h6 ((gcd_eq_zero_iff _ _).1 h).2
  have hcop : IsCoprime (φ / g) (δ / g) := isCoprime_div_gcd_div_gcd h6
  have h9 : g * (δ / g) = δ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right φ δ)
  have hφg : g * (φ / g) = φ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left φ δ)
  have h8 : δ / g ≠ 0 := fun h ↦ h6 (by rw [← h9, h, mul_zero])
  set s := (δ / g).natDegree
  have hgs : g.natDegree + s = D := by rw [← natDegree_mul hg0 h8, h9, hδ]
  let Θ :
      LinearMap.ker (eqGtAddCases e D δ φ).mulVecLin × degreeLT K s →ₗ[K] Fin D → K :=
    (LinearMap.funLeft K K (Fin.natAdd e) ∘ₗ Submodule.subtype _).coprod
      (lcoeffSectionVariable D ∘ₗ (degreeLT K s).subtype)
  have hΘ : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ hx
    have fn94 : sumFinMonomialTheoremFin (fun j : Fin D => c (Fin.natAdd e j)) = -r := by
      rw [← sumFin_fin_eq_gt_coeff_eq (n := D) (p := -r) fun i hi ↦ by
        rw [coeff_neg, coeff_eq_zero2 hr (by omega), neg_zero]]
      refine congrArg sumFinMonomialTheoremFin (funext fun j ↦ ?_)
      simpa [Θ, lcoeffSectionVariable, eq_neg_iff_add_eq_zero] using congrFun hx j
    have hu := (eqGt_mulVec_eq_zero hδ.le hφ c).1 hc
    rw [fn94] at hu
    set u := sumFinMonomialTheoremFin (fun j : Fin e => c (Fin.castAdd D j))
    have hr0 : r = 0 := by
      have hdvd : δ / g ∣ r * (φ / g) := ⟨u, mul_left_cancel₀ hg0 <| by
        linear_combination r * hφg - u * h9 - hu⟩
      by_contra h10
      have := natDegree_le_of_dvd (hcop.symm.dvd_of_dvd_mul_right hdvd) h10
      have := (natDegree_lt_iff_degree_lt h10).2 (mem_degreeLT.1 hr)
      omega
    subst hr0
    have hu0 : u = 0 := by simpa [h6] using hu
    have hc0 : c = 0 := by
      funext j
      induction j using Fin.addCases with
      | left j => simpa [u, sumFin_coeff_eq_lt] using congrArg (coeff · j) hu0
      | right j => simpa [sumFin_coeff_eq_lt] using congrArg (coeff · j) fn94
    subst hc0
    rfl
  have hle := LinearMap.finrank_le_finrank_of_injective hΘ
  have hrn := LinearMap.finrank_range_add_finrank_ker (eqGtAddCases e D δ φ).mulVecLin
  rw [finrank_prod, finrank_fin_fun, (degreeLTEquiv K s).finrank_eq, finrank_fin_fun] at hle
  rw [finrank_fin_fun] at hrn
  rw [Matrix.rank]
  omega

end

end ExplicitBounds2
