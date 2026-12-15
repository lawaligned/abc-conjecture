import Arithmetic.ExplicitBounds.NSOneAlgebraMap.SumMemLeAddOnePowMulExp
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.LeftMulMatrixPowerBasisBasis
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.LeftMulCoeffNatDegreeLe
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.LogMaxOneLeftMul
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.MapAlgebraMapPowMul
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.MapAlgebraMapDivMap
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.SumMemSupport
import Arithmetic.ExplicitBounds.NSOneAlgebraMap.MulHeightEqGtLeExpPowFinrank

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {K : Type} [Field K] [NumberField K]

private def coeff2 {δ : ℕ} {Λ : ℝ} (M : Struct30 K δ Λ) (A : (𝓞 K)[X][X]) (n j : ℕ) : K[X] :=
  ((leftMulMatrixPowerBasis'Basis M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K) /
    M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j))

private def sumMemRange7 {δ : ℕ} {Λ : ℝ} (M : Struct30 K δ Λ) (A : (𝓞 K)[X][X]) (m n : ℕ) : (mvPolynomialFinSection K)[X] :=
  ∑ j ∈ Finset.range (M.g.natDegree + 1),
    monomial j (sumMemSupport3 (2 * δ * m * (M.g.natDegree - j)) (coeff2 M A n j))

section Sec143
variable {δ m n : ℕ} {Λ L : ℝ} (M : Struct30 K δ Λ) (A : (𝓞 K)[X][X])

private theorem sumMem_coeff_eq_le (i : ℕ) :
    (sumMemRange7 M A m n).coeff i = if i ≤ M.g.natDegree then
      sumMemSupport3 (2 * δ * m * (M.g.natDegree - i)) (coeff2 M A n i) else 0 := by
  simp [sumMemRange7, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']

private theorem coeff_natDegree_eq_one : coeff2 M A n M.g.natDegree = 1 := by
  have h := (leftMul_monic M.g A M.monic).coeff_natDegree
  rw [leftMul_natDegree_eq_natDegree] at h
  simp [coeff2, h]

private theorem coeff_natDegree_le_add (hA : Sized A m L) (j : ℕ) :
    (coeff2 M A n j).natDegree ≤ (m + δ * m) * (M.g.natDegree - j) :=
  (natDegree_le_natDegree (degree_div_le _ _)).trans (natDegree_map_le.trans
    (leftMul_coeff_natDegree_le M.g A M.monic δ m M.weight hA.1 (fun i => (hA.2 i).1) j))

private theorem add_mul_natDegree_sub (j : ℕ) : (m + δ * m) * (M.g.natDegree - j) ≤ m * δ * (δ + 1) := by
  calc (m + δ * m) * (M.g.natDegree - j) ≤ (m + δ * m) * δ := by
        have := M.degree
        exact Nat.mul_le_mul_left _ (by omega)
    _ = m * δ * (δ + 1) := by ring

private theorem covec_mul_natDegree_sumMem (hA : Sized A m L) :
    Covec (2 * δ * m) M.g.natDegree (sumMemRange7 M A m n) := by
  have h8 : (sumMemRange7 M A m n).coeff M.g.natDegree = 1 := by
    have h1 : (1 : K[X]).support = {0} := by simpa using support_C (one_ne_zero : (1 : K) ≠ 0)
    simp [sumMem_coeff_eq_le, coeff_natDegree_eq_one, sumMemSupport3, h1]
  have hle : (sumMemRange7 M A m n).natDegree ≤ M.g.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [sumMem_coeff_eq_le, not_le.mpr hi]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle h8,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [h8]; exact one_ne_zero), fun i hi => ?_⟩
  simp only [sumMem_coeff_eq_le, hi, ↓reduceIte]
  refine sumMem_isHomogeneous2 ((coeff_natDegree_le_add M A hA i).trans ?_)
  rcases Nat.eq_zero_or_pos (M.g.natDegree - i) with h | h
  · simp [h]
  · have h1 : 1 ≤ δ := by have := M.degree; omega
    calc (m + δ * m) * (M.g.natDegree - i) ≤ (δ * m + δ * m) * (M.g.natDegree - i) := by
          gcongr; nlinarith
      _ = 2 * δ * m * (M.g.natDegree - i) := by ring

private theorem sumMem_eval₂_eval₂Hom_one {F : Type} [Field F] (φ : K →+* F) (t y : F)
    (hy : value2 φ t y M.g = 0)
    (hd : value2 φ t y (.C M.Δ) ≠ 0)
    (hdvd : ∀ j, M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j)) ∣
      ((leftMulMatrixPowerBasis'Basis M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K)) :
    (sumMemRange7 M A m n).eval₂ (MvPolynomial.eval₂Hom φ ![1, t])
      (value2 φ t y A / value2 φ t y (.C M.Δ) ^ n) = 0 := by
  have hΔ : M.Δ.map (algebraMap (𝓞 K) K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective (𝓞 K) K)).mpr M.ne_zero
  have h8 : value2 φ t y (.C M.Δ) = (M.Δ.map (algebraMap (𝓞 K) K)).eval₂ φ t := by
    simp [value2, eval₂_map]
  have hc : ∀ j, ((leftMulMatrixPowerBasis'Basis M.g A M.monic).coeff j).eval₂ (φ.comp (algebraMap (𝓞 K) K)) t =
      value2 φ t y (.C M.Δ) ^ (n * (M.g.natDegree - j)) * (coeff2 M A n j).eval₂ φ t := by
    intro j
    rw [← eval₂_map, ← EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hΔ) (hdvd j), eval₂_mul,
        eval₂_pow,
      ← h8]
    rfl
  have hch := leftMul_eval₂_eval₂RingHom_eval₂ M.g A M.monic (φ.comp (algebraMap (𝓞 K) K)) t y hy
  rw [eval₂_eq_sum_range, leftMul_natDegree_eq_natDegree] at hch
  simp only [coe_eval₂RingHom, hc] at hch
  rw [sumMemRange7, eval₂_finsetSum]
  simp only [eval₂_monomial, eval₂Hom_one_sumMem_eq]
  rw [← mul_right_inj' (pow_ne_zero (n * M.g.natDegree) hd), mul_zero, Finset.mul_sum, ← hch]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h9 : j ≤ M.g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsplit : value2 φ t y (.C M.Δ) ^ (n * M.g.natDegree) =
      value2 φ t y (.C M.Δ) ^ (n * (M.g.natDegree - j)) * (value2 φ t y (.C M.Δ) ^ n) ^ j := by
    rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel h9]
  rw [hsplit, div_pow]
  field_simp
  rfl

private theorem add_one_mul_add_one_add_one {m δ S : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ) (hS : 1 ≤ S) :
    (δ + 1) * ((m * δ * (δ + 1) + 1) * ((4 * (m * δ * (δ + 1)) + 4) *
      ((m * δ + 1) * ((m + δ + 2) ^ 5 * S + (2 * δ ^ 3 + 1)) + (m * δ * (δ + 1) + 1) + 1))) ≤
      (m + δ + 2) ^ 14 * S := by
  obtain ⟨X, hX⟩ : ∃ X, X = m + δ + 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = m * δ * (δ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = m * δ + 1 := ⟨_, rfl⟩
  have hX2 : 2 ≤ X := by rw [hX]; linarith
  have hP1 : 1 ≤ P := by
    rw [hP]; have := mul_nonneg (mul_nonneg hm hδ) (by linarith : (0 : ℝ) ≤ δ + 1); linarith
  have h8 : 1 ≤ Q := by rw [hQ]; have := mul_nonneg hm hδ; linarith
  have h1 : 2 * P ≤ X ^ 3 := by
    have e : X ^ 3 - 2 * P = m ^ 3 + 3 * m ^ 2 * δ + m * δ ^ 2 + δ ^ 3 + 6 * m ^ 2 + 10 * m * δ +
        6 * δ ^ 2 +
        12 * m + 12 * δ + 6 := by rw [hX, hP]; ring
    have : 0 ≤ m ^ 3 + 3 * m ^ 2 * δ + m * δ ^ 2 + δ ^ 3 + 6 * m ^ 2 + 10 * m * δ + 6 * δ ^ 2 +
        12 * m + 12 * δ + 6 := by positivity
    linarith
  have h2 : 2 * Q ≤ X ^ 2 := by
    have e : X ^ 2 - 2 * Q = m ^ 2 + δ ^ 2 + 4 * m + 4 * δ + 2 := by rw [hX, hQ]; ring
    have : 0 ≤ m ^ 2 + δ ^ 2 + 4 * m + 4 * δ + 2 := by positivity
    linarith
  have h3 : 2 * δ ^ 3 + 1 ≤ 2 * X ^ 3 := by
    have e : 2 * X ^ 3 - (2 * δ ^ 3 + 1) = 2 * m ^ 3 + 6 * m ^ 2 * δ + 6 * m * δ ^ 2 + 12 * m ^ 2 +
        24 * m * δ + 12 * δ ^ 2 + 24 * m + 24 * δ + 15 := by rw [hX]; ring
    have : 0 ≤ 2 * m ^ 3 + 6 * m ^ 2 * δ + 6 * m * δ ^ 2 + 12 * m ^ 2 + 24 * m * δ + 12 * δ ^ 2 +
        24 * m +
        24 * δ + 15 := by positivity
    linarith
  have h9 : δ + 1 ≤ X := by rw [hX]; linarith
  have h10 : 0 ≤ X ^ 3 := by positivity
  have h11 : 4 ≤ X ^ 2 := by nlinarith
  have h14 : 4 * X ^ 3 ≤ X ^ 5 := by
    calc 4 * X ^ 3 ≤ X ^ 2 * X ^ 3 := by gcongr
      _ = X ^ 5 := by ring
  have h15 : 4 * X ^ 5 ≤ X ^ 7 := by
    calc 4 * X ^ 5 ≤ X ^ 2 * X ^ 5 := by gcongr
      _ = X ^ 7 := by ring
  have hP2 : 4 * P ^ 2 ≤ X ^ 6 := by nlinarith
  have hU : Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1 ≤ X ^ 7 * S := by
    have a : Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) ≤ Q * (X ^ 5 * S + 2 * X ^ 3) := by gcongr
    have b : 2 * (Q * (X ^ 5 * S + 2 * X ^ 3)) ≤ X ^ 2 * (X ^ 5 * S + 2 * X ^ 3) := by
      rw [← mul_assoc]; gcongr
    have c : X ^ 2 * (X ^ 5 * S + 2 * X ^ 3) = X ^ 7 * S + 2 * X ^ 5 := by ring
    have d : X ^ 7 ≤ X ^ 7 * S := le_mul_of_one_le_right (by positivity) hS
    nlinarith
  have h16 : 0 ≤ Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1 := by positivity
  calc (δ + 1) * ((m * δ * (δ + 1) + 1) * ((4 * (m * δ * (δ + 1)) + 4) *
      ((m * δ + 1) * ((m + δ + 2) ^ 5 * S + (2 * δ ^ 3 + 1)) + (m * δ * (δ + 1) + 1) + 1)))
      = (δ + 1) * (4 * P ^ 2) * (Q * (X ^ 5 * S + (2 * δ ^ 3 + 1)) + P + 1) := by
        rw [hX, hP, hQ]; ring
    _ ≤ X * X ^ 6 * (X ^ 7 * S) := by gcongr
    _ = (m + δ + 2) ^ 14 * S := by rw [hX]; ring

private theorem sumMem_le_add_pow (M : Struct30 K δ Λ) (A : (𝓞 K)[X][X]) (hA : Sized A m L) (hnm : n ≤ m)
    (hdvd : ∀ j, M.Δ.map (algebraMap (𝓞 K) K) ^ (n * (M.g.natDegree - j)) ∣
      ((leftMulMatrixPowerBasis'Basis M.g A M.monic).coeff j).map (algebraMap (𝓞 K) K)) :
    sumMemSupport6 (sumMemRange7 M A m n) ≤ (m + δ + 2) ^ 14 * (L + Λ + 1) := by
  have h8 : M.g.natDegree ≤ δ := M.degree
  have hL : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans ((hA.2 0).2 0)
  have h6 := M.sized.2.2.1.2 0
  simp only [coeff_C_zero] at h6
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans (h6.2 0)
  have hℓ : Λ ≤ ((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) := by
    have : (1 : ℝ) ≤ ((m : ℝ) + δ + 2) ^ 5 :=
        one_le_pow₀ (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
    nlinarith
  have h9 : 0 ≤ ((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) := by positivity
  have arg18 : ∀ j k, AbcStatement2.ht ((coeff2 M A n j).coeff k) ≤
      (4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
          1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
        (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1) := by
    intro j k
    refine (map_algebraMap_div_map (n * (M.g.natDegree - j)) M.ne_zero (hdvd j)
      (fun k => log_max_one_leftMul M A hA j k) (fun k => (h6.2 k).trans hℓ) k).trans ?_
    have hp : (((leftMulMatrixPowerBasis'Basis M.g A M.monic).coeff j).natDegree : ℝ) ≤ (m : ℝ) * δ * (δ + 1) := by
      exact_mod_cast (leftMul_coeff_natDegree_le M.g A M.monic δ m M.weight hA.1
          (fun i => (hA.2 i).1) j).trans
        (add_mul_natDegree_sub M j)
    have hk : ((n * (M.g.natDegree - j) : ℕ) : ℝ) ≤ (m : ℝ) * δ := by
      exact_mod_cast Nat.mul_le_mul hnm (le_trans (Nat.sub_le _ _) h8)
    have hd : Real.log ((M.Δ.natDegree : ℝ) + 2) ≤ 2 * (δ : ℝ) ^ 3 + 1 := by
      have : (M.Δ.natDegree : ℝ) ≤ 2 * (δ : ℝ) ^ 3 := by exact_mod_cast h6.1
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < M.Δ.natDegree + 2)
      linarith
    have h10 : Real.log ((((leftMulMatrixPowerBasis'Basis M.g A M.monic).coeff j).natDegree : ℝ) + 2) ≤
        (m : ℝ) * δ * (δ + 1) + 1 := by
      have := Real.log_le_sub_one_of_pos
        (by positivity : (0 : ℝ) < ((leftMulMatrixPowerBasis'Basis M.g A M.monic).coeff j).natDegree + 2)
      linarith
    have h11 : 0 ≤ Real.log ((M.Δ.natDegree : ℝ) + 2) :=
        Real.log_nonneg (by linarith [(M.Δ.natDegree.cast_nonneg : (0 : ℝ) ≤ _)])
    have h14 : 0 ≤ Real.log ((((leftMulMatrixPowerBasis'Basis M.g A M.monic).coeff j).natDegree : ℝ) + 2) :=
      Real.log_nonneg
          (by linarith [(((leftMulMatrixPowerBasis'Basis M.g A M.monic).coeff j).natDegree.cast_nonneg :
              (0 : ℝ) ≤ _)])
    gcongr
  have hB : 0 ≤ (4 * ((m : ℝ) * δ * (δ + 1)) +
      4) * (((m : ℝ) * δ + 1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
      (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1) := by positivity
  have hF := covec_mul_natDegree_sumMem (n := n) M A hA
  have hsub : (sumMemRange7 M A m n).support ⊆ Finset.range (M.g.natDegree + 1) := by
    rw [← hF.deg]; exact supp_subset_range_natDegree_succ
  have hsum : sumMemSupport6 (sumMemRange7 M A m n) = ∑ j ∈ Finset.range (M.g.natDegree + 1),
      ∑ k ∈ (coeff2 M A n j).support, AbcStatement2.ht ((coeff2 M A n j).coeff k) := by
    rw [sumMemSupport6, Finset.sum_subset hsub fun j _ hj => by rw [notMem_support_iff.mp hj]; simp [hP3]]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [sumMem_coeff_eq_le, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), ↓reduceIte,
        sumMem_eq_sum_mem_support_coeff]
  rw [hsum]
  calc _ ≤ ∑ j ∈ Finset.range (M.g.natDegree + 1), (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
            1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
          (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        refine Finset.sum_le_sum fun j _ => (Finset.sum_le_card_nsmul _ _ _ fun k _ =>
            arg18 j k).trans ?_
        rw [nsmul_eq_mul]
        have hc : ((coeff2 M A n j).support.card : ℝ) ≤ (m : ℝ) * δ * (δ + 1) + 1 := by
          exact_mod_cast (Finset.card_le_card supp_subset_range_natDegree_succ).trans
            (by simpa using (coeff_natDegree_le_add M A hA j).trans (add_mul_natDegree_sub M j))
        gcongr
    _ = (M.g.natDegree + 1 : ℝ) * (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
            1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
          (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        simp [Finset.sum_const, Finset.card_range]
    _ ≤ (δ + 1 : ℝ) * (((m : ℝ) * δ * (δ + 1) + 1) *
        ((4 * ((m : ℝ) * δ * (δ + 1)) + 4) * (((m : ℝ) * δ +
            1) * (((m : ℝ) + δ + 2) ^ 5 * (L + Λ + 1) +
          (2 * (δ : ℝ) ^ 3 + 1)) + ((m : ℝ) * δ * (δ + 1) + 1) + 1))) := by
        gcongr
    _ ≤ _ := add_one_mul_add_one_add_one (Nat.cast_nonneg m) (Nat.cast_nonneg δ) (by linarith)

end Sec143

theorem fieldNumber29 : FieldNumberFieldStructRingHom := by
  intro K _ _ δ m n Λ L M i Ω _ _ C y A hgen hA hnm ev hint
  have hdvd := fun j => map_algebraMap_pow_mul M i C y A n hgen hint j
  have hd : value2 ((algebraMap AlgebraicNumbers2 Ω).comp i) C.t y (.C M.Δ) ≠ 0 := by
    have h8 : (M.Δ.map (algebraMap (𝓞 K) K)).map i ≠ 0 :=
      (Polynomial.map_ne_zero_iff i.injective).mpr
        ((Polynomial.map_ne_zero_iff (IsFractionRing.injective (𝓞 K) K)).mpr M.ne_zero)
    intro h
    apply C.transcendental
    refine ⟨_, h8, ?_⟩
    rw [aeval_def, eval₂_map, eval₂_map]
    simpa [value2] using h
  refine ⟨sumMemRange7 M A m n, hgen.2.2 ▸ covec_mul_natDegree_sumMem M A hA, sumMem_le_add_pow M A hA hnm hdvd,
    sumMem_eval₂_eval₂Hom_one M A _ C.t y hgen.1 hd hdvd, fun t₀ y₀ h0 => ?_⟩
  by_cases hz : value2 (RingHom.id K) t₀ y₀ (.C M.Δ) = 0
  · left
    have h6 := M.sized.2.2.1.2 0
    simp only [coeff_C_zero] at h6
    refine le_add_one2 M.ne_zero h6.2 ?_
    simpa [value2, eval_map] using hz
  · exact Or.inr ⟨_, sumMem_eval₂_eval₂Hom_one M A (RingHom.id K) t₀ y₀ h0 hz hdvd⟩

end ExplicitBounds2.NSOneAlgebraMap
