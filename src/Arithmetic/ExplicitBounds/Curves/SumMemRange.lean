import Arithmetic.ExplicitBounds.Curves.AevalOneDefEqMap

noncomputable section
namespace ExplicitBounds2.Curves
open Polynomial

variable {K : Type} [Field K]

def sumMemRange5 (d : ℕ) (c : K[X]) : Arithmetic2.D.mvPolynomialFinSection K :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j)
    + Finsupp.single 1 j) (c.coeff j)

private theorem weight_one_eq_zero2 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

private theorem zero_add_one_eq3 {F : Arithmetic2.D.mvPolynomialFinSection K} {d : ℕ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  rw [← weight_one_eq_zero2]; exact hF (MvPolynomial.mem_support_iff.mp hm)

private theorem aevalOne_monomial_eq_mul (m : Fin 2 →₀ ℕ) (c : K) :
    aevalOneDefEqMap (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [aevalOneDefEqMap, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

private theorem aevalOne_eq_sum_mem_support_coeff_mul (F : Arithmetic2.D.mvPolynomialFinSection K) :
    aevalOneDefEqMap F = ∑ m ∈ F.support, C (F.coeff m) * X ^ m 1 := by
  conv_lhs => rw [F.as_sum]
  rw [aevalOneDefEqMap, map_sum]
  exact Finset.sum_congr rfl fun m _ => aevalOne_monomial_eq_mul m _

private theorem aevalOne_mul_eq_aevalOne (F F' : Arithmetic2.D.mvPolynomialFinSection K) :
    aevalOneDefEqMap (F * F') = aevalOneDefEqMap F * aevalOneDefEqMap F' :=
  map_mul (MvPolynomial.aeval _) F F'

theorem sumMem_isHomogeneous4 (d : ℕ) (c : K[X]) : (sumMemRange5 d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_weight_one]
  exact (weight_one_eq_zero2 _).trans (by simp at hj ⊢; omega)

theorem aevalOne_sumMem_eq2 {d : ℕ} {c : K[X]} (hc : c.natDegree ≤ d) :
    aevalOneDefEqMap (sumMemRange5 d c) = c := by
  rw [sumMemRange5, aevalOneDefEqMap, map_sum]
  conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  refine Finset.sum_congr rfl fun j _ => (aevalOne_monomial_eq_mul _ _).trans ?_
  simp [C_mul_X_pow_eq_monomial]

theorem aevalOne_natDegree_le2 {F : Arithmetic2.D.mvPolynomialFinSection K} {d : ℕ} (hF : F.IsHomogeneous d) :
    (aevalOneDefEqMap F).natDegree ≤ d := by
  rw [aevalOne_eq_sum_mem_support_coeff_mul]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := zero_add_one_eq3 hF hm
  omega

private theorem aevalOne_coeff_eq_eval {F : Arithmetic2.D.mvPolynomialFinSection K} {d : ℕ}
    (hF : F.IsHomogeneous d) : (aevalOneDefEqMap F).coeff d = MvPolynomial.eval ![0, 1] F := by
  rw [aevalOne_eq_sum_mem_support_coeff_mul, finsetSum_coeff, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := zero_add_one_eq3 hF hm
  rw [coeff_C_mul_X_pow, Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi => by
    rw [Finsupp.mem_support_iff, not_not] at hi; rw [hi, pow_zero]), Fin.prod_univ_two]
  by_cases h : d = m 1
  · simp [h, show m 0 = 0 by omega]
  · simp [h, zero_pow (show m 0 ≠ 0 by omega)]

theorem aevalOne_natDegree_eq {F : Arithmetic2.D.mvPolynomialFinSection K} {d : ℕ} (hF : F.IsHomogeneous d)
    (h6 : MvPolynomial.eval ![0, 1] F ≠ 0) :
    (aevalOneDefEqMap F).natDegree = d :=
  (aevalOne_natDegree_le2 hF).antisymm
    (le_natDegree_of_ne_zero (by rwa [aevalOne_coeff_eq_eval hF]))

private def algebraMapFractionRingZero : FractionRing (Arithmetic2.D.mvPolynomialFinSection K) :=
  algebraMap (Arithmetic2.D.mvPolynomialFinSection K) (FractionRing (Arithmetic2.D.mvPolynomialFinSection K)) (MvPolynomial.X 0)

private def eval₂RingHomAlgebraMapFractionRing : K[X] →+* FractionRing (Arithmetic2.D.mvPolynomialFinSection K) :=
  eval₂RingHom ((algebraMap (Arithmetic2.D.mvPolynomialFinSection K) (FractionRing (Arithmetic2.D.mvPolynomialFinSection K))).comp MvPolynomial.C)
    (algebraMap (Arithmetic2.D.mvPolynomialFinSection K) (FractionRing (Arithmetic2.D.mvPolynomialFinSection K)) (MvPolynomial.X 1) / algebraMapFractionRingZero)

private theorem algebraMap_mvPolynomial_fractionRing {F : Arithmetic2.D.mvPolynomialFinSection K} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    algebraMap (Arithmetic2.D.mvPolynomialFinSection K) (FractionRing (Arithmetic2.D.mvPolynomialFinSection K)) F =
      algebraMapFractionRingZero ^ d * eval₂RingHomAlgebraMapFractionRing (aevalOneDefEqMap F) := by
  have hx : (algebraMapFractionRingZero : FractionRing (Arithmetic2.D.mvPolynomialFinSection K)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero 0)
  conv_lhs => rw [F.as_sum]
  rw [aevalOne_eq_sum_mem_support_coeff_mul, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    map_mul, map_pow, map_pow, ← zero_add_one_eq3 hF hm, pow_add]
  simp only [eval₂RingHomAlgebraMapFractionRing, algebraMapFractionRingZero, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow,
    RingHom.comp_apply, div_pow] at hx ⊢
  field_simp

private theorem eq413 {F F' : Arithmetic2.D.mvPolynomialFinSection K} {d : ℕ} (hF : F.IsHomogeneous d)
    (hF' : F'.IsHomogeneous d) (h : aevalOneDefEqMap F = aevalOneDefEqMap F') : F = F' :=
  IsFractionRing.injective (Arithmetic2.D.mvPolynomialFinSection K) (FractionRing (Arithmetic2.D.mvPolynomialFinSection K)) (by
    rw [algebraMap_mvPolynomial_fractionRing hF, algebraMap_mvPolynomial_fractionRing hF', h])

theorem sumMem_natDegree_dvd2 {D : Arithmetic2.D.mvPolynomialFinSection K} {δ : ℕ} (hD : D.IsHomogeneous δ) {h : K[X]}
    (hh : h ∣ aevalOneDefEqMap D) :
    sumMemRange5 h.natDegree h ∣ D := by
  by_cases h0 : aevalOneDefEqMap D = 0
  · rw [eq413 hD (MvPolynomial.isHomogeneous_zero _ _ _)
      (by rw [h0, aevalOneDefEqMap, map_zero])]
    exact dvd_zero _
  obtain ⟨k, hk⟩ := hh
  have h6 : k ≠ 0 := by rintro rfl; exact h0 (by rw [hk, mul_zero])
  have oneAddListHeight2_2 : h ≠ 0 := by rintro rfl; exact h0 (by rw [hk, zero_mul])
  have h8 : h.natDegree + k.natDegree ≤ δ := by
    rw [← natDegree_mul oneAddListHeight2_2 h6, ← hk]; exact aevalOne_natDegree_le2 hD
  refine ⟨sumMemRange5 (δ - h.natDegree) k, eq413 hD ?_ ?_⟩
  · have := (sumMem_isHomogeneous4 h.natDegree h).mul
      (sumMem_isHomogeneous4 (δ - h.natDegree) k)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  · rw [aevalOne_mul_eq_aevalOne, aevalOne_sumMem_eq2 le_rfl,
      aevalOne_sumMem_eq2 (by omega), hk]

theorem sumMem_natDegree_totalDegree_eq {h : K[X]} (h0 : h ≠ 0) :
    (sumMemRange5 h.natDegree h).totalDegree = h.natDegree :=
  (sumMem_isHomogeneous4 _ _).totalDegree fun e => h0 (by
    rw [← aevalOne_sumMem_eq2 (c := h) le_rfl, e, aevalOneDefEqMap, map_zero])

theorem aevalOne_coeff_eq (G : (Arithmetic2.D.mvPolynomialFinSection K)[X]) (i : ℕ) :
    (aevalOne G).coeff i = aevalOneDefEqMap (G.coeff i) := by
  simp [aevalOne, aevalOneDefEqMap]

theorem aevalOne_monic {a N : ℕ} {G : (Arithmetic2.D.mvPolynomialFinSection K)[X]} (hG : Arithmetic2.D.Covec a N G) :
    (aevalOne G).Monic :=
  hG.monic.map _

theorem aevalOne_natDegree_eq2 {a N : ℕ} {G : (Arithmetic2.D.mvPolynomialFinSection K)[X]} (hG : Arithmetic2.D.Covec a N G) :
    (aevalOne G).natDegree = N := by
  rw [aevalOne, hG.monic.natDegree_map, hG.deg]

private theorem aevalOne_map_eval₂RingHomAlgebraMapFractionRing {a N : ℕ} {G : (Arithmetic2.D.mvPolynomialFinSection K)[X]}
    (hG : Arithmetic2.D.Covec a N G) :
    ((aevalOne G).map eval₂RingHomAlgebraMapFractionRing).scaleRoots (algebraMapFractionRingZero ^ a) =
      G.map (algebraMap (Arithmetic2.D.mvPolynomialFinSection K) (FractionRing (Arithmetic2.D.mvPolynomialFinSection K))) := by
  ext i
  rw [coeff_scaleRoots, coeff_map, coeff_map, aevalOne_coeff_eq,
    (aevalOne_monic hG).natDegree_map, aevalOne_natDegree_eq2 hG]
  by_cases hi : i ≤ N
  · rw [algebraMap_mvPolynomial_fractionRing (hG.hom i hi), ← pow_mul, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    simp [aevalOneDefEqMap]

theorem irreducible_aevalOne {a N : ℕ} {G : (Arithmetic2.D.mvPolynomialFinSection K)[X]} (hG : Arithmetic2.D.Covec a N G)
    (hi : Irreducible G) :
    Irreducible (aevalOne G) := by
  have h6 : Irreducible (G.map (algebraMap (Arithmetic2.D.mvPolynomialFinSection K) (FractionRing (Arithmetic2.D.mvPolynomialFinSection K)))) :=
    hG.monic.irreducible_iff_irreducible_map_fraction_map.mp hi
  have hN : N ≠ 0 := by
    rintro rfl
    exact hi.not_isUnit (eq_one_of_monic_natDegree_zero hG.monic hG.deg ▸ isUnit_one)
  refine (aevalOne_monic hG).irreducible_iff_natDegree.mpr
    ⟨fun h1 => hN (by rw [← aevalOne_natDegree_eq2 hG, h1, natDegree_one]), fun f g hf hg hfg => ?_⟩
  have h8 : G.map (algebraMap (Arithmetic2.D.mvPolynomialFinSection K) (FractionRing (Arithmetic2.D.mvPolynomialFinSection K))) =
      (f.map eval₂RingHomAlgebraMapFractionRing).scaleRoots (algebraMapFractionRingZero ^ a) *
        (g.map eval₂RingHomAlgebraMapFractionRing).scaleRoots (algebraMapFractionRingZero ^ a) := by
    rw [← aevalOne_map_eval₂RingHomAlgebraMapFractionRing hG, ← hfg, Polynomial.map_mul, mul_scaleRoots']
    rw [(hf.map _).leadingCoeff, (hg.map _).leadingCoeff, mul_one]
    exact one_ne_zero
  refine (h6.isUnit_or_isUnit h8).imp (fun hu => ?_) (fun hu => ?_)
  · rw [← hf.natDegree_map eval₂RingHomAlgebraMapFractionRing, ← natDegree_scaleRoots _ (algebraMapFractionRingZero ^ a)]
    exact natDegree_eq_zero_of_isUnit hu
  · rw [← hg.natDegree_map eval₂RingHomAlgebraMapFractionRing, ← natDegree_scaleRoots _ (algebraMapFractionRingZero ^ a)]
    exact natDegree_eq_zero_of_isUnit hu

end ExplicitBounds2.Curves
