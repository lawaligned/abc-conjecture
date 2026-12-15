import Arithmetic.ExplicitBounds.Curves.FieldIs

noncomputable section
namespace ExplicitBounds2.Curves
open Polynomial Module

section
variable {K : Type} [Field K]

private def modByMonicHomCompLcoeff (G : K[X][X]) (E : K[X]) (i : ℕ) : K[X][X] →ₗ[K] K[X] :=
  (modByMonicHom E).comp (((lcoeff K[X] i).comp (modByMonicHom G)).restrictScalars K)

private theorem modBy_eq_mod_coeff (G : K[X][X]) (E : K[X]) (i : ℕ) (x : K[X][X]) :
    modByMonicHomCompLcoeff G E i x = (x %ₘ G).coeff i %ₘ E := by
  simp [modByMonicHomCompLcoeff]

private def sumMemRangeMonomialModBy (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i (modByMonicHomCompLcoeff G E i x)

private def sumMemRangeMonomialMod (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i ((x %ₘ G).coeff i /ₘ E)

private theorem eq_mul_div_add {G : K[X][X]} (hG : G.Monic) {N : ℕ}
    (hN : G.natDegree = N) (h6 : N ≠ 0) (E : K[X]) (x : K[X][X]) :
    x = G * (x /ₘ G) + C E * sumMemRangeMonomialMod G E N x + sumMemRangeMonomialModBy G E N x := by
  have h8 : G ≠ 1 := by
    rintro rfl
    exact h6 (by simpa using hN.symm)
  have h : x %ₘ G = C E * sumMemRangeMonomialMod G E N x + sumMemRangeMonomialModBy G E N x := by
    rw [as_sum_range' (x %ₘ G) N (hN ▸ natDegree_modByMonic_lt x hG h8), sumMemRangeMonomialMod, sumMemRangeMonomialModBy,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [modBy_eq_mod_coeff, C_mul_monomial, ← map_add, add_comm, modByMonic_add_div]
  linear_combination -(modByMonic_add_div x G) + h

private theorem sumMem_coeff_eq_lt (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) (i : ℕ) :
    (sumMemRangeMonomialModBy G E N x).coeff i = if i < N then modByMonicHomCompLcoeff G E i x else 0 := by
  simp [sumMemRangeMonomialModBy, coeff_monomial]

private def sumFinMonomial (N M : ℕ) : (Fin N → degreeLT K M) →ₗ[K] K[X][X] :=
  ∑ i : Fin N,
    ((monomial (i : ℕ)).restrictScalars K).comp ((degreeLT K M).subtype.comp (LinearMap.proj i))

private theorem sumFin_eq_sum_fin (N M : ℕ) (v : Fin N → degreeLT K M) :
    sumFinMonomial N M v = ∑ i : Fin N, monomial (i : ℕ) (v i : K[X]) := by
  simp [sumFinMonomial, LinearMap.sum_apply]

private def eqMap_add'Eq (G : K[X][X]) (I : Ideal (AdjoinRoot G)) : K[X][X] →ₗ[K] AdjoinRoot G ⧸ I where
  toFun x := Ideal.Quotient.mk I (AdjoinRoot.mk G x)
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    have h : AdjoinRoot.mk G (algebraMap K K[X][X] r) = algebraMap K (AdjoinRoot G) r := by
      rw [Polynomial.algebraMap_apply, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq',
        RingHom.comp_apply]
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, h,
      Ideal.Quotient.mk_algebraMap]

private theorem eqMap_eq (G : K[X][X]) (I : Ideal (AdjoinRoot G)) (x : K[X][X]) :
    eqMap_add'Eq G I x = Ideal.Quotient.mk I (AdjoinRoot.mk G x) := rfl

private theorem eq_zero_and_ne {ι D Q : Type} [Fintype ι] [AddCommGroup D]
    [Module K D] [FiniteDimensional K D] [AddCommGroup Q] [Module K Q] (ℓ : ι → D →ₗ[K] K)
    (φ : D →ₗ[K] Q) (h : Fintype.card ι < finrank K (LinearMap.range φ)) :
    ∃ v, (∀ j, ℓ j v = 0) ∧ φ v ≠ 0 := by
  by_contra hcon
  have hle : LinearMap.ker (LinearMap.pi ℓ) ≤ LinearMap.ker φ := fun v fn94 => by
    rw [LinearMap.mem_ker] at fn94 ⊢
    by_contra h8
    exact hcon ⟨v, fun j => by simpa using congrFun fn94 j, h8⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi ℓ)
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 := Submodule.finrank_mono hle
  have h4 : finrank K (LinearMap.range (LinearMap.pi ℓ)) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card K).le
  omega

private theorem natDegree_add_le2 {r : K[X]} {M T : ℕ} (hr : r.natDegree < M)
    (h : ∀ m < T, r.coeff (M - 1 - m) = 0) (hr0 : r ≠ 0) : r.natDegree + T ≤ M := by
  by_contra hlt
  have h' := h (M - 1 - r.natDegree) (by omega)
  rw [show M - 1 - (M - 1 - r.natDegree) = r.natDegree by omega, coeff_natDegree] at h'
  exact hr0 (leadingCoeff_eq_zero.1 h')

private theorem card_fin_add_mul (N k a q : ℕ) :
    Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕ (Σ i : Fin N, Fin (k + q + a * i))) =
      2 * (N * k) + N * q + a * (N * (N - 1)) := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => k + a * i) N,
    Fin.sum_univ_eq_sum_range (fun i => k + q + a * i) N, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← Finset.sum_range_id_mul_two N, ← Finset.mul_sum]
  ring

private theorem mul_addMul_add_mul {p a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N)
    (hp : 12 * a * N ^ 2 < p) :
    2 * (N * (addMulSub p N + 2 * a * N)) + N * (2 * p) + a * (N * (N - 1)) <
      p * (2 * N + 1) := by
  have hk : addMulSub p N * (4 * N) + 1 ≤ p + 4 * N := by
    have h := Nat.div_mul_le_self (p + 4 * N - 1) (4 * N)
    unfold addMulSub
    omega
  have hT : a * (N * (N - 1)) ≤ a * (N * N) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h8 : 4 * N ≤ 2 * (a * (N * N)) := by nlinarith
  have hp' : 12 * (a * (N * N)) < p := by nlinarith
  nlinarith

end

theorem pred_and_coeffNe_addMul {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ}
    {G b c : K[X][X]} {Δ : K[X]} (hA : One_leOneLe p a N G b c Δ) (hp : 12 * a * N ^ 2 < p) :
    ∃ q qs k1 R R' : K[X][X], Pred52 p G b c Δ q qs k1 R R' ∧
      CoeffNeMulSub p a N ((addMulSub p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G
        ∣ R' := by
  have h6 : N ≠ 0 := by have := hA.two_le; omega
  have hδ : 0 < p * (a * N * (N - 1)) := Nat.mul_pos (Fact.out : p.Prime).pos
    (Nat.mul_pos (Nat.mul_pos hA.one_le (by omega)) (by have := hA.two_le; omega))
  have h8 : Δ ≠ 0 := by
    rintro rfl
    have h := hA.natDegreeEqMul
    rw [natDegree_zero] at h
    exact hδ.ne' (by rw [← h, mul_zero])
  set E := Δ ^ p * C (leadingCoeff (Δ ^ p))⁻¹ with hE
  set w := (leadingCoeff (Δ ^ p))⁻¹
  have m2 : E.Monic := monic_mul_leadingCoeff_inv (pow_ne_zero _ h8)
  have hM : E.natDegree = p * (a * N * (N - 1)) := by
    rw [hE, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 (pow_ne_zero _ h8))),
      natDegree_pow, hA.natDegreeEqMul]
  have h9 : E ≠ 1 := by
    rintro h
    rw [h, natDegree_one] at hM
    exact hδ.ne hM
  have : IsDomain (AdjoinRoot G) :=
    AdjoinRoot.isDomain_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp
      hA.irreducible)
  have h10 : AdjoinRoot.mk G (C Δ) = AdjoinRoot.mk G b * AdjoinRoot.mk G (derivative G) := by
    rw [← map_mul]
    exact AdjoinRoot.mk_eq_mk.mpr hA.dvdSubMul
  have h11 : AdjoinRoot.mk G b ≠ 0 := by
    intro h0
    have h1 : G ∣ C Δ := by rw [← AdjoinRoot.mk_eq_zero, h10, h0, zero_mul]
    have h2 := natDegree_le_of_dvd h1 (C_ne_zero.2 h8)
    rw [natDegree_C, hA.natDegree_eq] at h2
    exact h6 (Nat.le_zero.1 h2)
  set I := Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}
  have hCE : ∀ z, AdjoinRoot.mk G (C E * z) ∈ I := fun z => by
    have h : AdjoinRoot.mk G (C E * z) = AdjoinRoot.mk G (derivative G ^ p) *
        (AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (C (C w)) * AdjoinRoot.mk G z) := by
      simp only [hE, map_mul, map_pow, h10]
      ring
    rw [h]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have : Module.Finite K (degreeLT K E.natDegree) :=
    Module.Finite.equiv (degreeLTEquiv K E.natDegree).symm
  have hmem : ∀ i x, modByMonicHomCompLcoeff G E i x ∈ degreeLT K E.natDegree := fun i x => by
    rw [mem_degreeLT, modBy_eq_mod_coeff, ← degree_eq_natDegree m2.ne_zero]
    exact degree_modByMonic_lt _ m2
  have hlt : ∀ i x, (modByMonicHomCompLcoeff G E i x).natDegree < E.natDegree := fun i x => by
    rw [modBy_eq_mod_coeff]
    exact natDegree_modByMonic_lt _ m2 h9
  set S := sumFinMonomial N E.natDegree (K := K)
  have hsurj : LinearMap.range ((eqMap_add'Eq G I).comp S) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨fun i => ⟨modByMonicHomCompLcoeff G E i x, hmem i x⟩, ?_⟩
    have h1 : S (fun i => ⟨modByMonicHomCompLcoeff G E i x, hmem i x⟩) = sumMemRangeMonomialModBy G E N x := by
      rw [sumFin_eq_sum_fin, sumMemRangeMonomialModBy]
      exact Fin.sum_univ_eq_sum_range (fun i => monomial i (modByMonicHomCompLcoeff G E i x)) N
    have hx := eq_mul_div_add hA.monic hA.natDegree_eq h6 E x
    rw [LinearMap.comp_apply, h1, eqMap_eq, Ideal.Quotient.eq, ← map_sub,
      show sumMemRangeMonomialModBy G E N x - x = -(C E * sumMemRangeMonomialMod G E N x) - G * (x /ₘ G) by
        linear_combination -hx,
      map_sub, map_neg, map_mul (AdjoinRoot.mk G) G, AdjoinRoot.mk_self, zero_mul, sub_zero]
    exact neg_mem (hCE _)
  set φ := (LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (sumEqGtMonomialDerivative G ^ p)))).comp
    ((eqMap_add'Eq G I).comp S)
  have hrank : p * (2 * N + 1) ≤ finrank K (LinearMap.range φ) := by
    rw [LinearMap.range_comp_of_range_eq_top _ hsurj]
    exact fieldIs K p a N G b c Δ hA hp
  set k := addMulSub p N + 2 * a * N
  set x2 := fun j : Σ i : Fin N, Fin (k + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
    ((modByMonicHomCompLcoeff G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * c))).comp S))
  set x3 := fun j : Σ i : Fin N, Fin (k + 2 * p + a * i) =>
    (lcoeff K (E.natDegree - 1 - j.2)).comp
      ((modByMonicHomCompLcoeff G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * sumEqGtMonomialDerivative G ^ p))).comp S))
  have hcard : Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕
      (Σ i : Fin N, Fin (k + 2 * p + a * i))) < p * (2 * N + 1) := by
    rw [card_fin_add_mul]
    exact mul_addMul_add_mul hA.one_le hA.two_le hp
  obtain ⟨v, fn94, hφ⟩ :=
    eq_zero_and_ne (Sum.elim x2 x3) φ (hcard.trans_le hrank)
  set qs := S v
  have h14 : ∀ i (hi : i < N), ∀ m < k + a * i,
      (modByMonicHomCompLcoeff G E i (-(b ^ p * c) * qs)).coeff (E.natDegree - 1 - m) = 0 :=
    fun i hi m hm => fn94 (Sum.inl ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
  have h15 : ∀ i (hi : i < N), ∀ m < k + 2 * p + a * i,
      (modByMonicHomCompLcoeff G E i (-(b ^ p * sumEqGtMonomialDerivative G ^ p) * qs)).coeff (E.natDegree - 1 - m) = 0 :=
    fun i hi m hm => fn94 (Sum.inr ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
  have hx1 := eq_mul_div_add hA.monic hA.natDegree_eq h6 E (-(b ^ p * c) * qs)
  have hx2 := eq_mul_div_add hA.monic hA.natDegree_eq h6 E
    (-(b ^ p * sumEqGtMonomialDerivative G ^ p) * qs)
  have h16 : C E = C (Δ ^ p) * C (C w) := by rw [hE, map_mul]
  rw [h16] at hx1 hx2
  set k1 := -(C (C w) * sumMemRangeMonomialMod G E N (-(b ^ p * sumEqGtMonomialDerivative G ^ p) * qs))
  set R' := sumMemRangeMonomialModBy G E N (-(b ^ p * sumEqGtMonomialDerivative G ^ p) * qs)
  have h17 : G ∣ C (Δ ^ p) * k1 - b ^ p * sumEqGtMonomialDerivative G ^ p * qs - R' :=
    ⟨(-(b ^ p * sumEqGtMonomialDerivative G ^ p) * qs) /ₘ G, by linear_combination hx2⟩
  have h18 : ∀ (x : K[X][X]) (j : ℕ),
      (∀ i (hi : i < N), ∀ m < k + j + a * i,
        (modByMonicHomCompLcoeff G E i x).coeff (E.natDegree - 1 - m) = 0) →
      CoeffNeZero a ((p * (a * N * (N - 1)) : ℕ) - (k : ℤ) - j) (sumMemRangeMonomialModBy G E N x) := by
    intro x j hc i hi
    rw [sumMem_coeff_eq_lt] at hi ⊢
    split_ifs at hi ⊢ with upperEndToNNRealDefToNNGe
    · have h := natDegree_add_le2 (hlt _ _) (hc i upperEndToNNRealDefToNNGe) hi
      rw [hM] at h
      have h' : ((modByMonicHomCompLcoeff G E i x).natDegree + (k + j + a * i) : ℤ) ≤
          ((p * (a * N * (N - 1)) : ℕ) : ℤ) := by exact_mod_cast h
      linarith
    · exact absurd rfl hi
  refine ⟨-(C (C w) * sumMemRangeMonomialMod G E N (-(b ^ p * c) * qs)), qs, k1,
    sumMemRangeMonomialModBy G E N (-(b ^ p * c) * qs), R',
    ⟨⟨(-(b ^ p * c) * qs) /ₘ G, by linear_combination hx1⟩, h17⟩,
    ⟨by simpa using h18 _ 0 (by simpa using h14),
      by simpa [R'] using h18 _ (2 * p) h15⟩, ?_⟩
  intro hdvd
  apply hφ
  have h4 := AdjoinRoot.mk_eq_mk.mpr (by simpa using dvd_add h17 hdvd :
    G ∣ C (Δ ^ p) * k1 - b ^ p * sumEqGtMonomialDerivative G ^ p * qs)
  have h5 : AdjoinRoot.mk G (sumEqGtMonomialDerivative G ^ p * qs) =
      AdjoinRoot.mk G (derivative G ^ p) * AdjoinRoot.mk G k1 := by
    apply mul_left_cancel₀ (pow_ne_zero p h11)
    simp only [map_mul, map_pow, h10] at h4 ⊢
    linear_combination -h4
  simp only [φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, eqMap_eq]
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, h5]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end ExplicitBounds2.Curves
