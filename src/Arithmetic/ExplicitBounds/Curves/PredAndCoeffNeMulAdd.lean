import Arithmetic.ExplicitBounds.Curves.CoeffNeAddMulPow

noncomputable section
namespace ExplicitBounds2.Curves
open Polynomial

private theorem eq_mul_add_and_coeff_eq_coeff {K : Type} [Field K] (u : K[X][X]) (h : K[X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  refine ⟨∑ i ∈ u.support, monomial i (u.coeff i / h),
    ∑ i ∈ u.support, monomial i (u.coeff i % h), ?_, fun j => ?_⟩
  · ext1 j
    rw [coeff_add, coeff_C_mul, finsetSum_coeff, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · exact (EuclideanDomain.div_add_mod _ _).symm
    · rw [notMem_support_iff.1 hj]; simp
  · rw [finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · rfl
    · rw [notMem_support_iff.1 hj, EuclideanDomain.zero_mod]

private theorem coeffNe_mul_pow {K : Type} [Field K] {a : ℕ} {n : ℤ} {x : K[X][X]}
    (hx : CoeffNeZero a n x) (k : ℕ) : CoeffNeZero a (k * n) (x ^ k) := by
  induction k with
  | zero => simpa using CoeffNeZero.coeffNe_add_mul_pow (K := K) (a := a) 0 0
  | succ k ih => simpa [pow_succ, add_mul] using ih.mul hx

theorem pred_and_coeffNe_mulAdd {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : One_leOneLe p a N G b c Δ)
    (hp : 12 * a * N ^ 2 < p) {q qs k1 R R' : K[X][X]}
    (h : Pred52 p G b c Δ q qs k1 R R') (hR : CoeffNeMulSub p a N 0 R R') :
    ∃ q' k2 k3 : K[X][X], Pred52 p G b c Δ q' k2 k3 R R' ∧
      CoeffNeZero a (mulAddDef p a N : ℕ) q' ∧
      CoeffNeZero a ((mulAddDef p a N : ℤ) - (a + 1) * p) k2 ∧
      CoeffNeZero a ((mulAddDef p a N : ℤ) - 2 * p) k3 := by
  obtain ⟨r1, r2⟩ := h
  obtain ⟨h6, h8⟩ := hR
  have hG := hA.monic
  have hpp : p.Prime := Fact.out
  have h9 := hA.one_le
  have hN2 := hA.two_le
  have h10 : G ≠ 1 := by
    rintro rfl; have := hA.natDegree_eq; rw [natDegree_one] at this; omega
  have h11 : (Δ ^ p).natDegree = p * (a * N * (N - 1)) := by
    rw [natDegree_pow, hA.natDegreeEqMul]
  have h14 : (Δ ^ p).natDegree ≠ 0 := by
    rw [h11]
    exact (Nat.mul_pos hpp.pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))).ne'
  have oneAddListHeight2_2 : Δ ^ p ≠ 0 := fun h => h14 (by rw [h, natDegree_zero])
  rw [← h11] at h6 h8
  have hp' : (12 : ℤ) * a * N ^ 2 < p := by exact_mod_cast hp
  have h15 : (1 : ℤ) ≤ a := by exact_mod_cast h9
  have h16 : (2 : ℤ) ≤ N := by exact_mod_cast hN2
  have haN : (0 : ℤ) ≤ a * N := by positivity
  have key : (a : ℤ) * N < p := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 12 * N by linarith) haN]
  have h17 : (0 : ℤ) ≤ p * a * N := by positivity
  have h18 : (1 : ℤ) ≤ a * (N - 1) := by nlinarith
  have c3 : CoeffNeZero a (a * N - a) (derivative G) := hA.coeffNeMul.coeffNe_sub_derivative
  have c4 : CoeffNeZero a (a * N - 1) (sumEqGtMonomialDerivative G) := hA.coeffNeMul.coeffNe_sub_one_sumEq
  have h19 : ∀ (n : ℤ) (x Y : K[X][X]), C (Δ ^ p) * x = Y → CoeffNeZero a n Y →
      CoeffNeZero a (n - (Δ ^ p).natDegree) x := fun n x Y h20 hY =>
    (CoeffNeZero.coeffNe_add_natDegree_mul oneAddListHeight2_2).1 (by rw [sub_add_cancel, h20]; exact hY)
  have h22 : ∀ {n : ℤ} {u : K[X][X]}, CoeffNeZero a n u → CoeffNeZero a n (u %ₘ G) := fun hu =>
    (CoeffNeZero.coeffNe_mod_and_coeffNe hG hA.natDegree_eq hA.coeffNeMul hu).1
  obtain ⟨m, ρ, hu, hρ⟩ := eq_mul_add_and_coeff_eq_coeff ((b ^ p * qs) %ₘ G) (Δ ^ p)
  have c5 : CoeffNeZero a ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1)) ρ := by
    intro i hi
    have hui : ((b ^ p * qs) %ₘ G).coeff i ≠ 0 := by
      intro h; apply hi; rw [hρ, h, EuclideanDomain.zero_mod]
    have h1 : (ρ.coeff i).natDegree < (Δ ^ p).natDegree := by
      rw [hρ]; exact natDegree_mod_lt _ h14
    have h2 := le_natDegree_of_ne_zero hui
    have h3 := natDegree_modByMonic_lt (b ^ p * qs) hG h10
    rw [hA.natDegree_eq] at h3
    have h4 : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ (Δ ^ p).natDegree := by exact_mod_cast h1
    have h5 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
    nlinarith
  have h24 : ∀ x : K[X][X], AdjoinRoot.mk G (x %ₘ G) = AdjoinRoot.mk G x := fun x =>
    AdjoinRoot.mk_eq_mk.2 ⟨-(x /ₘ G), by linear_combination modByMonic_add_div x G⟩
  have hD : AdjoinRoot.mk G (C Δ) ^ p =
      AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (derivative G) ^ p := by
    rw [AdjoinRoot.mk_eq_mk.2 hA.dvdSubMul, map_mul, mul_pow]
  have e1 := AdjoinRoot.mk_eq_zero.2 r1
  have e2 := AdjoinRoot.mk_eq_zero.2 r2
  have h25 := congrArg (AdjoinRoot.mk G) hu
  simp only [map_sub, map_mul, map_pow, map_add, h24] at e1 e2 h25
  have hlt : ∀ x : K[X][X], (C (Δ ^ p) * (x %ₘ G)).degree < G.degree := fun x => by
    rw [degree_C_mul oneAddListHeight2_2]; exact degree_modByMonic_lt _ hG
  have heq : ∀ x y : K[X][X], AdjoinRoot.mk G (C (Δ ^ p) * x - y) = 0 →
      C (Δ ^ p) * (x %ₘ G) = y %ₘ G := fun x y hxy => by
    refine sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt ?_
      ((degree_sub_le _ _).trans_lt (max_lt (hlt x) (degree_modByMonic_lt _ hG))))
    rw [← AdjoinRoot.mk_eq_zero]; simpa only [map_sub, map_mul, h24] using hxy
  have hq : C (Δ ^ p) * ((q - c * m) %ₘ G) = (R + c * ρ) %ₘ G := heq _ _ (by
    simp only [map_sub, map_mul, map_pow, map_add]
    linear_combination e1 + AdjoinRoot.mk G c * h25)
  have hs : C (Δ ^ p) * ((qs - derivative G ^ p * m) %ₘ G) = (derivative G ^ p * ρ) %ₘ G :=
    heq _ _ (by
      simp only [map_sub, map_mul, map_pow]
      linear_combination AdjoinRoot.mk G qs * hD + AdjoinRoot.mk G (derivative G) ^ p * h25)
  have ht : C (Δ ^ p) * ((k1 - sumEqGtMonomialDerivative G ^ p * m) %ₘ G) = (R' + sumEqGtMonomialDerivative G ^ p * ρ) %ₘ G :=
    heq _ _ (by
      simp only [map_sub, map_mul, map_pow, map_add]
      linear_combination e2 + AdjoinRoot.mk G (sumEqGtMonomialDerivative G) ^ p * h25)
  refine ⟨(q - c * m) %ₘ G, (qs - derivative G ^ p * m) %ₘ G, (k1 - sumEqGtMonomialDerivative G ^ p * m) %ₘ G,
    ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, h24]
    linear_combination e1 - AdjoinRoot.mk G c * AdjoinRoot.mk G m * hD
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, h24]
    linear_combination e2 - AdjoinRoot.mk G (sumEqGtMonomialDerivative G) ^ p * AdjoinRoot.mk G m * hD
  · have c6 : CoeffNeZero a (p * a * N + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R :=
      h6.mono (by linarith)
    refine (h19 _ _ _ hq (h22 (c6.add (hA.coeffNeMul2.mul c5)))).mono ?_
    unfold mulAddDef; push_cast; nlinarith
  · refine (h19 _ _ _ hs (h22 ((coeffNe_mul_pow c3 p).mul c5))).mono ?_
    unfold mulAddDef; push_cast; nlinarith
  · have c6 : CoeffNeZero a (p * (a * N - 1) + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R' :=
      h8.mono (by nlinarith)
    refine (h19 _ _ _ ht (h22 (c6.add ((coeffNe_mul_pow c4 p).mul c5)))).mono ?_
    unfold mulAddDef; push_cast; nlinarith

end ExplicitBounds2.Curves
