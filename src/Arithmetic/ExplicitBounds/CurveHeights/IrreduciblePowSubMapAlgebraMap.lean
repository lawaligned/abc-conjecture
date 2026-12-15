import Arithmetic.ExplicitBounds.CurveHeights.RenameSwapZero

namespace ExplicitBounds2.CurveHeights2
open Arithmetic2
open Polynomial D

private theorem map_renameSwap_eq_renameSwap {F K : Type} [Field F] [Field K] (φ : F →+* K) (f : F[X]) (n : ℕ) :
    MvPolynomial.map φ (renameSwapZero f n) = renameSwapZero (f.map φ) n := by
  simp [renameSwapZero, MvPolynomial.map_rename, Polynomial.homogenize_map]

private theorem powSub_map_eq_powSub {F K : Type} [Field F] [Field K] (φ : F →+* K) (f : F[X]) (n N : ℕ) :
    (powSubTheorem f n N).map (MvPolynomial.map φ) = powSubTheorem (f.map φ) n N := by
  simp [powSubTheorem, map_renameSwap_eq_renameSwap]

private theorem aeval_one_renameSwap_eq {K : Type} [Field K] {p : K[X]} {m : ℕ} (hm : p.natDegree ≤ m) :
    MvPolynomial.aeval ![(1 : K[X]), X] (renameSwapZero p m) = p := by
  rw [renameSwapZero, MvPolynomial.aeval_rename]
  have hc : (![(1 : K[X]), X] ∘ Equiv.swap (0 : Fin 2) 1) = ![X, 1] := by
    funext i; fin_cases i <;> rfl
  rw [hc, Polynomial.aeval_homogenize_X_one p hm]

private theorem irreducible_pow_sub_mvPolynomial {K : Type} [Field K] {g l : mvPolynomialFinSection K} (hl : Prime l)
    (hg : l ∣ g) (hg2 : ¬ l ^ 2 ∣ g) {N : ℕ} (hN : 1 ≤ N) :
    Irreducible (X ^ N - C g : (mvPolynomialFinSection K)[X]) := by
  have hP : (Ideal.span {l}).IsPrime := (Ideal.span_singleton_prime hl.ne_zero).mpr hl
  have x2 : (X ^ N - C g : (mvPolynomialFinSection K)[X]).Monic := monic_X_pow_sub_C _ (by omega)
  have h6 : (X ^ N - C g : (mvPolynomialFinSection K)[X]).degree = N := degree_X_pow_sub_C (by omega) g
  refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ x2.isPrimitive
  · rw [x2.leadingCoeff]
    exact (Ideal.ne_top_iff_one _).mp hP.ne_top
  · intro k hk
    rw [h6, Nat.cast_lt] at hk
    rw [coeff_sub, coeff_X_pow, coeff_C, ite_eq_right hk.ne]
    split_ifs
    · rw [zero_sub]
      exact neg_mem (Ideal.mem_span_singleton.mpr hg)
    · simp
  · rw [h6]
    exact_mod_cast (show 0 < N by omega)
  · rw [coeff_sub, coeff_X_pow, coeff_C, ite_eq_right (show (0 : ℕ) ≠ N by omega), ite_eq_left rfl,
        zero_sub,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_neg]
    exact hg2

private theorem irreducible_powSub {K : Type} [Field K] {f : K[X]} (hf : Squarefree f)
    {r : K} (hr : f.IsRoot r) {n N : ℕ} (hn : f.natDegree = n) (hN : 1 ≤ N) :
    Irreducible (powSubTheorem f n N) := by
  obtain ⟨q, hfq⟩ : ∃ q, (X - C r) * q = f := ⟨_, mul_divByMonic_eq_iff_isRoot.mpr hr⟩
  have h9 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hfq
    exact hf.ne_zero hfq.symm
  have h10 : q.natDegree + 1 = n := by
    rw [← hn, ← hfq, natDegree_mul (X_sub_C_ne_zero r) h9, natDegree_X_sub_C, add_comm]
  have hl : renameSwapZero (X - C r) 1 = MvPolynomial.X 1 - MvPolynomial.C r * MvPolynomial.X 0 := by
    simp [renameSwapZero, homogenize_sub, homogenize_X, homogenize_C]
  have h8 : renameSwapZero (X - C r) 1 ∣ renameSwapZero f n := by
    rw [← hfq, ← h10, add_comm]
    simp only [renameSwapZero]
    rw [homogenize_mul _ _ (natDegree_X_sub_C r).le le_rfl, map_mul]
    exact dvd_mul_right _ _
  have hnot : ¬ renameSwapZero (X - C r) 1 ^ 2 ∣ renameSwapZero f n := by
    rintro ⟨h, hh⟩
    have hT := congrArg (MvPolynomial.aeval ![(1 : K[X]), X]) hh
    rw [map_mul, map_pow, aeval_one_renameSwap_eq hn.le, aeval_one_renameSwap_eq (natDegree_X_sub_C r).le] at hT
    exact not_isUnit_X_sub_C r (hf _ ⟨MvPolynomial.aeval ![(1 : K[X]), X] h, by rw [hT, sq]⟩)
  have hprime : Prime (renameSwapZero (X - C r) 1) := by
    rw [hl]
    apply Irreducible.prime
    apply MvPolynomial.irreducible_of_totalDegree_eq_one
    · apply le_antisymm
      · refine (MvPolynomial.totalDegree_sub _ _).trans
            (max_le (MvPolynomial.totalDegree_X _).le ?_)
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
      · have hmem : Finsupp.single (1 : Fin 2) 1 ∈
            (MvPolynomial.X 1 - MvPolynomial.C r * MvPolynomial.X 0 : mvPolynomialFinSection K).support := by
          rw [MvPolynomial.mem_support_iff]
          simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, Finsupp.single_eq_single_iff]
        simpa using MvPolynomial.le_totalDegree hmem
    · intro x hx
      have h1 := hx (Finsupp.single 1 1)
      have hc : (MvPolynomial.X 1 - MvPolynomial.C r * MvPolynomial.X 0 : mvPolynomialFinSection K).coeff
          (Finsupp.single 1 1) = 1 := by
        simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, Finsupp.single_eq_single_iff]
      rw [hc] at h1
      exact isUnit_of_dvd_one h1
  exact irreducible_pow_sub_mvPolynomial hprime h8 hnot hN

private theorem irreducible_powSub2 {K : Type} [Field K] {f : K[X]} (hf : f ≠ 0) {n N : ℕ}
    (hn : f.natDegree + 1 = n) (hN : 1 ≤ N) : Irreducible (powSubTheorem f n N) := by
  have h8 : MvPolynomial.X 0 ∣ renameSwapZero f n := by
    have h := homogenize_mul (1 : K[X]) f (m := 1) (n := f.natDegree) (by simp) le_rfl
    rw [one_mul, add_comm, hn, homogenize_one, pow_one] at h
    rw [renameSwapZero, h, map_mul]
    simp only [MvPolynomial.rename_X, Equiv.swap_apply_right]
    exact dvd_mul_right _ _
  have hnot : ¬ MvPolynomial.X 0 ^ 2 ∣ renameSwapZero f n := by
    rintro ⟨h, hh⟩
    have hc := congrArg
      (fun p : mvPolynomialFinSection K => p.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 f.natDegree)) hh
    have hle : ¬ Finsupp.single (0 : Fin 2) 2 ≤
        Finsupp.single 0 1 + Finsupp.single 1 f.natDegree := by
      intro hle
      have h0 := hle 0
      simp at h0
    have hs : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 f.natDegree =
        (Finsupp.single (0 : Fin 2) f.natDegree + Finsupp.single 1 1).mapDomain
          (Equiv.swap (0 : Fin 2) 1) := by
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', ite_eq_right hle, hs,
        renameSwapZero,
      MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective,
      Polynomial.coeff_homogenize] at hc
    simp [hn, hf] at hc
  exact irreducible_pow_sub_mvPolynomial MvPolynomial.X_prime h8 hnot hN

theorem irreducible_powSub_map_algebraMap {F : Type} [Field F] [CharZero F] {f : F[X]} (hf : Squarefree f)
    {n N : ℕ}
    (hN : 1 ≤ N) (hn : f.natDegree = n ∨ f.natDegree + 1 = n) (hn1 : 1 ≤ n) :
    Irreducible ((powSubTheorem f n N).map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) := by
  rw [powSub_map_eq_powSub]
  have hsq : Squarefree (f.map (algebraMap F (AlgebraicClosure F))) :=
    (PerfectField.separable_iff_squarefree.mpr hf).map.squarefree
  have h6 : (f.map (algebraMap F (AlgebraicClosure F))).natDegree = f.natDegree := natDegree_map _
  rcases hn with hn | hn
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (f.map (algebraMap F (AlgebraicClosure F))) (by
      rw [degree_eq_natDegree hsq.ne_zero, h6]
      exact_mod_cast (show f.natDegree ≠ 0 by omega))
    exact irreducible_powSub hsq hr (h6.trans hn) hN
  · exact irreducible_powSub2 hsq.ne_zero (by rw [h6]; exact hn) hN

end ExplicitBounds2.CurveHeights2
