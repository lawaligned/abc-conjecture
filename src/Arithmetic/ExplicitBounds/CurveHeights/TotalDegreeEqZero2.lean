import Arithmetic.ExplicitBounds.CurveHeights.RenameSwapZero
import Arithmetic.ExplicitBounds.AevalOneMapEqAevalOneMap

namespace ExplicitBounds2.CurveHeights2
open Arithmetic2
open Polynomial D

section Helpers
variable {F : Type} [Field F]

private theorem varWt_coeff_eq_pderiv_coeff2 (i : Fin 2) (G : (mvPolynomialFinSection F)[X]) (k : ℕ) :
    (varWt i G).coeff k = MvPolynomial.pderiv i (G.coeff k) := by
  classical
  rw [varWt, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with hk
  · rfl
  · rw [not_not.mp hk, map_zero]

private theorem varWt_powSub_eq_sub (f : F[X]) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (i : Fin 2) :
    varWt i (powSubTheorem f n N) = C (-MvPolynomial.pderiv i (renameSwapZero f n)) := by
  ext k : 1
  rw [varWt_coeff_eq_pderiv_coeff2, powSubTheorem, coeff_sub, coeff_X_pow, coeff_C, coeff_C]
  by_cases hk : k = 0
  · subst hk
    simp [show (0 : ℕ) ≠ N by omega]
  · by_cases h8 : k = N <;> simp [hk, h8, show N ≠ 0 by omega]

private theorem aevalOne_pderiv_one_eq (P : mvPolynomialFinSection F) :
    aevalOne (MvPolynomial.pderiv 1 P) = derivative (aevalOne P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aevalOne]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, hp, derivative_mul]
    fin_cases i <;> simp [aevalOne, MvPolynomial.pderiv_X]

private theorem aevalOne_renameSwap_eq {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    aevalOne (renameSwapZero f n) = f := by
  have h := Polynomial.aeval_homogenize_of_eq_one (A := F[X]) hn
      (![Polynomial.X, 1] : Fin 2 → F[X]) rfl
  rw [renameSwapZero, aevalOne, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
  have hc : ((![1, Polynomial.X] : Fin 2 → F[X]) ∘ Equiv.swap (0 : Fin 2) 1) =
      ![Polynomial.X, 1] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [hc]
  simpa [MvPolynomial.aeval_def] using h

private theorem renameSwap_eq_zero_pow {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    renameSwapZero f n = MvPolynomial.X 0 ^ (n - f.natDegree) * renameSwapZero f f.natDegree := by
  refine eq268 (renameSwap_isHomogeneous f n) ?_ ?_
  · have := (MvPolynomial.isHomogeneous_X_pow (R := F) (0 : Fin 2) (n - f.natDegree)).mul
      (renameSwap_isHomogeneous f f.natDegree)
    rwa [Nat.sub_add_cancel hn] at this
  · rw [map_mul, map_pow, aevalOne_renameSwap_eq hn, aevalOne_renameSwap_eq le_rfl]
    simp [aevalOne]

private theorem eval_zero_one_renameSwap {f : F[X]} (hf : f ≠ 0) :
    MvPolynomial.eval ![0, 1] (renameSwapZero f f.natDegree) ≠ 0 := by
  rw [eval_zero_one_eq_aevalOne_coeff (renameSwap_isHomogeneous f _), aevalOne_renameSwap_eq le_rfl]
  exact leadingCoeff_ne_zero.mpr hf

private theorem isUnit2 {p : mvPolynomialFinSection F} (hp : p ≠ 0) (h : p.totalDegree = 0) :
    IsUnit p := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
  rw [h] at hp ⊢
  exact (isUnit_iff_ne_zero.mpr fun e => hp (by rw [e, map_zero])).map MvPolynomial.C

private theorem false11 [CharZero F] {f : F[X]} (hf : Squarefree f) {n : ℕ}
    (hn : f.natDegree = n ∨ f.natDegree + 1 = n) {β : F} (hβ : f.eval β ≠ 0) {π : mvPolynomialFinSection F}
    (hπ : Prime π)
    (hg : π ∣ renameSwapZero f n)
    (hw : π ∣ MvPolynomial.pderiv 0 (renameSwapZero f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (renameSwapZero f n)) : False := by
  have hdn : f.natDegree ≤ n := by omega
  have h6 : f ≠ 0 := hf.ne_zero
  have h8 : aevalOne (renameSwapZero f n) = f := aevalOne_renameSwap_eq hdn
  have h9 := congrArg aevalOne (renameSwap_isHomogeneous f n).sum_X_mul_pderiv
  have h10 : aevalOne (MvPolynomial.X 0 : mvPolynomialFinSection F) = 1 := by simp [aevalOne]
  have hX1 : aevalOne (MvPolynomial.X 1 : mvPolynomialFinSection F) = Polynomial.X := by simp [aevalOne]
  have h11 : aevalOne (MvPolynomial.C β : mvPolynomialFinSection F) = Polynomial.C β := by simp [aevalOne]
  simp only [Fin.sum_univ_two, map_add, map_mul, map_nsmul, aevalOne_pderiv_one_eq, h8, h10, hX1,
    one_mul] at h9
  have h14 : aevalOne (MvPolynomial.pderiv 0 (renameSwapZero f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (renameSwapZero f n)) =
          n • f + (C β - X) * derivative f := by
    rw [map_add, map_mul, aevalOne_pderiv_one_eq, h8, h11, ← h9]
    ring
  have hunit : IsUnit (aevalOne π) := by
    have hsep : IsCoprime f (derivative f) := PerfectField.separable_iff_squarefree.mpr hf
    have h15 : IsCoprime f (C β - X) := by
      have h1 : IsCoprime (X - C β) f := by
        refine (irreducible_X_sub_C β).coprime_iff_not_dvd.mpr ?_
        rw [dvd_iff_isRoot]
        exact hβ
      have h2 : (C β - X : F[X]) = -(X - C β) := by ring
      rw [h2]
      exact h1.symm.neg_right
    have h1 : aevalOne π ∣ f := h8 ▸ map_dvd aevalOne hg
    have h2 : aevalOne π ∣ n • f + (C β - X) * derivative f := h14 ▸ map_dvd aevalOne hw
    have h3 : aevalOne π ∣ (C β - X) * derivative f := by
      refine (dvd_add_right ?_).mp h2
      rw [nsmul_eq_mul]
      exact dvd_mul_of_dvd_right h1 _
    exact (h15.mul_right hsep).isUnit_of_dvd' h1 h3
  have h16 : π ≠ 0 := hπ.ne_zero
  have hg0 : MvPolynomial.eval ![0, 1] (renameSwapZero f f.natDegree) ≠ 0 := eval_zero_one_renameSwap h6
  have hsplit : renameSwapZero f n = MvPolynomial.X 0 ^ (n - f.natDegree) * renameSwapZero f f.natDegree :=
    renameSwap_eq_zero_pow hdn
  have h17 : MvPolynomial.X 0 ∣ π := by
    have hg' := hg
    rw [hsplit] at hg'
    rcases hπ.dvd_or_dvd hg' with h | h
    · obtain ⟨q, hq⟩ := hπ.dvd_of_dvd_pow h
      have h18 : q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hq
        exact MvPolynomial.X_ne_zero _ hq
      have htd := congrArg MvPolynomial.totalDegree hq
      rw [MvPolynomial.totalDegree_mul_of_isDomain h16 h18, MvPolynomial.totalDegree_X] at htd
      have h19 : π.totalDegree ≠ 0 := fun h0 =>
          hπ.not_isUnit (isUnit2 h16 h0)
      have h20 : IsUnit q := isUnit2 h18 (by omega)
      exact h20.dvd_mul_right.mp (dvd_of_eq hq)
    · exfalso
      have := totalDegree_le_aevalOne_natDegree (renameSwap_isHomogeneous f _) hg0 h
      rw [natDegree_eq_zero_of_isUnit hunit] at this
      exact hπ.not_isUnit (isUnit2 h16 (by omega))
  have heval : ∀ P : mvPolynomialFinSection F, MvPolynomial.X 0 ∣ P → MvPolynomial.eval ![0, 1] P = 0 := by
    rintro P ⟨q, rfl⟩
    simp
  rcases hn with hn | hn
  · have h := heval _ (h17.trans hg)
    rw [hsplit, show n - f.natDegree = 0 by omega, pow_zero, one_mul] at h
    exact hg0 h
  · have h := heval _ (h17.trans hw)
    rw [hsplit, show n - f.natDegree = 1 by omega, pow_one] at h
    apply hg0
    simpa [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply] using h

end Helpers

theorem totalDegree_eq_zero2 {F : Type} [Field F] [CharZero F] {f : F[X]}
    (hf : Squarefree f)
    {n N : ℕ} (hN : 1 ≤ N) (hn : f.natDegree = n ∨ f.natDegree + 1 = n) {β : F} (hβ : f.eval β ≠ 0)
    {h : mvPolynomialFinSection F}
    (h1 : h ∣ eq52 (powSubTheorem f n N) (derivative (powSubTheorem f n N)))
    (h2 : h ∣ eq52 (powSubTheorem f n N) (mulVarWtZero (powSubTheorem f n N) 1 β 0)) : h.totalDegree = 0 := by
  have x2 : (powSubTheorem f n N).Monic := powSub_monic f n hN
  have hdim : (AdjoinRoot.powerBasis' x2).dim = N := powSub_natDegree_eq f n N
  have hnorm : ∀ u : mvPolynomialFinSection F, Algebra.norm (mvPolynomialFinSection F) (AdjoinRoot.of (powSubTheorem f n N) u) = u ^ N := by
    intro u
    rw [← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap_of_basis
        (AdjoinRoot.powerBasis' x2).basis,
      Fintype.card_fin, hdim]
  have h8 : AdjoinRoot.root (powSubTheorem f n N) ^ N =
      AdjoinRoot.of (powSubTheorem f n N) (renameSwapZero f n) := by
    have h0 : AdjoinRoot.mk (powSubTheorem f n N) (X ^ N - C (renameSwapZero f n)) = 0 := AdjoinRoot.mk_self
    rwa [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
  have hrN : Algebra.norm (mvPolynomialFinSection F) (AdjoinRoot.root (powSubTheorem f n N)) ^ N = renameSwapZero f n ^ N := by
    rw [← map_pow, h8, hnorm]
  have h9 : derivative (powSubTheorem f n N) = C (N : mvPolynomialFinSection F) * X ^ (N - 1) := by
    simp [powSubTheorem, derivative_X_pow]
  have h10 : eq52 (powSubTheorem f n N) (derivative (powSubTheorem f n N)) =
      (N : mvPolynomialFinSection F) ^ N * Algebra.norm (mvPolynomialFinSection F) (AdjoinRoot.root (powSubTheorem f n N)) ^ (N - 1) := by
    rw [eq52, h9, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X, map_mul, map_pow, hnorm]
  have h11 : mulVarWtZero (powSubTheorem f n N) 1 β 0 = C (-(MvPolynomial.pderiv 0 (renameSwapZero f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (renameSwapZero f n))) := by
    rw [mulVarWtZero, varWt_powSub_eq_sub f n hN, varWt_powSub_eq_sub f n hN]
    simp only [map_one, map_zero, zero_mul, add_zero, one_mul, ← Polynomial.C_mul,
        ← Polynomial.C_add]
    congr 1
    ring
  have h14 : eq52 (powSubTheorem f n N) (mulVarWtZero (powSubTheorem f n N) 1 β 0) =
      (-(MvPolynomial.pderiv 0 (renameSwapZero f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (renameSwapZero f n))) ^ N := by
    rw [eq52, h11, AdjoinRoot.mk_C, hnorm]
  rw [h10] at h1
  rw [h14] at h2
  have h6 : f ≠ 0 := hf.ne_zero
  have hg0 : renameSwapZero f n ≠ 0 := renameSwap_ne_zero h6 (by omega)
  have hr0 : Algebra.norm (mvPolynomialFinSection F) (AdjoinRoot.root (powSubTheorem f n N)) ≠ 0 := by
    intro h0
    apply pow_ne_zero N hg0
    rw [← hrN, h0, zero_pow (by omega)]
  have h15 : IsUnit ((N : mvPolynomialFinSection F) ^ N) := by
    refine IsUnit.pow _ ?_
    rw [← map_natCast (MvPolynomial.C (σ := Fin 2) (R := F)) N]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))).map _
  have oneAddListHeight2_2 : h ≠ 0 := by
    rintro rfl
    exact mul_ne_zero h15.ne_zero (pow_ne_zero _ hr0) (zero_dvd_iff.mp h1)
  suffices hu : IsUnit h by
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have h16 : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hb
      exact zero_ne_one hb
    have := congrArg MvPolynomial.totalDegree hb
    rw [MvPolynomial.totalDegree_mul_of_isDomain oneAddListHeight2_2 h16, MvPolynomial.totalDegree_one] at this
    omega
  by_contra hu
  obtain ⟨π, hπi, h17⟩ := WfDvdMonoid.exists_irreducible_factor hu oneAddListHeight2_2
  have hπ : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπi
  have h18 : π ∣ Algebra.norm (mvPolynomialFinSection F) (AdjoinRoot.root (powSubTheorem f n N)) := by
    rcases hπ.dvd_or_dvd (h17.trans h1) with h | h
    · exact absurd (isUnit_of_dvd_unit h h15) hπ.not_isUnit
    · exact hπ.dvd_of_dvd_pow h
  have h19 : π ∣ renameSwapZero f n := by
    refine hπ.dvd_of_dvd_pow (n := N) ?_
    rw [← hrN]
    exact dvd_pow h18 (by omega)
  have x3 := dvd_neg.mp (hπ.dvd_of_dvd_pow (h17.trans h2))
  exact false11 hf hn hβ hπ h19 x3

end ExplicitBounds2.CurveHeights2
