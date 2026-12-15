import Arithmetic.D.HP

noncomputable section
namespace ExplicitBounds2.CurveHeights2
open Arithmetic2
open Polynomial D

section Covec
variable {F : Type} [Field F]

def renameSwapZero (f : F[X]) (n : ℕ) : mvPolynomialFinSection F :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (f.homogenize n)

def powSubTheorem (f : F[X]) (n N : ℕ) : (mvPolynomialFinSection F)[X] := X ^ N - C (renameSwapZero f n)

theorem renameSwap_isHomogeneous (f : F[X]) (n : ℕ) : (renameSwapZero f n).IsHomogeneous n :=
  (Polynomial.isHomogeneous_homogenize f).rename_isHomogeneous

theorem eval_one_renameSwap_eq {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) (t : F) :
    MvPolynomial.eval ![1, t] (renameSwapZero f n) = f.eval t := by
  rw [renameSwapZero, MvPolynomial.eval_rename]
  have hc : (![1, t] ∘ Equiv.swap (0 : Fin 2) 1) = ![t, 1] := by
    ext i; fin_cases i <;> rfl
  rw [hc]
  have h := Polynomial.aeval_homogenize_of_eq_one (A := F) hn ![t, 1] rfl
  simpa [MvPolynomial.coe_aeval_eq_eval] using h

theorem renameSwap_ne_zero {f : F[X]} (hf : f ≠ 0) {n : ℕ} (hn : f.natDegree ≤ n) :
    renameSwapZero f n ≠ 0 := by
  intro h
  apply hf
  rw [← Polynomial.homogenize_eq_zero_iff hn]
  apply MvPolynomial.rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective
  simpa [renameSwapZero] using h

theorem powSub_monic (f : F[X]) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) : (powSubTheorem f n N).Monic :=
  monic_X_pow_sub_C _ (by omega)

theorem powSub_natDegree_eq (f : F[X]) (n N : ℕ) : (powSubTheorem f n N).natDegree = N :=
  natDegree_X_pow_sub_C

theorem covec_powSub_mul (f : F[X]) {a N : ℕ} (hN : 1 ≤ N) : Covec a N (powSubTheorem f (a * N) N) where
  monic := powSub_monic f _ hN
  deg := powSub_natDegree_eq f _ N
  hom i hi := by
    rw [powSubTheorem, coeff_sub, coeff_X_pow, coeff_C]
    rcases Nat.eq_zero_or_pos i with rfl | h6
    · have h0 : (0 : ℕ) ≠ N := by omega
      simp only [h0, ite_false, ite_true, zero_sub, Nat.sub_zero]
      exact (renameSwap_isHomogeneous               f _).neg
    · by_cases upperEndToNNRealDefToNNGe : i = N
      · subst upperEndToNNRealDefToNNGe
        simp only [ite_true, h6.ne', ite_false, sub_zero, Nat.sub_self, mul_zero]
        exact MvPolynomial.isHomogeneous_one _ _
      · simp only [upperEndToNNRealDefToNNGe, h6.ne', ite_false, sub_zero]
        exact MvPolynomial.isHomogeneous_zero _ _ _

theorem powSub_eval₂_eval_one {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) (N : ℕ) (s t : F) :
    (powSubTheorem f n N).eval₂ (MvPolynomial.eval ![1, t]) s = s ^ N - f.eval t := by
  simp [powSubTheorem, eval₂_sub, eval_one_renameSwap_eq hn]

end Covec

section NSAbsFinEq
variable {F : Type} [Field F] [NumberField F]

private theorem sub_eq4 (x : F) : AbcStatement2.ht (-x) = AbcStatement2.ht x := by
  unfold AbcStatement2.ht; rw [Height.logHeight₁_neg]

private theorem zero_le37 (x : F) : 0 ≤ AbcStatement2.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem renameSwap_eq {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) : hP3 (renameSwapZero f n) = hU2 f := by
  classical
  have hinj : Function.Injective (Equiv.swap (0 : Fin 2) 1) := (Equiv.swap (0 : Fin 2) 1).injective
  unfold hP3 hU2 renameSwapZero
  rw [MvPolynomial.support_rename_of_injective hinj,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hinj h]
  simp only [MvPolynomial.coeff_rename_mapDomain _ hinj]
  refine Finset.sum_nbij' (fun s => s 0) (fun i => fun₀ | 0 => i | 1 => n - i)
    (fun s hs => ?_) (fun i hi => ?_) (fun s hs => ?_) (fun i _ => by simp) (fun s hs => ?_)
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs'
    split_ifs at hs' with h
    · exact Polynomial.mem_support_iff.mpr hs'
    · exact absurd rfl hs'
  · have hi' := Polynomial.le_natDegree_of_mem_supp i hi
    rw [MvPolynomial.mem_support_iff, Polynomial.coeff_homogenize]
    simp only [Finsupp.update_apply, Finsupp.single_apply]
    simp only [Polynomial.mem_support_iff] at hi
    simp [show i + (n - i) = n by omega, hi]
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs'
    split_ifs at hs' with h
    · ext k; fin_cases k <;> simp; omega
    · exact absurd rfl hs'
  · have hs' := MvPolynomial.mem_support_iff.mp hs
    rw [Polynomial.coeff_homogenize] at hs' ⊢
    split_ifs at hs' ⊢ with h
    · rfl
    · exact absurd rfl hs'

theorem sumMem_powSub_le {f : F[X]} {n N : ℕ} (hn : f.natDegree ≤ n) (hN : 1 ≤ N) :
    sumMemSupport6 (powSubTheorem f n N) ≤ hU2 f := by
  classical
  have hnn : ∀ P : mvPolynomialFinSection F, 0 ≤ hP3 P := fun P => Finset.sum_nonneg fun _ _ => zero_le37 _
  have hsub : (powSubTheorem f n N).support ⊆ {0, N} := by
    intro i hi
    rw [Polynomial.mem_support_iff, powSubTheorem, coeff_sub, coeff_X_pow, coeff_C] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.mp h
    simp [h1, h2] at hi
  unfold sumMemSupport6
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hnn _).trans ?_
  have h6 : (0 : ℕ) ≠ N := by omega
  rw [Finset.sum_pair h6]
  have hc0 : (powSubTheorem f n N).coeff 0 = -renameSwapZero f n := by
    simp [powSubTheorem, coeff_X_pow, h6]
  have h8 : (powSubTheorem f n N).coeff N = 1 := by
    simp [powSubTheorem, coeff_X_pow, coeff_C, (Nat.pos_of_ne_zero h6.symm).ne']
  have hneg : hP3 (-renameSwapZero f n) = hP3 (renameSwapZero f n) := by
    unfold hP3
    rw [MvPolynomial.support_neg]
    simp only [MvPolynomial.coeff_neg, sub_eq4]
  have h9 : hP3 (1 : mvPolynomialFinSection F) = 0 := by
    unfold hP3
    rw [MvPolynomial.support_one]
    simp [AbcStatement2.ht, Height.logHeight₁_one]
  rw [hc0, h8, hneg, h9, renameSwap_eq hn, add_zero]

end NSAbsFinEq

end ExplicitBounds2.CurveHeights2
