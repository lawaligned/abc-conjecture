import Arithmetic.ExplicitBounds.NSAevalEqAeval.AddOneAbbrev
import Arithmetic.CoreLib.JetTheory.IsHomogeneousAndIsHomogeneousAdd

section

noncomputable section

namespace ExplicitBounds2.NSAevalEqAeval

open CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.JetTheory.Jet.NSAevalSubZero (isHomogeneous_and_isHomogeneous_add)

section Shift

variable {K : Type} [Field K]

private def aevalZeroOneSubZero (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 - X 0] h

private lemma aevalZero_ne_zero2 {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) :
    aevalZeroOneSubZero h ≠ 0 := by
  have fn99 : (aeval ![X 0, X 0 + X 1]).comp (aeval ![X 0, X 1 - X 0]) =
      AlgHom.id K (MvPolynomial (Fin 2) K) :=
    algHom_ext fun j => by fin_cases j <;> simp
  intro e
  apply h0
  rw [← AlgHom.id_apply (R := K) h, ← fn99, AlgHom.comp_apply]
  exact (congrArg _ e).trans (map_zero _)

private lemma aevalZero_isHomogeneous2 {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) : (aevalZeroOneSubZero h).IsHomogeneous δ := by
  have hx (j : Fin 2) : (![X 0, X 1 - X 0] j : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    fin_cases j
    · exact isHomogeneous_X K 0
    · exact (isHomogeneous_X K 1).sub (isHomogeneous_X K 0)
  simpa [aevalZeroOneSubZero] using hh.aeval _ hx

end Shift

variable {K : Type} [Field K] {d r : ℕ}

private lemma rename_finPow_aevalZero_eq (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    rename ![((Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r), i), (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i)] (aevalZeroOneSubZero h) =
        aevalSubDef K d r h i := by
  have : (rename ![((Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r), i), (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i)]).comp (aeval
      ![X 0, X 1 - X 0]) =
      aeval (R := K) ![X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a, i), X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i) - X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a,
          i)] :=
    algHom_ext fun j => by fin_cases j <;> simp
  exact DFunLike.congr_fun this h

private def mulAddMulSubLemma (i : Fin d) : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r × Fin d) K :=
  X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.t, i) * X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a, i) + X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.s, i) * (X
      (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i) - X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a, i))

private lemma mulAdd_eq_isHomogeneous (i : Fin d) :
    (mulAddMulSubLemma (K := K) (r := r) i).IsHomogeneous 2 :=
  ((isHomogeneous_X K _).mul (isHomogeneous_X K _)).add
    ((isHomogeneous_X K _).mul ((isHomogeneous_X K _).sub (isHomogeneous_X K _)))

private lemma isHomogeneous_mul_and_isHomogeneous (h : MvPolynomial (Fin 2) K) (δ G : ℕ)
    (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r × Fin d) K, Q₁.IsHomogeneous (2 * G) ∧
      Q₂.IsHomogeneous (G + δ) ∧
      X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i) ^ δ * mulAddMulSubLemma i ^ G =
        aevalSubDef K d r h i * Q₁ + X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i) ^ G * Q₂ := by
  have key (k : Fin (G + 1)) : ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧
      q₂.IsHomogeneous δ ∧
      X 1 ^ δ * (X 0 ^ (k : ℕ) * (X 1 - X 0) ^ (G - k)) = aevalZeroOneSubZero h * q₁ + X 1 ^ G * q₂ := by
    have hF : (X 0 ^ (k : ℕ) * (X 1 - X 0) ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
      convert (isHomogeneous_X_pow (0 : Fin 2) (k : ℕ)).mul
        (((isHomogeneous_X K (1 : Fin 2)).sub (isHomogeneous_X K 0)).pow (G - k)) using 1
      have := k.is_lt
      omega
    simpa using isHomogeneous_and_isHomogeneous_add (aevalZero_ne_zero2 h0) (aevalZero_isHomogeneous2 hh) hF le_rfl
  choose q₁ q₂ h₁ h₂ e using key
  let f := ![((Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r), i), (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i)]
  let w (k : Fin (G + 1)) : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r × Fin d) K :=
    X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.t, i) ^ (k : ℕ) * X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.s, i) ^ (G - k) * C (G.choose k : K)
  have hw (k : Fin (G + 1)) : (w k).IsHomogeneous G := by
    convert ((isHomogeneous_X_pow (R := K) (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.t, i) (k : ℕ)).mul
      (isHomogeneous_X_pow (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.s, i) (G - k))).mul (isHomogeneous_C _ (G.choose k :
          K)) using 1
    have := k.is_lt
    omega
  refine ⟨∑ k, w k * rename f (q₁ k), ∑ k, w k * rename f (q₂ k),
    IsHomogeneous.sum _ _ _ fun k _ => by
      simpa [two_mul] using (hw k).mul ((h₁ k).rename_isHomogeneous),
    IsHomogeneous.sum _ _ _ fun k _ => (hw k).mul ((h₂ k).rename_isHomogeneous), ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mulAddMulSubLemma, add_pow,
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h6 := congrArg (rename f) (e k)
  simp only [map_mul, map_add, map_pow, map_sub, rename_X, rename_finPow_aevalZero_eq, f,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h6
  simp only [w, mul_pow, map_natCast]
  linear_combination
    X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.t, i) ^ (k : ℕ) * X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.s, i) ^ (G - k) * (G.choose k :
        MvPolynomial _ K) * h6

private lemma renameEq_eq_sub_add (i : Fin d) :
    renameEqGtMapCastRingHom K d r 4 i = X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i) - (X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a, i) + X
        (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.b, i)) := by
  simp [renameEqGtMapCastRingHom, Arithmetic2.NSFactPrimeField.rel]

private lemma renameEq_eq_sub_mul (i : Fin d) :
    renameEqGtMapCastRingHom K d r 5 i =
      X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.m, i) - (X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.s, i) * X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.b, i) + X
          (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.t, i) * X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a, i)) := by
  simp [renameEqGtMapCastRingHom, Arithmetic2.NSFactPrimeField.rel]

theorem totalDegree_le_mul_and_totalDegree_le_add (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K)
    (δ G : ℕ) (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧
      Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 3 * G + δ ∧ Q₄.totalDegree ≤ 3 * G + δ ∧
      X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i) ^ δ * X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.m, i) ^ G =
        aevalSubDef K d r h i * Q₁ + X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i) ^ G * Q₂ + renameEqGtMapCastRingHom K d r 4 i * Q₃
            +
          renameEqGtMapCastRingHom K d r 5 i * Q₄ := by
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := isHomogeneous_mul_and_isHomogeneous (r := r) h δ G i h0 hh
  let D : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r × Fin d) K :=
    ∑ j ∈ Finset.range G, X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i) ^ δ * (X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.m, i) ^ j *
        mulAddMulSubLemma i ^ (G - 1 - j))
  have hD (j : ℕ) :
      (X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i) ^ δ * (X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.m, i) ^ j * mulAddMulSubLemma (K := K)
          (r := r) i ^ (G - 1 - j))
        ).IsHomogeneous (δ + (j + 2 * (G - 1 - j))) :=
    (isHomogeneous_X_pow _ _).mul ((isHomogeneous_X_pow _ _).mul
      ((mulAdd_eq_isHomogeneous i).pow _))
  have h6 : D.totalDegree ≤ 2 * G + δ := by
    refine totalDegree_finsetSum_le fun j hj => (hD j).totalDegree_le.trans ?_
    have := Finset.mem_range.mp hj
    omega
  refine ⟨Q₁, Q₂, -(X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.s, i) * D), D, hQ₁.totalDegree_le, hQ₂.totalDegree_le, ?_,
    h6.trans (by omega), ?_⟩
  · rw [totalDegree_neg, Finset.mul_sum]
    refine totalDegree_finsetSum_le fun j hj => ?_
    refine ((isHomogeneous_X K _).mul (hD j)).totalDegree_le.trans ?_
    have := Finset.mem_range.mp hj
    omega
  · have hg := geom_sum₂_mul (X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.m, i) : MvPolynomial (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r × Fin d)
      K) (mulAddMulSubLemma i) G
    rw [renameEq_eq_sub_add, renameEq_eq_sub_mul]
    simp only [D, ← Finset.mul_sum]
    unfold mulAddMulSubLemma at hsum hg ⊢
    linear_combination hsum - X (Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c, i) ^ δ * hg

end ExplicitBounds2.NSAevalEqAeval
