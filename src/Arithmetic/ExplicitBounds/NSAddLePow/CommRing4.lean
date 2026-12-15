import Arithmetic.ExplicitBounds.NSAddLePow.AddSubLengthLeMul
import Arithmetic.ExplicitBounds.NSAddLePow.NatDegreeLe
import Arithmetic.ExplicitBounds.NSAddLePow.ExistsMvPolynomialMap
import Arithmetic.ExplicitBounds.NSAlgOfSize.NatDegreeOptionEquivLeft

section

noncomputable section
namespace ExplicitBounds2.NS393.NSAddLePow
open Arithmetic2
namespace CommRingAlgebraCommRing
open Polynomial Arithmetic2.V.EffectiveForm NSExistsMvPolynomial

theorem existsMv_zero_mul_add_powAdd_fin_imp (D d : ℕ) (i : ℕ) :
    ExistsMvPolynomialMap D 0 (3 * d + 2) ((powAddSum (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).coeff
        i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ :=
    MvPolynomial.X none ^ d + ∑ j : Fin d, MvPolynomial.X (some j) * MvPolynomial.X none ^ (j : ℕ)
  have hQ : Arithmetic2.V.EffectiveForm.Bounded2 (3 * d + 2) Q := by
    refine NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (g := 2 * d + 1)
        (by omega) (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_one_add2 (g := 2 * d)
      (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (g := d * 1) (by omega) ?_)
      (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (g := d + (Finset.univ : Finset (Fin d)).card)
          (by simp; omega)
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_sum_mem2 _ _ fun j _ => ?_)))
    · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mul_pow (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial (σ :=
        Option (Fin d)) none) d
    · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (g := 1 + (j : ℕ) * 1)
        (by have := j.2; omega)
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _)
            (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mul_pow
                (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _) _))
  have x2 : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
          powAddSum (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) := by
    simp [Q, powAddSum, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
        Polynomial.map_sum]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (NSAlgOfSize.NS17.MvPolynomialLeImp.natDegree_optionEquivLeft3 hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← x2, coeff_map]

theorem existsMv_zero_mul_add (D d : ℕ) (i : ℕ) :
    ExistsMvPolynomialMap D 0 (3 * d + 2) (((-1) ^ d *
      (powAddSum (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X)).coeff i) := by
  set Q : MvPolynomial (Option (Fin d)) ℤ := MvPolynomial.C ((-1 : ℤ) ^ d) *
    ((1 - MvPolynomial.X none) ^ d + ∑ j : Fin d,
        MvPolynomial.X (some j) * (1 - MvPolynomial.X none) ^ (j : ℕ))
  have h1 : Arithmetic2.V.EffectiveForm.Bounded2 2 (1 - MvPolynomial.X none : MvPolynomial (Option (Fin d)) ℤ) := by
    rw [sub_eq_add_neg, ← MvPolynomial.C_1]
    exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_one_add2 (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mvPolynomial2
        (by norm_num)) (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_sub
            (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _))
  have hQ : Arithmetic2.V.EffectiveForm.Bounded2 (3 * d + 2) Q := by
    refine NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (g := 0 + (3 * d + 2)) (by omega)
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul (g := 0) (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mvPolynomial2
            (by simp)) ?_)
    refine NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_one_add2 (g := 3 * d + 1)
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (g := d * 2) (by omega) ?_)
      (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (g := 2 * d + 1 + (Finset.univ : Finset (Fin
          d)).card) (by simp; omega)
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_sum_mem2 _ _ fun j _ => ?_))
    · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mul_pow h1 d
    · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (g := 1 + (j : ℕ) * 2)
        (by have := j.2; omega)
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _)
            (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mul_pow h1 _))
  have x2 : (MvPolynomial.optionEquivLeft ℤ (Fin d) Q).map
      (MvPolynomial.map (Int.castRingHom ℚ)) =
          (-1) ^ d * (powAddSum (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X) := by
    simp [Q, powAddSum, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
      Polynomial.map_sum, Polynomial.sum_comp]
  refine ⟨(MvPolynomial.optionEquivLeft ℤ (Fin d) Q).coeff i, ?_,
      (NSAlgOfSize.NS17.MvPolynomialLeImp.natDegree_optionEquivLeft3 hQ).2 i⟩
  rw [pow_zero, map_one, one_mul, ← x2, coeff_map]

theorem pred10 {σ : Type} {b : ℕ} {F : MvPolynomial σ ℤ} (h : Arithmetic2.V.EffectiveForm.Bounded2 b F) :
    NSEq.Pred11 2 b F := h

theorem pow_le_add_factorial (d : ℕ) : 13 ^ d ≤ (d + 3).factorial ^ 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by ring, Nat.factorial_succ, mul_pow, pow_succ, mul_comm]
    exact Nat.mul_le_mul (le_trans (by norm_num)
        (Nat.pow_le_pow_left (show 4 ≤ d + 3 + 1 by omega) 2)) ih

theorem factorial_mul_add_one (d x' : ℕ) :
    d.factorial * ((d + 1).factorial ^ 2 - x') + 13 ^ d * d.factorial ^ 2 *
      (3 * d + 2 + d.factorial) ≤ addFactorialPow d := by
  set G := (d + 3).factorial
  have h1 : d.factorial ≤ G := Nat.factorial_le (by omega)
  have h2 : (d + 1).factorial ≤ G := Nat.factorial_le (by omega)
  have h6 : 6 ≤ G := by
    have h := Nat.factorial_le (show 3 ≤ d + 3 by omega)
    have h3 : Nat.factorial 3 = 6 := rfl
    omega
  have h3 : 3 * d + 2 ≤ G := by
    have hf : d + 2 ≤ (d + 2).factorial := Nat.self_le_factorial _
    have hG : G = (d + 3) * (d + 2).factorial := Nat.factorial_succ (d + 2)
    nlinarith
  have hA : d.factorial * ((d + 1).factorial ^ 2 - x') ≤ G * G ^ 2 :=
    Nat.mul_le_mul h1 ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left h2 2))
  have hB : 13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial) ≤ G ^ 2 * G ^ 2 * (G + G) :=
    Nat.mul_le_mul (Nat.mul_le_mul (pow_le_add_factorial d) (Nat.pow_le_pow_left h1 2))
        (Nat.add_le_add h3 h1)
  have hG : G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) ≤ G ^ 6 := by
    have h5 : G ^ 3 ≤ G ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    calc G * G ^ 2 + G ^ 2 * G ^ 2 * (G + G) = G ^ 3 + 2 * G ^ 5 := by ring
      _ ≤ 3 * G ^ 5 := by omega
      _ ≤ G * G ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = G ^ 6 := by ring
  exact (Nat.add_le_add hA hB).trans hG

end CommRingAlgebraCommRing

open CommRingAlgebraCommRing NSExistsMvPolynomial in
theorem commRing16 : CommRingAlgebraCommRing := by
  refine ⟨fun R S _ _ _ _ φ d t => NSAddOneMap.addSub_comp_eq_addSub φ t, fun d => ?_⟩
  intro 𝒮
  refine ⟨NSAddOneMap.addSub_length_le_mul _, fun f hf =>
    ⟨NSCoeffTotalDegree.totalDegree_le_factorial_pow2 d f hf, ?_⟩⟩
  have hD0 : 0 < d.factorial := Nat.factorial_pos d
  have key : ∃ x', x' + 1 ≤ d.factorial ^ 2 * (0 + 1) ∧
      ExistsMvPolynomialMap d.factorial x' (13 ^ d * d.factorial ^ 2 * (3 * d + 2 + d.factorial)) f := by
    simp only [𝒮, addSubOne, List.mem_append] at hf
    rcases hf with hf | hf
    · exact add_one_le_factorial hD0 d 0 _ _ dvd_rfl (NSCoeffTotalDegree.powAdd_fin_imp_mvPolynomial d).1 (by simp)
        (existsMv_zero_mul_add_powAdd_fin_imp _ d) f hf
    · exact add_one_le_factorial hD0 d 0 _ _ dvd_rfl (NSCoeffTotalDegree.sub_one_pow_mul_powAdd_fin_imp d).1 (by simp)
        (existsMv_zero_mul_add _ d) f hf
  obtain ⟨x', hx', hs⟩ := key
  have hE : x' ≤ (d + 1).factorial ^ 2 := by
    have := Nat.pow_le_pow_left (Nat.factorial_le (show d ≤ d + 1 by omega)) 2
    omega
  obtain ⟨F, hF, hb⟩ := hs.add11 ((d + 1).factorial ^ 2 - x')
  rw [Nat.add_sub_cancel' hE] at hF
  refine ⟨F, pred10 (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (factorial_mul_add_one d x')
      hb), ?_⟩
  rw [hF, MvPolynomial.smul_eq_C_mul]

end ExplicitBounds2.NS393.NSAddLePow
