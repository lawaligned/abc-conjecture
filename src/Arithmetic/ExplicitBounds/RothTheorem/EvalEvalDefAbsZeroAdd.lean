import Arithmetic.Roth.MulLogAdd
import Arithmetic.ExplicitBounds.NSAbsLeCoefficient.LogPlusMulLeLogPlus

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2 MvPolynomial

theorem smallPoly_subRename {d k Q : ℕ} {J : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hF :
    F.IsHomogeneous d)
    (hdk : d ≤ k) (hk : 1 ≤ k) (hL : 1 ≤ fn205 F) (hQ : (Q : ℝ) * Real.log (fn205 F) ≤ J) (j : Unit) :
    SmallPoly k Q J (subRenameCastSucc F j) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
      exact hk
    · exact (totalDegree_rename_le _ _).trans (hF.totalDegree_le.trans hdk)
  · have h1 := NSAbsLeCoefficient.Liouville.logPlus_le_log2 hL
      (NSAbsLeCoefficient.Liouville.aux226 F hL a j)
    have h2 : (Q : ℝ) * logPlus ((subRenameCastSucc F j).coeff a) ≤ Q * Real.log (fn205 F) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    linarith

theorem eval_evalDef_subRename_eq (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (j : Unit) : eval (evalDefDefFact F x y) (subRenameCastSucc F j)
    = 0 := by
  simp only [subRenameCastSucc, map_sub, eval_X, eval_rename]
  have h6 : (evalDefDefFact F x y ∘ Fin.castSucc : Fin 2 → ℤ) = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  rw [h6]
  exact sub_self _

theorem smallPoly_absZero {k Q : ℕ} {J : ℝ} (hk : 1 ≤ k) (tendstoAtTop : 0 ≤ J) (j : ℕ) (f : Fin 2) :
    SmallPoly k Q J (absZeroEq3 j f) := by
  have key : ∀ P : MvPolynomial (Fin 3) ℤ, P.totalDegree ≤ 1 → (∀ a, |P.coeff a| ≤ 1) → SmallPoly k Q J P
      :=
    fun P hP hc => ⟨hP.trans hk, fun a => by
      rw [NSAbsLeCoefficient.Liouville.logPlus_eq_zero (hc a), mul_zero]
      exact tendstoAtTop⟩
  have hX : ∀ i : Fin 3, SmallPoly k Q J (X i) := fun i =>
    key _ (totalDegree_X i).le fun a => by
      rw [coeff_X']
      split_ifs <;> simp
  have h1 : SmallPoly k Q J (1 : MvPolynomial (Fin 3) ℤ) :=
    key _ (by rw [totalDegree_one]; omega) fun a => by
      rw [coeff_one]
      split_ifs <;> simp
  rcases j with _ | j <;> fin_cases f
  · exact hX 1
  · exact h1
  · exact hX 0
  · exact hX 1

theorem eval_evalDef_absZero_zero (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (f : Fin 2) :
    eval (evalDefDefFact F x y) (absZeroEq3 0 f) = ![y, 1] f := by
  fin_cases f <;> simp [absZeroEq3, evalDefDefFact]

theorem eval_evalDef_absZero_add (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (j : ℕ) (f : Fin 2) :
    eval (evalDefDefFact F x y) (absZeroEq3 (j + 1) f) = ![x, y] f := by
  fin_cases f <;> simp [absZeroEq3, evalDefDefFact]

end ExplicitBounds2.RothTheorem2
