import Arithmetic.Roth.MulLogAdd
import Arithmetic.ExplicitBounds.RothTheorem.ImpComputableImpComputableEq
import Arithmetic.FintypeCardLe
import Arithmetic.ExplicitBounds.NSAbsLeCoefficient.ZeroLeLog

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2

theorem le_mulAdd_and_le (n d t : ℕ) : n ≤ mulAddPowAdd n d t ∧ 3 ≤ mulAddPowAdd n d t ∧ 4 * (d + 2) ≤ mulAddPowAdd n d
    t := by
  unfold mulAddPowAdd addPowMulSub
  generalize addPowMulAddDef (2 * (n - 1)) (mulPowMul2 n d t) = a
  generalize subOneMul n d t = b
  generalize mulPowMul2 n d t = c
  omega

theorem isCoprime2 {d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    (h : IsCoprimeImpEvalDef d (κ + β) 0 C F) :
    IsCoprimeImpEvalDef d κ β C F := by
  intro x y hxy hm hH
  have e : (d : ℝ) - κ - β = d - (κ + β) - 0 := by ring
  rw [e]
  exact h x y hxy hm hH

theorem isCoprime3 {d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C)
    (hβ : β' ≤ β)
    (h : IsCoprimeImpEvalDef d κ β' C F) : IsCoprimeImpEvalDef d κ β C F := by
  intro x y hxy hm hH
  have hL := NSAbsLeCoefficient.zero_le_log F
  have h0 : 0 ≤ Real.log (maxAbsDef x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem leImp_eq_gt_addOne {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      IntCriterion (Fin 3) Unit (Fin 2) n 2 (mulAddPowAdd n d t) (J₀ n (mulAddPowAdd n d t)) (Q n (mulAddPowAdd n d t)))
    (hP : LeImpLe mulAddPowAdd adm) (hL : LeImpOneLe) (hS : LeImpMvPolynomial) :
    LeImpLeImpOne adm fun n d t => addOneMulAddPow
        (addOneMul3 (J₀ n (mulAddPowAdd n d t)) (Q n (mulAddPowAdd n d t)) (mulAddPowAdd n d t)) d := by
  intro n d t hn hd κ hκ hβ F hF
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact isCoprime2 (hS d _ _ hd
    (fun F' hF' ha => hL n d _ K h e t₀ _ _ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF)

theorem intCriterion_fin_unit_fin {B : ℕ → ℕ} (hB : FintypeCardLe2 B) (n d t : ℕ) (hn : 2 ≤ n) :
    IntCriterion (Fin 3) Unit (Fin 2) n 2 (mulAddPowAdd n d t) (B (mulAddPowAdd n d t)) (B (mulAddPowAdd n d t)) :=
  hB (Fin 3) Unit (Fin 2) n 2 (mulAddPowAdd n d t)
    (by rw [Fintype.card_fin]; exact (le_mulAdd_and_le n d t).2.1)
    (by rw [Fintype.card_unit]; have := (le_mulAdd_and_le n d t).2.1; omega)
    (by rw [Fintype.card_fin]; have := (le_mulAdd_and_le n d t).2.1; omega)
    (by omega) (le_mulAdd_and_le n d t).1 (by have := (le_mulAdd_and_le n d t).2.1; omega)

theorem leImp9 {C : ℕ → ℕ → ℕ → ℕ} (h : LeImpLeImpLeAnd C) : LeImpLeImpZero := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ h6 F hF =>
    isCoprime3 (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ (by linarith) F hF)⟩

theorem leImp {C : ℕ → ℕ → ℕ} (h : LeImpPolynomialNat C) : LeImpZero5 := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα x y hy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
      (h d t hd f hf hirr α hα x y hy hY)

theorem leImp_defLe {B : ℕ → ℕ} (hB : FintypeCardLe2 B) (hP : LeImpLe mulAddPowAdd LeAndMulSumMemOne) (hL
    : LeImpOneLe)
    (hS : LeImpMvPolynomial) :
    LeImpLeImpLeAnd (defLeImpImp B) :=
  leImp_eq_gt_addOne (J₀ := fun _ k => B k) (Q := fun _ k => B k)
      (fun n d t hn _ => intCriterion_fin_unit_fin hB n d t hn)
    hP hL hS

theorem leImp_addMul_defLe {B : ℕ → ℕ} (hB : FintypeCardLe2 B) (l2 : LeImpLe mulAddPowAdd LeAndMul)
    (hL : LeImpOneLe)
    (hS : LeImpMvPolynomial) (hR : ImpLeImpImp) : LeImpPolynomialNat (addMulMulLog (defLeImpImp B)) :=
  hR _ (leImp_eq_gt_addOne (J₀ := fun _ k => B k) (Q := fun _ k => B k)
    (fun n d t hn _ => intCriterion_fin_unit_fin hB n d t hn) l2 hL hS)

theorem existsImp28 {B : ℕ → ℕ} (hB : FintypeCardLe2 B) (arg3 : Computable B)
    (hc : ImpComputableImpComputableEq)
    (l2 : LeImpLe mulAddPowAdd LeAndMul) (hL : LeImpOneLe) (hS : LeImpMvPolynomial)
        (hR : ImpLeImpImp) : ExistsImpComputable7 :=
  ⟨_, (hc B arg3).2, leImp_addMul_defLe hB l2 hL hS hR⟩

theorem existsImp10 {B : ℕ → ℕ} (hB : FintypeCardLe2 B) (arg3 : Computable B)
    (hc : ImpComputableImpComputableEq) (hP : LeImpLe mulAddPowAdd LeAndMulSumMemOne)
    (hL : LeImpOneLe) (hS : LeImpMvPolynomial) : ExistsImpComputable8 :=
  ⟨_, (hc B arg3).1, leImp_defLe hB hP hL hS⟩

end ExplicitBounds2.RothTheorem2
