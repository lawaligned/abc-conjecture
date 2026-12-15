import Arithmetic.ExplicitBounds.NSAddVerschiebungPow.EvalCoeffEqEval
import Arithmetic.ExplicitBounds.NSCommRingFin.LtCoeffTeichmullerCoeffZero

section

noncomputable section

namespace ExplicitBounds2.NSCommRingFin

open CoreLib CoreLib.JetTheory.Jet Polynomial ExplicitBounds2.NSAddVerschiebungPow

def absZeroEq10 (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * absZeroEq10 G c j

theorem monotone_absZero (G c : ℕ) : Monotone (absZeroEq10 G c) :=
  monotone_nat_of_le_succ fun j => by simp only [absZeroEq10]; nlinarith

def FactPrimeFieldCharPCommRing (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, LtCoeffMem p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 →
    LtCoeffMem p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    LtCoeffMem p K n x c (WittVector.teichmuller p u) → LtCoeffMem p K n x c' θ

theorem factPrime_absZero (G c n : ℕ) : FactPrimeFieldCharPCommRing G c n (absZeroEq10 G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg h6 hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  have hc (j : ℕ) : (c : ℝ) ≤ absZeroEq10 G c j := by
    exact_mod_cast monotone_absZero G c (Nat.zero_le j)
  have hlt {i j : ℕ} (h : i < j) : (eqGtLt θ j).coeff i = θ.coeff i := by simp [eqGtLt, h]
  have h8 {i j : ℕ} (h : j ≤ i) : (eqGtLt θ j).coeff i = 0 := by
    simp [eqGtLt, Nat.not_lt.2 h]
  have key (j : ℕ) : LtCoeffMem p K n x (absZeroEq10 G c j) (eqGtLt θ (j + 1)) := by
    induction j with
    | zero =>
      have h : eqGtLt θ 1 = WittVector.teichmuller p (θ.coeff 0) := by
        ext (_ | i) <;> simp [eqGtLt, WittVector.teichmuller_coeff_pos]
      rw [h]
      exact hθ
    | succ j ih =>
      intro l hl
      rcases lt_trichotomy l (j + 1) with hlj | rfl | hlj
      · have h := ih l hl
        rw [hlt hlj] at h
        rw [hlt (by omega)]
        exact monotone_wtLE p K n x
          (by gcongr; exact_mod_cast monotone_absZero G c (Nat.le_succ j)) h
      · rw [hlt (by omega)]
        have fn99 := eval_coeff_eq_eval (j := j + 1) g θ (by omega)
        rw [h6, WittVector.zero_coeff] at fn99
        have hD : u ^ p ^ (j + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (j + 1) = 1 := by
          rw [← mul_pow, hu, one_pow]
        have h9 : θ.coeff (j + 1) =
            -(u ^ p ^ (j + 1) * (g.eval (eqGtLt θ (j + 1))).coeff (j + 1)) := by
          linear_combination u ^ p ^ (j + 1) * fn99.symm - θ.coeff (j + 1) * hD
        have h10 := pow_mem_wtLE_mul (hu' 0 (by omega)) (p ^ (j + 1))
        rw [WittVector.teichmuller_coeff_zero] at h10
        have x2 := LtCoeffMem.eval g (fun k => (hg k).mono (hc j)) ih hG (j + 1) hl
        rw [h9]
        refine Submodule.neg_mem _ (monotone_wtLE p K n x ?_ (mul_mem_wtLE_add h10 x2))
        calc _ = ((c + (G + 1) * absZeroEq10 G c j : ℕ) : ℝ) * (p : ℝ) ^ (j + 1 + 1) / p ^ n := by
              push_cast; ring
          _ ≤ _ := by gcongr; simp only [absZeroEq10]; omega
      · rw [h8 (by omega)]
        exact Submodule.zero_mem _
  intro j hj
  simpa [hlt (Nat.lt_succ_of_lt hj)] using key n j hj

theorem existsFact : ExistsFactPrime :=
  fun G c n => ⟨absZeroEq10 G c n, factPrime_absZero G c n⟩

end ExplicitBounds2.NSCommRingFin
