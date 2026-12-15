import Arithmetic.D.HP

noncomputable section
namespace ExplicitBounds2.CurveHeights2
open Arithmetic2 Arithmetic2.D
open NumberField Polynomial

def FieldNumberFieldLeImpLe (cS : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N m a : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → 3 ≤ a * (N - 1) →
      (m = a * N ∨ m + 1 = a * N) →
    ∀ f : F[X], Squarefree f → f.natDegree = m →
      ∃ (G : (mvPolynomialFinSection F)[X]) (α β : F) (lam : mvPolynomialFinSection F), Data2 a N G α β lam ∧
        sumMemSupport6 G + AbcStatement2.ht α + AbcStatement2.ht β + hP3 lam ≤ cS N m * (1 + hU2 f) ∧
        ∀ s t : F, s ^ N = f.eval t → G.eval₂ (MvPolynomial.eval ![1, t]) s = 0

def FieldNumberFieldLe3 (P1 : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 4 ≤ N → ∀ G : MvPolynomial (Fin 3) F, Smooth2 N G →
    ∃ (G' : (mvPolynomialFinSection F)[X]) (α β : F) (lam : mvPolynomialFinSection F), Data2 1 N G' α β lam ∧
      sumMemSupport6 G' + AbcStatement2.ht α + AbcStatement2.ht β + hP3 lam ≤ P1 N * (1 + hP3 G) ∧
      ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
        AbcStatement2.ht (P j / P i) ≤ P1 N * (1 + hP3 G) ∨
        ∃ s t : F, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ AbcStatement2.ht (P j / P i) ≤
            P1 N * (1 + hP3 G + AbcStatement2.ht t)

end ExplicitBounds2.CurveHeights2
