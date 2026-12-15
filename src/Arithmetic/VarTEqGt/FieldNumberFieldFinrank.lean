import Arithmetic.D.HP

noncomputable section
namespace Arithmetic2.VarTEqGt
open NumberField Polynomial D

def FieldNumberFieldFinrank24 (a N d : ℕ) (A B : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (mvPolynomialFinSection F)[X]) (α β : F) (lam : mvPolynomialFinSection F), Data2 a N G α β lam →
      ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
        AbcStatement2.ht t ≤ A * (1 + sumMemSupport6 G + AbcStatement2.ht α + AbcStatement2.ht β + hP3 lam + Real.log |(discr F : ℝ)|) + B

def FieldNumberMulPow : Prop := ∀ a N d : ℕ,
  FieldNumberFieldFinrank24 a N d ((15 * a * N * d : ℝ) ^ (10 ^ 13 * d ^ 3)) ((15 * a * N * d : ℝ) ^ (10 ^ 38 * d ^ 3))

def SuperellipticConditionImpField : Prop := ∀ N m d : ℕ, SuperellipticCondition N m →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      AbcStatement2.ht t ≤ (15 * (m + 1) * d : ℝ) ^ (2 * 10 ^ 13 * d ^ 3) * (1 + hU2 f + Real.log |(discr F : ℝ)|) +
        (15 * (m + 1) * d : ℝ) ^ (10 ^ 38 * d ^ 3)

def LeImpField13 : Prop := ∀ N d : ℕ, 4 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, Smooth2 N G → ∀ P : Fin 3 → F, MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
      AbcStatement2.ht (P j / P i) ≤ (15 * N * d : ℝ) ^ (2 * 10 ^ 13 * d ^ 3) * (1 + hP3 G + Real.log |(discr F : ℝ)|) +
        (15 * N * d : ℝ) ^ (2 * 10 ^ 38 * d ^ 3)

end Arithmetic2.VarTEqGt
