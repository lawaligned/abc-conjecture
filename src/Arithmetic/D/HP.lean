import Mathlib
import Arithmetic.AbcStatement.Radical

noncomputable section
namespace Arithmetic2.D
open NumberField Polynomial

abbrev mvPolynomialFinSection (F : Type) [Field F] := MvPolynomial (Fin 2) F

section Defs
variable {F : Type} [Field F]

structure Covec (a N : ℕ) (G : (mvPolynomialFinSection F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

def eq52 (G H : (mvPolynomialFinSection F)[X]) : mvPolynomialFinSection F := Algebra.norm (mvPolynomialFinSection F) (AdjoinRoot.mk G H)

def varWt (i : Fin 2) (G : (mvPolynomialFinSection F)[X]) : (mvPolynomialFinSection F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def mulVarWtZero (G : (mvPolynomialFinSection F)[X]) (α β : F) (lam : mvPolynomialFinSection F) : (mvPolynomialFinSection F)[X] :=
  C (MvPolynomial.C α) * varWt 0 G + C (MvPolynomial.C β) * varWt 1 G + C lam * derivative G

structure Data2 (a N : ℕ) (G : (mvPolynomialFinSection F)[X]) (α β : F) (lam : mvPolynomialFinSection F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : Covec a N G
  isHomogeneousSubOne2 : lam.IsHomogeneous (a - 1)
  irreducibleMapAlgebraMapAlgebraicClosure : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : mvPolynomialFinSection F, h ∣ eq52 G (derivative G) → h ∣ eq52 G (mulVarWtZero G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def Smooth2 (N : ℕ) (G : MvPolynomial (Fin 3) F) : Prop :=
  G.IsHomogeneous N ∧ ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 →
    ∃ i, MvPolynomial.eval P (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)) ≠ 0

def SuperellipticCondition (N m : ℕ) : Prop := 2 ≤ N ∧ ∃ a : ℕ, 3 ≤ a * (N - 1) ∧ (m = a * N ∨ m + 1 = a * N)

end Defs

section NSAbsFinEq
variable {F : Type} [Field F] [NumberField F]
def hP3 {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, AbcStatement2.ht (P.coeff m)
def sumMemSupport6 (G : (mvPolynomialFinSection F)[X]) : ℝ := ∑ i ∈ G.support, hP3 (G.coeff i)
def hU2 (f : F[X]) : ℝ := ∑ i ∈ f.support, AbcStatement2.ht (f.coeff i)
end NSAbsFinEq

def FieldNumberFieldFinrank27 (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (mvPolynomialFinSection F)[X]) (α β : F) (lam : mvPolynomialFinSection F), Data2 a N G α β lam →
      ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
        AbcStatement2.ht t ≤ A * (1 + sumMemSupport6 G + AbcStatement2.ht α + AbcStatement2.ht β + hP3 lam + Real.log |(discr F : ℝ)|)

def ExistsFieldNumberDefPredImp : Prop := ∀ a N d : ℕ, ∃ A : ℝ, FieldNumberFieldFinrank27 a N d A

def Pred40 (P1 : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ a N d, FieldNumberFieldFinrank27 a N d (P1 a N d)

def ExistsImpComputable5 : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ Pred40 A

def FieldNumberFieldFinrank12 (N m d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      AbcStatement2.ht t ≤ A * (1 + hU2 f + Real.log |(discr F : ℝ)|)

def SuperellipticConditionImpExists : Prop := ∀ N m d : ℕ, SuperellipticCondition N m → ∃ A : ℝ, FieldNumberFieldFinrank12 N m d A

def SuperellipticConditionImpFieldNumber (P1 : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ N m d, SuperellipticCondition N m → FieldNumberFieldFinrank12 N m d (P1 N m d)

def ExistsImpComputableEqGt : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ SuperellipticConditionImpFieldNumber A

def FieldNumberFieldFinrank19 (N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, Smooth2 N G → ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 →
      ∀ i j, P i ≠ 0 → AbcStatement2.ht (P j / P i) ≤ A * (1 + hP3 G + Real.log |(discr F : ℝ)|)

def LeImpExists7 : Prop := ∀ N d : ℕ, 4 ≤ N → ∃ A : ℝ, FieldNumberFieldFinrank19 N d A

def LeImpFieldNumber4 (P1 : ℕ → ℕ → ℕ) : Prop := ∀ N d, 4 ≤ N → FieldNumberFieldFinrank19 N d (P1 N d)

def ExistsImpComputable₂And : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ LeImpFieldNumber4 A

end Arithmetic2.D
