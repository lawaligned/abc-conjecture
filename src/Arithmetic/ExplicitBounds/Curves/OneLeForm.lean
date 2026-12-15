import Arithmetic.ExplicitBounds.Curves.ComputableEqGtAddOne

noncomputable section

namespace ExplicitBounds2.Curves.NSExistsFieldNumber

open NumberField Polynomial

section
variable {F : Type} [Field F]

structure MonicDegNatDegree (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

noncomputable def normMvPolynomialFin (G H : (MvPolynomial (Fin 2) F)[X]) : MvPolynomial (Fin 2) F :=
  Algebra.norm (MvPolynomial (Fin 2) F) (AdjoinRoot.mk G H)

noncomputable def sumMemSupportMonomialPderiv (i : Fin 2) (G : (MvPolynomial (Fin 2) F)[X]) :
    (MvPolynomial (Fin 2) F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

noncomputable def mulSumMemZero (G : (MvPolynomial (Fin 2) F)[X]) (α β : F)
    (lm : MvPolynomial (Fin 2) F) :=
  C (MvPolynomial.C α) * sumMemSupportMonomialPderiv 0 G + C (MvPolynomial.C β) * sumMemSupportMonomialPderiv 1 G +
    C lm * derivative G

structure OneLeForm (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) (α β : F)
    (lm : MvPolynomial (Fin 2) F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : MonicDegNatDegree a N G
  lam : lm.IsHomogeneous (a - 1)
  irreducibleMapAlgebraMapAlgebraicClosure : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : MvPolynomial (Fin 2) F, h ∣ normMvPolynomialFin G (derivative G) →
    h ∣ normMvPolynomialFin G (mulSumMemZero G α β lm) → h.totalDegree + 2 * N < a * N * (N - 1)

end

section
variable {F : Type} [Field F]
variable [NumberField F]

noncomputable def sumMemSupportCoeffDef (P : MvPolynomial (Fin 2) F) : ℝ :=
  ∑ m ∈ P.support, AbcStatement2.ht (P.coeff m)

noncomputable def sumMemSupportCoeffSection (G : (MvPolynomial (Fin 2) F)[X]) : ℝ :=
  ∑ i ∈ G.support, sumMemSupportCoeffDef (G.coeff i)

end

section

def FieldNumberFieldFinrank9 (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F),
    OneLeForm a N G α β lm →
  ∀ s t : F, eval₂ (MvPolynomial.eval ![1, t]) s G = 0 →
    AbcStatement2.ht t ≤ A * (1 + sumMemSupportCoeffSection G + AbcStatement2.ht α + AbcStatement2.ht β + sumMemSupportCoeffDef lm +
      Real.log |(discr F : ℝ)|)

def ExistsFieldNumberDef : Prop := ∀ a N d : ℕ, ∃ A : ℝ, FieldNumberFieldFinrank9 a N d A

def ExistsImpComputableAndFieldNumber : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ a N d, FieldNumberFieldFinrank9 a N d (A (a, N, d))

theorem fieldNumber50 {a N d : ℕ} {A : ℝ} (h : Arithmetic2.D.FieldNumberFieldFinrank27 a N d A) : FieldNumberFieldFinrank9 a N d A :=
  fun F _ _ hd G α β lm hD ↦
    h F hd G α β lm
      ⟨hD.a1, hD.N2, ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩, hD.lam, hD.irreducibleMapAlgebraMapAlgebraicClosure, hD.R⟩

theorem existsField (h : Arithmetic2.D.ExistsFieldNumberDefPredImp) : ExistsFieldNumberDef :=
  fun a N d ↦ (h a N d).imp fun _ ↦ fieldNumber50

theorem existsImp19 (h : Arithmetic2.D.ExistsImpComputable5) : ExistsImpComputableAndFieldNumber :=
  let ⟨A, hA, hc⟩ := h
  ⟨fun q ↦ A q.1 q.2.1 q.2.2, hA, fun a N d ↦ fieldNumber50 (hc a N d)⟩

end

theorem existsField2 : ExistsFieldNumberDef :=
  existsField field123

theorem existsImp15 : ExistsImpComputableAndFieldNumber :=
  existsImp19 existsImp23

end ExplicitBounds2.Curves.NSExistsFieldNumber
