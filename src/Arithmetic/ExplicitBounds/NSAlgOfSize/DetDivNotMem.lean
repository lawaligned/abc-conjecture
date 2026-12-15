import Arithmetic.ExplicitBounds.NSAlgOfSize.LiftImpFieldNumberImpFieldNumber

section

noncomputable section
namespace ExplicitBounds2.NSAlgOfSize.LiftSubUnit
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

def detDivNot_mem {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) :
    MvPolynomial ι R :=
  Matrix.det fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)

def FintypeDecidableEqCommRingFieldAlgebra : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F]
    [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F), Not_memAevalEq T ρ x → aeval x (detDivNot_mem T ρ) ≠ 0

def FintypeDecidableEqCommRing : Prop := ∀ (ι A : Type) [Fintype ι] [DecidableEq ι] [CommRing A] [IsDomain A]
    (T : Finset ι)
  (ρ : ι → MvPolynomial ι A) (P : Ideal (MvPolynomial ι A)), P.IsPrime → (∀ i ∉ T, ρ i ∈ P) →
    detDivNot_mem T ρ ∉ P → ∃ q : Ideal (MvPolynomial ι A), q.IsPrime ∧ q ≤ P ∧ (∀ i ∉ T, ρ i ∈ q) ∧
      ∀ f : MvPolynomial T A, rename Subtype.val f ∈ q → f = 0

def FieldCharZeroField3 : Prop := ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [CharZero F] [Fintype ι]
    (z : Arithmetic2.V.Def K F)
  (T : Finset ι) (x : ι → F) (q : Ideal (MvPolynomial ι z.A)), q.IsPrime →
  Subfield.closure (z.A : Set K) = ⊤ → q ≤ RingHom.ker (eval₂Hom z.φ x) →
  (∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : Arithmetic2.V.Def K' F),
      MemNeZeroImpInv z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
      (∀ r ∈ q, eval₂ ((algebraMap K K').comp z.A.subtype) x' r = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

def FintypeDecidableImpFintypeDecidable : Prop := FintypeDecidableEqCommRingFieldAlgebra → FintypeDecidableEqCommRing → FieldCharZeroField3 →
    NSAndJumpOne.FieldCharZeroFieldCharZeroFintype

end ExplicitBounds2.NSAlgOfSize.LiftSubUnit
