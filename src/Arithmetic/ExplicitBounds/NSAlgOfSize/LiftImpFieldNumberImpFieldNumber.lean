import Arithmetic.ExplicitBounds.NSAlgOfSize.ExceptionalCompOr

section

noncomputable section
namespace ExplicitBounds2.NSAlgOfSize.NSAndJumpOne
open Arithmetic2 Arithmetic2.V _root_.AbcStatement2 NumberField MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)
variable (G G' : ℕ → ℕ)

def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f

def FieldCharZeroFieldCharZeroFintype : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F]
    [Fintype ι] (z : Arithmetic2.V.Def K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → Not_memAevalEq T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : Arithmetic2.V.Def K' F),
      MemNeZeroImpInv z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
      (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

def FintypeDecidableEqCommRingFieldCharZero : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F]
    [CharZero F] [Algebra R F]
  (T T₀ : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), Not_memAevalEq T ρ x →
  (∃ x' : T → F, (∀ t : T, (t : ι) ∈ T₀ → x' t = x t) ∧ aeval x' μ ≠ 0) →
    aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), (j : ι) ∉ T₀ ∧ ℓ.length ≤
      μ.totalDegree ∧ Not_memAevalEq (T.erase j)
          (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

def Pred43 (X : Struct7) {τ : Type} [Fintype τ] (ω : τ → ℚ) (S : NSAddCardAdd.FintypeFinsetImp (Fin X.s ⊕
    τ))
    (c : S.γ → ℚ) : Prop :=
  S.NotMemAndNotMem c (Sum.elim (X.z.val ∘ X.T) ω) ∧ (∀ i, .inl i ∈ S.T) ∧
    ∃ a : Fin X.m ↪ S.γ, ∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))

def StructFintypeImp2 : Prop := ∀ (X : Struct7) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
    (S : NSAddCardAdd.FintypeFinsetImp (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.Pred13 g → card τ ≤ g → S.CardLeAndBounded2And g → Pred43 X ω S c →
    ∃ (X' : Struct7) (ε : Struct7.RingHomFinCoord X X'), ε.ExistsImpEqAndDerivation ω ∧ X'.Pred13 (G g) ∧
      (∀ k', (∃ k, X'.z.val (X'.c k') = X.z.val (X.c k)) ∨ ∃ k, X'.z.val (X'.c k') = c k) ∧
      (∀ (h : ℕ) (J : ℝ), X.LeMulAnd h J → (∀ t, ht (ω t) ≤ h * J) → X'.LeMulAnd h J) ∧
      ∀ e r, X'.ExceptionalCompOr e r → Exceptional e (S.elimEqGtEqGt c (Sum.elim (X.z.val ∘ X.T) ω)) ∨
        ExistsMvPolynomialNeZeroAnd e r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i

def StructFintypeImp3 : Prop := ∀ (X : Struct7) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
    (S : NSAddCardAdd.FintypeFinsetImp (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.s + card τ ≤ g → S.CardLeAndBounded2And g → Pred43 X ω S c →
    (Exceptional g (S.elimEqGtEqGt c (Sum.elim (X.z.val ∘ X.T) ω)) → X.ExceptionalCompOr g (G g * (1 + ∑ k, ht (c
        k))) ∨
      ∃ (S' : NSAddCardAdd.FintypeFinsetImp (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.CardLeAndBounded2And (G g) ∧
          Pred43 X ω S' c' ∧
        (∀ k', ∃ k, c' k' = c k) ∧ (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
    ∀ r : ℝ, (ExistsMvPolynomialNeZeroAnd g r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i) → X.ExceptionalCompOr g r ∨
      ∃ (S' : NSAddCardAdd.FintypeFinsetImp (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.CardLeAndBounded2And (G g) ∧
          Pred43 X ω S' c' ∧
        (∀ k', (∃ k, c' k' = c k) ∨ ht (c' k') ≤ r) ∧ S'.T.card < S.T.card

def StructFintypeImpFintypeFinsetFin : Prop := ∀ (X : Struct7) (g g' : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
  (S : NSAddCardAdd.FintypeFinsetImp (Fin X.s ⊕ τ)) (c : S.γ → ℚ), X.Pred13 g → X.LeMulAnd g J → card τ ≤ g
      →
      (∀ t, ht (ω t) ≤ g * J) → S.CardLeAndBounded2And g →
  Pred43 X ω S c → g ≤ g' → X.SmallPoly (G' g') J → (∀ k, G' g' * ht (c k) ≤ J) →
    X.ExceptionalCompOr (G' g) (J / (g' + 1)) ∨ X.ExistsStructRingHom G ω g (G' g) J ∨
      ∃ (S' : NSAddCardAdd.FintypeFinsetImp (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.CardLeAndBounded2And (G' g) ∧
          Pred43 X ω S' c' ∧
        (∀ k, (g' + 1) * ht (c' k) ≤ J) ∧ S'.T.card < S.T.card

def _root_.Arithmetic2.V.NSFintypeDecidableEq2.NSAndJumpOne.FieldNumberFieldFintypeImpMvPolynomial : Prop :=
  ∀ (g : ℕ) (F π μ ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
    (A : μ → ι → MvPolynomial π ℤ), card ι ≤ g → (∀ m l, Bounded2 g (A m l)) →
    (∃ a : ι → F, a ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * a l = 0) →
    ∃ a : ι → F, a ≠ 0 ∧ (∀ l, ht (a l) ≤ G g * (1 + ∑ k, ht (p k))) ∧
      ∀ m, ∑ l, aeval p (A m l) * a l = 0

def _root_.Arithmetic2.V.NSFintypeDecidableEq2.NSAndJumpOne.FieldNumberFieldFintypeImpFinset : Prop :=
  ∀ (g : ℕ) (F π ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
    (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F),
    card ι ≤ g → (∀ i, Bounded2 g (ρ i)) → Not_memAevalEq T (fun i => subst p (ρ i)) x →
    ∀ l, ExistsMvPolynomialNeZeroAnd (G g) (G g * (1 + ∑ k, ht (p k)))
      fun o : Option T => o.elim (x l) fun t => x t

def _root_.Arithmetic2.V.NSFintypeDecidableEq2.NSAndJumpOne.StructFinImp : Prop :=
  ∀ (X : Struct7) (g b : ℕ) (t : Fin b → X.K) (r J : ℝ), X.Struct59 g (G g) J →
    AlgebraicIndependent X.κ t → (∀ k, AlgOfSize g X.y (t k)) →
    ExistsMvPolynomialNeZeroAnd g r (X.z.val ∘ t) →
    ExistsMvPolynomialNeZeroAnd (G g) (G g * (1 + r + ∑ k, ht (X.z.val (X.c k)))) (X.z.val ∘ X.T)

def ExistsStructImp : Prop := ∃ X : Struct7, ∀ (G : ℕ → ℕ) (g : ℕ) (J : ℝ), G g ≤ J → X.PredAndLeMul G g J

def FieldCharImpFieldCharImpFintypeField : Prop := FieldCharZeroIntermediateFieldFinImp → FieldCharZeroFieldCharZeroFintype → NSAddCardAdd.Field.FintypeFieldFinset
    → ∀ G G', Lift G G' →
  Pred13.Struct52 G → StructFintypeImp2 G'
def FintypeDecidableImpLift : Prop := FintypeDecidableEqCommRingFieldCharZero → ∀ G G', Lift G G' → Arithmetic2.V.EffectiveForm.FieldNumberFieldFintypeImpQuotOfSize G →
    StructFintypeImp3 G'
def AndJumpOneImpStructFintypeImp : Prop := ∀ G G', AndJumpPow 1 G G' → StructFintypeImp2 G → StructFintypeImp3 G → StructFintypeImpFintypeFinsetFin G G'
def AndJumpOneImp2 : Prop := ∀ G H G', AndJumpPow 1 H G' → StructFintypeImpFintypeFinsetFin G H → Arithmetic2.V.NSFintypeDecidableEq2.StructFintypeImp G G'
def LiftImpFieldNumber : Prop := ∀ G G', Lift G G' → Arithmetic2.V.EffectiveForm.FieldNumberFieldFintypeImpQuotOfSize G →
  Arithmetic2.V.NSFintypeDecidableEq2.NSAndJumpOne.FieldNumberFieldFintypeImpMvPolynomial G'
def LiftImpFieldNumberImpFieldNumber : Prop := ∀ G G', Lift G G' → Arithmetic2.V.NSFintypeDecidableEq2.NSAndJumpOne.FieldNumberFieldFintypeImpMvPolynomial G →
  Arithmetic2.V.NSFintypeDecidableEq2.NSAndJumpOne.FieldNumberFieldFintypeImpFinset G'
def FieldCharImpFieldCharImpLift : Prop := Arithmetic2.V.NSFieldCharZero3.FieldCharZeroIntermediateFieldDecidableEq → NSFieldCharZero2.NSExistsFiniteImp.FieldCharZeroIntermediateField3 →
  ∀ G G', Lift G G' → Pred13.Struct52 G → StructImpStruct G → Arithmetic2.V.NSFintypeDecidableEq2.NSAndJumpOne.FieldNumberFieldFintypeImpFinset G →
    Arithmetic2.V.NSFintypeDecidableEq2.NSAndJumpOne.StructFinImp G'

end ExplicitBounds2.NSAlgOfSize.NSAndJumpOne
