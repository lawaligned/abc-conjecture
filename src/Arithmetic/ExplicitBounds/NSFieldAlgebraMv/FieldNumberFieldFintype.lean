import Arithmetic.ExplicitBounds.Zero.FieldNumberFieldField

section

noncomputable section
namespace ExplicitBounds2.NS393.NSFieldAlgebraMv
open Arithmetic2 MvPolynomial NumberField _root_.AbcStatement2 Arithmetic2.V Arithmetic2.V.EffectiveForm NS393.Zero4
  ExplicitBounds2.MvPolynomialFinPolynomial
open Fintype (card)

def FieldCharImpField : Prop := NSAlgOfSize.NSAndJumpOne.FieldCharZeroFieldCharZeroFintype →
    ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  Not_memAevalEq (Finset.univ.map e) (fun i => NSAlgOfSize.NSAndJumpOne.subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : Arithmetic2.V.Def K F),
        NSAlgOfSize.MemNeZeroImpInv z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      Not_memAevalEq (Finset.univ.map e)
          (fun i => NSAlgOfSize.NSAndJumpOne.subst (algebraMap F K ∘ c) (ρ i)) x' ∧
          AlgebraicIndependent F (x' ∘ e)

def FieldNumberFieldFintype2 : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ]
    (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), Bounded2 g q → NSAlgOfSize.NSAndJumpOne.subst c q ≠
      0 →
    aeval t (NSAlgOfSize.NSAndJumpOne.subst c q) = 0 → ExistsMvPolynomialNeZeroAnd g ((g + 1) * (1 + ∑ k, ht (c
        k))) t

def FieldCharZeroField2 (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F]
    [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K)
      (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → Bounded2 g θ →
      NatDegreeLeAndBounded2Coeff g W →
  NatDegreeLeAndBounded2Coeff g B → (∀ l, NatDegreeLeAndBounded2Coeff g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) →
      (∀ l, x l ≠ 0) →
  (∀ f, Bounded2 g (num f) ∧ Bounded2 g (den f) ∧ field3 (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    field3 (algebraMap F K ∘ c) x (den f) ≠ 0) →
  field8 (algebraMap F K ∘ c) (x ∘ e) (field3 (algebraMap F K ∘ c) x θ) W = 0 →
  ExplicitBounds2.MvPolynomialFinPolynomial.DegreeLtDegree (algebraMap F K ∘ c) (x ∘ e) (field3 (algebraMap F K ∘ c) x θ) W
      →
  field8 (algebraMap F K ∘ c) (x ∘ e) (field3 (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, field8 (algebraMap F K ∘ c) (x ∘ e) (field3 (algebraMap F K ∘ c) x θ) B
      * x l =
    field8 (algebraMap F K ∘ c) (x ∘ e) (field3 (algebraMap F K ∘ c) x θ) (A l))
        →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym
        : Ψ → Φ),
      AndAnd (G^[4] g) 𝓜 (ExplicitBounds2.MvPolynomialFinPolynomial.kerAevalMvPolynomial c) ∧ 𝓜.W = W ∧
      NSAlgAlgEq.IsUnitFieldAnd 𝓜 (algebraMap F K ∘ c) (x ∘ e) (field3 (algebraMap F K
          ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
        MemAevalEq (ExplicitBounds2.MvPolynomialFinPolynomial.kerAevalMvPolynomial c) c'' → NSAlgAlgEq.IsUnitFieldAnd 𝓜 c''
            T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (field3 c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * field3 c'' (v' ∘ co) (den f) = field3 c'' (v' ∘ co) (num
                f)) ∧
          ∀ h, field3 (algebraMap F K ∘ c) x h = 0 → field3 c'' (v' ∘ co) h = 0

def FieldCharImpCommRing : Prop := ExplicitBounds2.MvPolynomialFinPolynomial.FieldCharZeroIntermediateFieldImpMem → ExplicitBounds2.MvPolynomialFinPolynomial.CommRingMvPolynomialPolynomial → ∀ a
    G, MonotoneAndAddPow a G →
    FieldImpPolynomial G → FieldCharZeroField2 G

end ExplicitBounds2.NS393.NSFieldAlgebraMv
