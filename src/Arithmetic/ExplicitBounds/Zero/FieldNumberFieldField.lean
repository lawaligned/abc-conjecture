import Arithmetic.ExplicitBounds.Zero.PredImpLeImpImpFintypeMv
import Arithmetic.ExplicitBounds.NSAddCardAdd.FieldNumberFieldFintypeImpPolynomial
import Arithmetic.ExplicitBounds.NSAlgOfSize.LiftImpFieldNumberImpFieldNumber

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V MvPolynomial NumberField _root_.AbcStatement2 Arithmetic2.V.EffectiveForm
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def FieldFintypeImp : Prop := ∀ (g : ℕ) (κ π μ ι : Type) [Field κ] [Fintype ι] (p : π → κ)
  (A : μ → ι → MvPolynomial π ℤ), card ι ≤ g → (∀ m l, Bounded2 g (A m l)) →
    (∃ y : ι → κ, y ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * y l = 0) → ∃ y : ι → MvPolynomial π ℤ,
      (∀ l, Bounded2 (G g) (y l)) ∧ (∃ l, aeval p (y l) ≠ 0) ∧ ∀ m, ∑ l,
          aeval p (A m l) * aeval p (y l) = 0

def FieldCharZeroAlgebra : Prop := ∀ (g : ℕ) (κ K π ι : Type) [Field κ] [Field K] [CharZero K]
    [Algebra κ K] [Fintype ι]
  (p : π → κ) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ)
  (x : ι → K),
  card ι ≤ 2 * a → (∀ i, Bounded2 g (ρ i)) → Bounded2 g h → Not_memAevalEq T
      (fun i => NSAlgOfSize.NSAndJumpOne.subst p (ρ i)) x →
    ∃ P : MvPolynomial (π ⊕ Option T) ℤ, Bounded2 (G g) P ∧ NSAlgOfSize.NSAndJumpOne.subst p P ≠ 0 ∧
      aeval (fun o : Option T => o.elim (aeval x (NSAlgOfSize.NSAndJumpOne.subst p h)) fun t => x t)
          (NSAlgOfSize.NSAndJumpOne.subst p P) = 0

def FieldNumberFieldFintypeMvPolynomialCard : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  (P W : MvPolynomial ι F) (h : ℝ), card ι ≤ 2 * a + 1 → P ≠ 0 → P.totalDegree ≤ g →
    (∀ α, ht (P.coeff α) ≤ h) → W ∣ P → (∃ α, W.coeff α = 1) → ∀ α, ht (W.coeff α) ≤ G g * (1 + h)

def CompEqAnd {γ γ' F : Type} [Fintype γ'] [Field F] [NumberField F] (c : γ → F) (c' : γ' → F)
    (j : γ → γ') (e : ℕ)
    (h : ℝ) : Prop := c' ∘ j = c ∧ card γ' ≤ e ∧ ∀ k, ht (c' k) ≤ h

def FieldNumberFieldField : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [NumberField F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
      card γ ≤ g →
  (∀ i, Bounded2 g (ρ i)) → Not_memAevalEq (Finset.univ.map e)
      (fun i => NSAlgOfSize.NSAndJumpOne.subst c (ρ i)) x →
    AlgebraicIndependent F (x ∘ e) → ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (j : γ → γ')
        (θ : MvPolynomial (γ' ⊕ ι) ℤ)
      (W B : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ))
      (A : ι → Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ)),
      CompEqAnd c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧ Bounded2 (G g) θ ∧ NatDegreeLeAndBounded2Coeff (G g) W ∧
          NatDegreeLeAndBounded2Coeff (G g) B ∧
      (∀ l, NatDegreeLeAndBounded2Coeff (G g) (A l)) ∧ W.Monic ∧
      let c'' := algebraMap F K ∘ c'
      let ϑ := field3 c'' x θ
      field8 c'' (x ∘ e) ϑ W = 0 ∧ ExplicitBounds2.MvPolynomialFinPolynomial.DegreeLtDegree c'' (x ∘ e) ϑ W ∧
          field8 c'' (x ∘ e) ϑ B ≠ 0 ∧
        ∀ l, field8 c'' (x ∘ e) ϑ B * x l = field8 c'' (x ∘ e) ϑ (A l)

def FieldImpPolynomial : Prop := ∀ (g : ℕ) (K γ ι : Type) [Field K] (c : γ → K) (t : ι → K) (ϑ : K)
  (W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic → NatDegreeLeAndBounded2Coeff g W → NatDegreeLeAndBounded2Coeff g b →
      field8 c t ϑ W = 0 →
  ExplicitBounds2.MvPolynomialFinPolynomial.DegreeLtDegree c t ϑ W → field8 c t ϑ b ≠ 0 →
    ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (b' : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), Bounded2 (G g) q ∧
        NatDegreeLeAndBounded2Coeff (G g) b' ∧ field3 c t q ≠ 0 ∧ field3 c t q =
            field8 c t ϑ b' * field8 c t ϑ b

def FieldNumberFieldFintype : Prop := ∀ (g s : ℕ) (F γ ι Ψ : Type) [Field F] [NumberField F] [Fintype γ]
    [Fintype ι] [Fintype Ψ]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ)
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  0 < s → card ι ≤ a → card γ + card Ψ ≤ g → (∀ i, Bounded2 g (ρ i)) →
  Not_memAevalEq (Finset.univ.map e) (fun i => NSAlgOfSize.NSAndJumpOne.subst c (ρ i)) x → (∀ l, x l ≠ 0) →
  (∀ f, Bounded2 g (num f) ∧ Bounded2 g (den f) ∧ field3 c x (num f) ≠ 0 ∧ field3 c x
      (den f) ≠ 0) →
    ExistsMvPolynomialNeZeroAnd (G g) (G g * (1 + ∑ k, ht (c k))) (x ∘ e) ∨
    ∃ (γ' Φ : Type) (_ : Fintype γ') (_ : Fintype Φ) (𝓜 : NSEq.MvPolynomialFinPolynomial γ' s Φ Unit) (c' : γ'
        → F)
        (j : γ → γ') (ϑ : F)
      (v : Φ → F) (co : ι → Φ) (sym : Ψ → Φ), CompEqAnd c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧
      AndAnd (G g) 𝓜 (ExplicitBounds2.MvPolynomialFinPolynomial.kerAevalMvPolynomial c') ∧ NSAlgAlgEq.IsUnitFieldAnd 𝓜 c' (x ∘ e) ϑ v
          ∧ v ∘ co = x ∧
      (∀ f, ht (v f) ≤ G g * (1 + ∑ k, ht (c k) + ∑ l, ht (x l))) ∧
      ∀ (S : Type) [CommRing S] (c'' : γ' → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
        MemAevalEq (ExplicitBounds2.MvPolynomialFinPolynomial.kerAevalMvPolynomial c') c'' → NSAlgAlgEq.IsUnitFieldAnd 𝓜 c''
            T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (field3 (c'' ∘ j) (v' ∘ co) (den f)) ∧
            v' (sym f) * field3 (c'' ∘ j) (v' ∘ co) (den f) = field3 (c'' ∘ j) (v' ∘
                co) (num f)) ∧
          ∀ h, Bounded2 g h → field3 c x h = 0 → field3 (c'' ∘ j) (v' ∘ co) h = 0

def PredImpFieldFintype : Prop := ∀ a G G', Pred28 a G G' → FieldFintypeImp G → FieldCharZeroAlgebra a G'
def PredImpFieldNumberImpFieldNumber : Prop := ∀ a G G', Pred28 a G G' → Arithmetic2.V.EffectiveForm.Lang.FieldNumberFieldFintypeImpPolynomial G →
    Arithmetic2.V.EffectiveForm.FieldNumberFieldFintypeImpQuotOfSize G →
    FieldNumberFieldFintypeMvPolynomialCard a G'
def PredImpFieldNumberImpFieldChar : Prop := ∀ a G G', Pred28 a G G' → Arithmetic2.V.EffectiveForm.FieldNumberFieldFintypeImpQuotOfSize G →
    FieldCharZeroAlgebra a G →
    FieldNumberFieldFintypeMvPolynomialCard a G → FieldNumberFieldField a G'
def FieldCharImpFieldCharImpCommRing : Prop := NSAlgOfSize.NSAndJumpOne.FieldCharZeroFieldCharZeroFintype → ExplicitBounds2.MvPolynomialFinPolynomial.FieldCharZeroIntermediateFieldImpMem →
    ExplicitBounds2.MvPolynomialFinPolynomial.CommRingMvPolynomialPolynomial → ∀ a G G',
  Pred28 a G G' → Arithmetic2.V.EffectiveForm.FieldNumberFieldFintypeImpQuotOfSize G → FieldCharZeroAlgebra a G → FieldNumberFieldField a G →
      FieldImpPolynomial G →
      FieldNumberFieldFintype a G'

end ExplicitBounds2.NS393.Zero4
