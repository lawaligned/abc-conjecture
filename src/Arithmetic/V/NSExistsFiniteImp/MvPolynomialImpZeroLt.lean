import Arithmetic.V.NSExistsFiniteImp.PrimeImpPadicNormLePadicNorm
import Arithmetic.V.EffectiveForm.LiftPow
import Arithmetic.ExplicitBounds.NSFieldCharZero.FieldNumberFieldExists

section

noncomputable section
namespace Arithmetic2.V.NSExistsFiniteImp2.NSCommRingFintype
open NumberField MvPolynomial TrivSqZeroExt Arithmetic2.V.EffectiveForm
open Fintype (card)

def fn273 {d : ℕ} {A : Type} [CommRing A] (z : Fin d → A) (i : Fin d) : A :=
  (∏ a, (Polynomial.X - Polynomial.C (z a))).coeff i

def fn12 {d : ℕ} {A : Type} [CommRing A] (z β : Fin d → A) (i : Fin d) : A :=
  (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (z a))).coeff i

def aux44 {ι A : Type} [CommRing A] (y v : ι → A) (i : ι) : DualNumber A := inl (y i) + inr (v i)

structure Struct8 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (B : ℕ) (θ : ℝ) : Prop where
  pos : 0 < θ
  le_one : θ ≤ 1
  sum : ∀ (ι : Type) (s : Finset ι) (a : ι → F) (x : ℝ), s.card ≤ B → 0 ≤ x → (∀ i ∈ s, w (a i) ≤ x) →
    θ * w (∑ i ∈ s, a i) ≤ x
  nat : ∀ n : ℕ, 0 < n → n ≤ B → θ ≤ w n

def ZeroLtImpStructToAbsoluteValue : Prop := ∀ B : ℕ, 0 < B → Struct8 (NormedField.toAbsoluteValue ℂ) B (1 / B) ∧
  ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ), IsNonarchimedean w → Struct8 w B (w B.factorial)

def FinImpMvPolynomialOptionBounded2 : Prop := ∀ (g d : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Option τ) ℤ), Bounded2 g H →
  ∃ R : MvPolynomial τ ℤ, Bounded2 ((2 * (d + g) + 1) ^ 2) R ∧ ∀ (A : Type) [CommRing A] (z : Fin d → A) (y : τ → A),
    y ∘ u = fn273 z → aeval y R = ∏ a, aeval (fun o : Option τ => o.elim (z a) y) H

def CommRingFintypeImp : Prop := ∀ (A : Type) [CommRing A],
  (∀ (ι : Type) [Fintype ι] (y v : ι → A) (f : MvPolynomial ι ℤ),
    aeval (aux44 y v) f = inl (aeval y f) + inr (fn164 y v f)) ∧
  ∀ (d : ℕ) (z β : Fin d → A), fn273 (aux44 z β) = aux44 (fn273 z) (fn12 z β)

def FieldFintypeDecidableEq : Prop := ∀ (F S σ : Type) [Field F] [Fintype S] [DecidableEq S] [Fintype σ] (w : AbsoluteValue F ℝ)
  (B : ℕ) (θ Λ : ℝ) (a b : S → σ → F) (T : σ → F) (M : S → ℝ) (s₀ : S), Struct8 w B θ → card σ ^ card S ≤ B → 0 ≤ Λ →
  (∀ s, 0 ≤ M s) → (∀ α, w ((∏ s, ∑ p, C (aux44 (a s) (b s) p) * X p).coeff α).snd ≤
    Λ * w ((∏ s, ∑ p, C (aux44 (a s) (b s) p) * X p).coeff α).fst) →
  (∀ s p, w (a s p * T p) ≤ M s) → ∑ p, a s₀ p * T p = 0 →
    θ ^ 2 * (w (∑ p, b s₀ p * T p) * ∏ s ∈ Finset.univ.erase s₀, w (∑ p, a s p * T p)) ≤ Λ * ∏ s, M s

def FieldAbsoluteValueFin : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (B d : ℕ) (θ : ℝ) (z : Fin d → F)
  (s : Fin d → Fin d), Struct8 w B θ → d.factorial + 2 ≤ B → Function.Injective z → s ≠ id →
    ∃ a b, θ ^ (d.factorial + 3) ≤ w ((z a - z b)⁻¹ * (z (s a) - z (s b) - (z a - z b)))

def FieldFintypeAbsoluteValue : Prop := ∀ (F S P : Type) [Field F] [Fintype S] [Fintype P] (w : AbsoluteValue F ℝ) (B : ℕ) (θ : ℝ)
  (c : S → P → F), Struct8 w B θ → card S + 2 ≤ B →
    ∃ t : P → ℕ, (∀ p, t p ≤ card S ^ 2) ∧ ∀ s p, θ ^ (3 * card S) * w (c s p) ≤ w (∑ r, t r * c s r)

def FieldAbsoluteValueFinImpIsNonarchimedean : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (d : ℕ) (q : ℝ) (z β : Fin d → F),
  IsNonarchimedean w → 1 < q → (∀ n : ℕ, 0 < n → n ≤ d → w n = 1) → (∀ a, w (z a) ≤ 1) →
  (∀ i, w (fn12 z β i) ≤ 1) → (∀ a b, w (β a - β b) ≤ q * w (z a - z b)) → ∀ a, w (β a) < q

def PolynomialFinImp : Prop := ∀ (d : ℕ) (P : Polynomial ℚ) (v : Fin d → ℚ), P.Separable → ∃ R : Polynomial ℚ,
  ∀ (F : Type) [Field F] [CharZero F] (z : Fin d → F),
    P.map (algebraMap ℚ F) = ∏ a, (Polynomial.X - Polynomial.C (z a)) →
      (fn12 z fun a => Polynomial.aeval (z a) R) = fun i => (v i : F)

def IsIntegralImpMinpoly : Prop := ∀ (x : ℂ) (d : ℕ), IsIntegral ℚ x → (minpoly ℚ x).natDegree = d →
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : F →+* ℂ) (z : Fin d → F), Function.Injective z ∧
    (minpoly ℚ x).map (algebraMap ℚ F) = ∏ a, (Polynomial.X - Polynomial.C (z a))

variable (G : ℕ → ℕ)

def FinImpMvPolynomialFinAdd : Prop := ∀ (g d k : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Fin k ⊕ τ) ℤ), d + k ≤ g →
  Bounded2 g H → ∃ R : MvPolynomial τ ℤ, Bounded2 (G g) R ∧ ∀ (A : Type) [CommRing A] (z : Fin d → A) (y : τ → A),
    y ∘ u = fn273 z → aeval y R = ∏ s : Fin k → Fin d, aeval (Sum.elim (z ∘ s) y) H

def FintypeImpMvPolynomialFinAdd : Prop := ∀ (g d : ℕ) (σ : Type) [Fintype σ] (x : σ → MvPolynomial (Fin d) ℤ), d + card σ ≤ g →
  (∀ p, Bounded2 g (x p)) → ∃ f : (σ →₀ ℕ) → MvPolynomial (Fin d) ℤ, (∀ α, Bounded2 (G g) (f α)) ∧
    ∀ (A : Type) [CommRing A] (z : Fin d → A) (α : σ →₀ ℕ),
      aeval (fn273 z) (f α) = (∏ s : Fin d → Fin d, ∑ p, C (aeval (z ∘ s) (x p)) * X p).coeff α

def FieldAbsoluteValueFinImpMvPolynomial : Prop := ∀ (g d : ℕ) (F : Type) [Field F] (w : AbsoluteValue F ℝ) (θ Λ : ℝ) (z β : Fin d → F)
  (x : MvPolynomial (Fin d) ℤ) (r : F), d ≤ g → Bounded2 g x → Struct8 w (G g) θ → Function.Injective z → 0 ≤ Λ →
  (∀ f, Bounded2 (G g) f → w (fn164 (fn273 z) (fn12 z β) f) ≤ Λ * w (aeval (fn273 z) f)) →
    w (r * aeval z x) ≤ 1 → θ ^ G g * w (r * fn164 z β x) ≤ Λ

def FieldNumberFieldRingHom : Prop := ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (z : Fin d → F)
  (R : Polynomial ℚ) (e v : Fin d → ℚ) (a : Fin d), d ≤ g → Function.Injective z → (∀ b, IsIntegral ℤ (z b)) →
  ExplicitBounds2.NSFieldNumberField.PrimeImpNot m (τ (z a)) → (fn273 z = fun i => (e i : F)) →
  ((fn12 z fun b => Polynomial.aeval (z b) R) = fun i => (v i : F)) →
  (∀ f, Bounded2 (G g) f → PrimeImpPadicNormLePadicNorm (m * (G g).factorial) e v f) →
    IsIntegral ℤ (((G g).factorial : F) * Polynomial.aeval (z a) R)

def MvPolynomialImpFinImp : Prop := MvPolynomialLeImp → FinImpMvPolynomialOptionBounded2
def MvPolynomialImpFinImpImpAndJump : Prop := MvPolynomialLeImp → FinImpMvPolynomialOptionBounded2 → ∀ G G', AndJumpPow 1 G G' → FinImpMvPolynomialFinAdd G'
def MvPolynomialImpLift : Prop := MvPolynomialLeImp → ∀ G G', Lift G G' → FinImpMvPolynomialFinAdd G → FintypeImpMvPolynomialFinAdd G'
def MvPolynomialImpCommRingImpFieldFintype : Prop := MvPolynomialLeImp → CommRingFintypeImp → FieldFintypeDecidableEq → FieldAbsoluteValueFin → FieldFintypeAbsoluteValue → ∀ G G', Lift G G' →
  FintypeImpMvPolynomialFinAdd G → FieldAbsoluteValueFinImpMvPolynomial G'
def MvPolynomialImpFieldNumber : Prop := MvPolynomialLeImp → ExplicitBounds2.NSFieldCharZero2.LabelledNetwork.FieldNumberFieldExists → ExplicitBounds2.NSFieldNumberField.FieldNumberFieldRingHomImpPrime → ZeroLtImpStructToAbsoluteValue → FieldAbsoluteValueFinImpIsNonarchimedean →
  ∀ G G', Lift G G' → FieldAbsoluteValueFinImpMvPolynomial G → FieldNumberFieldRingHom G'
def MvPolynomialImpZeroLt : Prop := MvPolynomialLeImp → ZeroLtImpStructToAbsoluteValue → PolynomialFinImp → IsIntegralImpMinpoly → ∀ G G', Lift G G' →
  FieldAbsoluteValueFinImpMvPolynomial G → FieldNumberFieldRingHom G → FinAddOne5 G'

structure Struct68 : Prop where
  struct2 : ZeroLtImpStructToAbsoluteValue
  roots : MvPolynomialImpFinImp
  dual : CommRingFintypeImp
  product : FieldFintypeDecidableEq
  separation : FieldAbsoluteValueFin
  vector : FieldFintypeAbsoluteValue
  strict : FieldAbsoluteValueFinImpIsNonarchimedean
  fn12 : PolynomialFinImp
  split : IsIntegralImpMinpoly
  maps : MvPolynomialImpFinImpImpAndJump
  mvPolynomial2 : MvPolynomialImpLift
  speed : MvPolynomialImpCommRingImpFieldFintype
  integral : MvPolynomialImpFieldNumber
  field120 : MvPolynomialImpZeroLt

end Arithmetic2.V.NSExistsFiniteImp2.NSCommRingFintype
