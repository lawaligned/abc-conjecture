import Arithmetic.V.NSExistsFiniteImp.ExistsFiniteImpFamEq
import Arithmetic.ExplicitBounds.NSAddCardAdd.FieldNumberFieldFintypeImpPolynomial

section

noncomputable section
namespace Arithmetic2.V.NSExistsFiniteImp2
open AbcStatement2 MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

def fn164 {σ R : Type} [Fintype σ] [CommRing R] (e v : σ → R) (f : MvPolynomial σ ℤ) : R :=
  ∑ i, v i * aeval e (pderiv i f)

def PrimeImpPadicNormLePadicNorm {σ : Type} [Fintype σ] (M : ℕ) (e v : σ → ℚ) (f : MvPolynomial σ ℤ) : Prop := ∀ q : ℕ, q.Prime →
  padicNorm q (fn164 e v f) ≤ padicNorm q (aeval e f) * if q ∣ M ∨ padicNorm q (aeval e f) = 1 then 1 else q

def ImpBounded2Imp {σ : Type} [Fintype σ] (g M : ℕ) (e : σ → ℚ) : Prop := ∀ v : σ → ℚ,
  (∀ f, Bounded2 g f → g * |fn164 e v f| ≤ |aeval e f| ∧ PrimeImpPadicNormLePadicNorm M e v f) → v = 0

variable (G : ℕ → ℕ)

def FinAddOne5 : Prop := ∀ (g n m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (z : Fin (n + 1) → ℂ), n ≤ g → ExplicitBounds2.NSFieldNumberField.IntegralIsIntegralZero m π z →
  ImpBounded2Imp (G g) (m * (G g).factorial) fun i : Fin (minpoly ℚ (z 0)).natDegree => (minpoly ℚ (z 0)).coeff i

def FinAddOne4 : Prop := ∀ (n m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (L : ℝ) (z : Fin (n + 1) → ℂ), 0 ≤ L →
  ExplicitBounds2.NSFieldNumberField.IntegralIsIntegralZero m π z → ‖z‖ ≤ Real.exp L → (minpoly ℚ (z 0)).natDegree ≤ n + 1 ∧
    ∀ i, ∃ a : ℤ, (minpoly ℚ (z 0)).coeff i = a ∧ |(a : ℝ)| ≤ Real.exp ((n + 1) * (L + 1))

end Arithmetic2.V.NSExistsFiniteImp2
