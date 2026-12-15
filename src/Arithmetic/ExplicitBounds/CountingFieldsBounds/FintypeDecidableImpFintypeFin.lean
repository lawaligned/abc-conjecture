import Arithmetic.V.NSExistsFiniteImp.PrimeImpPadicNormLePadicNorm
import Arithmetic.ExplicitBounds.NSAddLePow.PowMulAddFactorialPow

section

noncomputable section
namespace ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2 MvPolynomial Height _root_.AbcStatement2 Arithmetic2.V.EffectiveForm
open Fintype (card)

def DivAevalNe {ι Φ : Type} [Fintype ι] {s : ℕ} (ξ : Φ → MvPolynomial ι ℤ) (y : ι → ℚ)
    (v : Fin s → ι → ℚ) (V : ℝ) :
    Prop := InfinitePlaceImpFin (fun i : {i // aeval y (ξ i) ≠ 0} => aeval y (ξ i))
  (fun i a => fn164 y (v a) (ξ i) / aeval y (ξ i)) V

def ExistsLeAnd (m E : ℕ) (J : ℝ) {k : ℕ} (t : Fin k → ℚ) : Prop :=
  ∃ X : ℕ, 2 ≤ X ∧ m * Real.log X ≤ J ∧ NSEq.ExistsMvPolynomialFin X E t

def ExistsNeAnd {ι Φ κ : Type} [Fintype ι] (ξ : Φ → MvPolynomial ι ℤ) (y : ι → ℚ) (M ρ : ℕ)
    (of_exists10 : (ι → ℚ) → κ) :
    Prop := ∃ v v', v ≠ v' ∧ of_exists10 v = of_exists10 v' ∧ ∀ i, PrimeImpPadicNormLePadicNorm M y (v - v') (ξ i) ∧
        (aeval y (ξ i) ≠ 0 →
  |fn164 y v (ξ i)| ≤ ρ * |aeval y (ξ i)| ∧ |fn164 y v' (ξ i)| ≤ ρ * |aeval y (ξ i)|)

def FintypeDecidableEqFinset : Prop := ∀ (X b k : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ)
  (y : ι → ℚ) (t : Fin k ↪ ι) (H : MvPolynomial ι ℤ), 2 ≤ X → Not_memAevalEq T ρ y → H ≠ 0 → H.vars ⊆ T →
      NSEq.Pred11 X b H →
  aeval y H = 0 → NSEq.ExistsMvPolynomialFin X b (y ∘ t) ∨ ∃ j ∈ T, j ∉ Set.range t ∧
    ∃ R, NSEq.Pred11 X ((b + 1) ^ 2) R ∧ Not_memAevalEq (T.erase j) (Function.update ρ j R) y

def FintypeFinImpMvPolynomialImp : Prop := ∀ (X b c s : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (e : Fin s ↪ ι)
  (ρ : ι → MvPolynomial ι ℤ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ), 2 ≤ X →
      (∀ i, NSEq.Pred11 X b (ρ i)) →
  Not_memAevalEq (Finset.univ.map e) ρ y → (∀ i, Bounded2 c (ξ i)) → (∀ a, y (e a) ≠ 0) →
    ∃ (v : Fin s → ι → ℚ) (r : ℕ) (ρ' : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)
        (x : Fin s ⊕ Fin r → ℚ)
      (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) (f : {i // aeval y (ξ i) ≠ 0} → Fin s ⊕ Fin r),
          LinearIndependent ℚ v ∧
      0 < r ∧ s + r ≤ card ι + card Φ + 1 ∧
          (∀ i, NSEq.Pred11 X (2 * (b + c) + 2) (ρ' i) ∧ aeval x (ρ' i) = 0) ∧
      aeval x (NS393.Zero4.eqGt ρ') ≠ 0 ∧ (∀ l, x l ≠ 0) ∧
          NS393.NSAddLePow.OneZero ρ' x V ∧
          (∀ a, x (.inl a) = y (e a)) ∧
      (∀ i, x (f i) = aeval y (ξ i) ∧ ∀ a, V a (f i) = fn164 y (v a) (ξ i)) ∧
      ∀ l, ∃ P : MvPolynomial ι ℤ, Bounded2 (c + 2) P ∧ x l = aeval y P

def FintypeImpMatrixFinNe : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (f : Φ → ℚ) (V : Matrix (Fin s) Φ ℚ)
  (W : ℝ), (∀ i, f i ≠ 0) → (¬ InfinitePlaceImpFin f (fun i a => V a i / f i) W) →
      NS393.NSAddLePow.ExistsFinsetPrimes f V (W - s ^ 2)

def FintypeImpMvPolynomial3 : Prop := ∀ (c : ℕ) (ι : Type) [Fintype ι] (y : ι → ℚ) (P : MvPolynomial ι ℤ)
  (h : ℝ), Bounded2 c P → (∀ l, logHeight₁ (y l) ≤ h) → logHeight₁ (aeval y P) ≤ c * (card ι * h + 1)

def powMulAdd (A L : ℕ) : ℕ := NS393.NSAddLePow.powMulAddOnePow (2 ^ (4 * A + 4)) 1 (L + 2)

def FintypeFinImp : Prop := ∀ (A L m X s : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (e : Fin s ↪ ι)
  (ρ : ι → MvPolynomial ι ℤ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (J : ℝ), card ι + card Φ ≤ A →
      A ≤ L → 0 < s →
  2 ≤ X → (∀ i, NSEq.Pred11 X (2 ^ 2 ^ L) (ρ i)) → Not_memAevalEq (Finset.univ.map e) ρ y →
      (∀ i, Bounded2 (2 ^ A) (ξ i)) →
  (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) → ((m + 2) ^ 2 ^ 2 ^ powMulAdd A L : ℕ) * Real.log X ≤ J →
    (∃ v : Fin s → ι → ℚ, LinearIndependent ℚ v ∧ DivAevalNe ξ y v (2 * J)) ∨
        NSEq.ExistsMvPolynomialNeZeroAnd (2 ^ 2 ^ powMulAdd A L) m J (y ∘ e)

def tower2MulAdd (A : ℕ) : ℕ := tower2 3 (100 * (A + 1) ^ 2)

def FintypeImpMvPolynomialFinCard : Prop := ∀ (A m k : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (y : ι → ℚ)
    (ξ : Φ → MvPolynomial ι ℤ)
  (t : Fin k ↪ ι) (J : ℝ), card ι + card Φ ≤ A → 0 < k → (∀ i, Bounded2 (2 ^ A) (ξ i)) →
  (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) → ((m + 2) ^ tower2MulAdd A : ℕ) ≤ J →
    ExistsLeAnd m (tower2MulAdd A) J (y ∘ t) ∨ ∃ (s : ℕ) (v : Fin s → ι → ℚ), k ≤ s ∧
        LinearIndependent ℚ v ∧ DivAevalNe ξ y v (2 * J)

def FintypeImpMvPolynomialFinImp : Prop := ∀ (A m k M ρ C : ℕ) (ι Φ : Type) [Fintype ι] [Fintype Φ] (y : ι → ℚ)
  (ξ : Φ → MvPolynomial ι ℤ) (t : Fin k ↪ ι) (J : ℝ) (of_exists10 : (ι → ℚ) → Fin C), card ι + card Φ ≤
      A → 0 < k → 0 < M →
  (∀ i, Bounded2 (2 ^ A) (ξ i)) → (∀ l, logHeight₁ (y l) ≤ 2 ^ A * J) →
      ((m + 2) ^ tower2MulAdd (3 * A + 2) : ℕ) ≤ J →
  4 * ((A + 1) * ρ) ≤ Real.exp (J / 2) →
    C * (4 * ((A + 1) * ρ) + 1) * M * Real.exp (2 * J) < ρ ^ k →
        ExistsLeAnd m (tower2MulAdd (3 * A + 2)) J (y ∘ t) ∨ ExistsNeAnd ξ y M ((A + 1) * ρ) of_exists10

def FinsetZeroLt : Prop := ∀ (a k E : ℕ) (J : ℝ) (T : Finset ℚ), 0 < a →
  (4 * a * (E + 2) ^ (k + 1) : ℕ) ≤ J → Real.exp (J / a) ≤ T.card → ∃ t : Fin k → ℚ,
      (∀ j, t j ∈ T) ∧ ¬ ExistsLeAnd (4 * a * (E + 2) ^ (k + 1)) E J t

def ExistsFiniteImpFintypeImp : Prop := NSFieldCharZero2.NSExistsFiniteImp.ExistsFinitePlaceEquiv → FintypeImpMatrixFinNe
def FintypeFinImpFintypeImp : Prop := FintypeFinImpMvPolynomialImp → FintypeImpMatrixFinNe → NS393.NSAddLePow.FintypeDecidableEqImpMatrixLe → FintypeImpMvPolynomial3
    → NS393.NSAddLePow.ZeroLtImpLePow → FintypeFinImp
def FintypeDecidableImpFintypeFin : Prop := FintypeDecidableEqFinset → FintypeFinImp → FintypeImpMvPolynomialFinCard
def MvPolynomialImpFintypeImp : Prop := MvPolynomialLeImp → FintypeImpFinImpFin → FintypeImpMvPolynomialFinCard → FintypeImpMvPolynomialFinImp

end ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
