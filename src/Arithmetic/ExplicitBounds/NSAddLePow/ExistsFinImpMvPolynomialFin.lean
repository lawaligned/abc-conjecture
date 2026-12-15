import Arithmetic.ExplicitBounds.Zero.VarTEqGt
import Arithmetic.ExplicitBounds.NSEq.MaxZeroAdd

section

open scoped BigOperators
noncomputable section
namespace ExplicitBounds2.NS393.NSAddLePow
open MvPolynomial NumberField

def ExistsZeroLe {ι : Type} (q : ℕ) (x v : ι → ℚ) : Prop :=
  ∃ c : ℚ, 0 ≤ padicValRat q (q * c) ∧ ∀ l, 0 ≤ padicValRat q (v l / x l - c * padicValRat q (x l))

def ExistsFinsetPrimes {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → ℚ) (V : Matrix σ ι ℚ)
    (G : ℝ) : Prop :=
  ∃ (S : Finset Nat.Primes) (o : Nat.Primes → ℝ) (o' : ℝ), (∀ q ∉ S, o q = 0) ∧
    G ≤ ∑ q ∈ S, o q * Real.log (q : ℕ) + o' ∧ ∀ C : Matrix σ σ ℚ, C.det ≠ 0 →
      (∀ q : Nat.Primes, (∀ a, ExistsZeroLe q x ((C * V) a)) → o q ≤ padicValRat q C.det) ∧
      ((∀ a l, |(C * V) a l / x l| ≤ 1) → o' ≤ -Real.log |(C.det : ℝ)|)

def OneZero {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ) (x : Fin s ⊕ Fin r → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) : Prop :=
  (∀ a b, V a (.inl b) = if a = b then 1 else 0) ∧ ∀ a i, ∑ l, aeval x (pderiv l (ρ i)) * V a l = 0

def FinImpMvPolynomial (K k g κ m T : ℕ) : Prop :=
  ∀ (s r X : ℕ) (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ) (x : Fin s ⊕ Fin r → ℚ)
      (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ)
    (J : ℝ), 0 < s → 0 < r → s + r ≤ K → 2 ≤ X → (∀ i, NSEq.Pred11 X g (ρ i) ∧ aeval x (ρ i) =
        0) →
    aeval x (NS393.Zero4.eqGt ρ) ≠ 0 → (∀ l, x l ≠ 0) → OneZero ρ x V →
        T * Real.log X ≤ J →
    ∑ l, Height.logHeight₁ (x l) ≤ K * J → ExistsFinsetPrimes x V (J / k) → NSEq.ExistsMvPolynomialNeZeroAnd κ m
        J fun i => x (.inl i)

def powMulAddOnePow (K k L : ℕ) : ℕ := 10 ^ 12 * (K + 1) ^ 3 * k * (L + 1)

def ZeroLtImpLePow : Prop := ∀ K k L m : ℕ, 0 < k → k ≤ 2 ^ L →
  FinImpMvPolynomial K k (2 ^ 2 ^ L) (2 ^ 2 ^ powMulAddOnePow K k L) m ((m + 2) ^ 2 ^ 2 ^ powMulAddOnePow K k L)

def ImpExistsFin {σ ι : Type} [Fintype σ] {d : ℕ} (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → ℚ)
    (v : Matrix σ (Fin d) ℚ) :
    Prop :=
  ∀ c : σ → ℚ, ∃ γ : Fin d → PowerSeries ℚ, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, aeval a (ξ i) = 0 → aeval γ (ξ i) = 0

def addFactorialPow (d : ℕ) : ℕ := (d + 3).factorial ^ 6

def ExistsFinImpMvPolynomialFin : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ addFactorialPow d ∧
  (∀ i, NSEq.Pred11 2 (addFactorialPow d) (ξ i)) ∧ ∀ (F : Type) [Field F] [NumberField F] (x₀ : F) (s
      : ℕ)
    (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
        LinearIndependent ℚ v.row →
    ImpExistsFin ξ (NSEq.coeff2 d x₀) v →
    ExistsFinsetPrimes
        (fun i : {i // aeval (NSEq.coeff2 d x₀) (ξ i) ≠ 0} =>
            aeval (NSEq.coeff2 d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, aeval (NSEq.coeff2 d x₀) (pderiv l (ξ i)) * v b l)
      (s * (AbcStatement2.ht x₀ - AbcStatement2.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) - addFactorialPow d)

end ExplicitBounds2.NS393.NSAddLePow
