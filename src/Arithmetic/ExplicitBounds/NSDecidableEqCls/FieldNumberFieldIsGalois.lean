import Arithmetic.ExplicitBounds.NSEq.LiesOver

noncomputable section

namespace ExplicitBounds2.NSDecidableEqCls

open NumberField

def FieldNumberFieldIsGalois4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : NSEq.heightOneSpectrumSectionVariable L) (q : ℕ)
    (y : L), NSEq.LiesOver2 w q → (∀ h, NSEq.ValuationLeOne w h → h y = y) →
    ∃ n : ℤ, NSEq.divDefValuationLe w q y = n

def FieldNumberFieldLiesOver2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : NSEq.heightOneSpectrumSectionVariable L) (q : ℕ) (v : ℤ) (y y' : L),
    NSEq.LiesOver2 w q → v ≠ 0 → y * y' = 1 →
    IsIntegral ℤ ((v : L) * y) → IsIntegral ℤ ((v : L) * y') →
    |NSEq.divDefValuationLe w q y| ≤ padicValInt q v

def FieldNumberFieldLiesOver2ImpNe : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : NSEq.heightOneSpectrumSectionVariable L) (q : ℕ),
    NSEq.LiesOver2 w q →
    (∀ a : ℚ, a ≠ 0 → NSEq.divDefValuationLe w q (a : L) = padicValRat q a) ∧
    (∀ y y' : L, y ≠ 0 → y' ≠ 0 →
      NSEq.divDefValuationLe w q (y * y') =
        NSEq.divDefValuationLe w q y + NSEq.divDefValuationLe w q y') ∧
    ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ NSEq.divDefValuationLe w q y) ∧
      (w.valuation L y = 1 ↔ NSEq.divDefValuationLe w q y = 0)

def LamZeroLt : Prop :=
  ∀ (a lam n : ℝ) (W : ℕ), 0 < W → |a| ≤ n → n < W * lam →
    ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ a - e * lam ∧ a - e * lam < lam

def DecidableEqClsPrimes : Prop :=
  ∀ (φ : Type) [DecidableEq φ] (v : ℤ) (cls : Nat.Primes → φ) (f3 : Nat.Primes → ℕ), v ≠ 0 →
    (∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → f3 q ≤ 2 * padicValInt q v) →
    ∃ (Ps : Finset Nat.Primes) (u : φ → ℕ), (∀ q, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
      ∑ q ∈ Ps, (padicValInt q v : ℝ) * Real.log (q : ℕ) = Arithmetic2.logPlus v ∧
      (∀ f, 0 < u f ∧ Real.log (u f) ≤ 2 * Arithmetic2.logPlus v) ∧ ∀ q ∈ Ps, padicValNat q (u (cls q)) = f3 q

def FinsetPrimesNe : Prop :=
  ∀ (v E : ℤ) (A δ : ℕ) (Ps : Finset Nat.Primes), v ≠ 0 → E ≠ 0 → 0 < A →
    (∀ q ∈ Ps, A < padicValInt q v ∨ ((q : ℕ) : ℤ) ∣ E ∨ (q : ℕ) ≤ δ) →
    ∑ q ∈ Ps, Real.log (q : ℕ) ≤ Arithmetic2.logPlus v / A + Arithmetic2.logPlus E + δ ^ 2

end ExplicitBounds2.NSDecidableEqCls
