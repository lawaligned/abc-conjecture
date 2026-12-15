import Arithmetic.ExplicitBounds.NSAddLePow.ExistsFinImpMvPolynomialFin
import Arithmetic.AbcStatement.Tower
import Arithmetic.ExplicitBounds.NSEq.NonemptyStructAddOne
import Arithmetic.ExplicitBounds.NSEq.MulAddOneTheoremField

section

open scoped BigOperators
noncomputable section

def AbcStatement2.SharpInequalityAtOneDiv : Prop := ∀ d n : ℕ,
  SharpInequalityAt d (1 / (n + 1)) (tower2 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

namespace ExplicitBounds2.NS393.NSAddLePow
open MvPolynomial NumberField

def fn80 {X b s r d : ℕ} {a : Fin d → ℚ} (S : NSEq.Struct43 X b s r a) (i : Fin r) : ℚ :=
  S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l

def FinImpStruct2 : Prop := ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : NSEq.Struct43 X b s r a), 2 ≤ X →
    r ≤ b →
  ∃ S' : NSEq.Struct43 X ((b + 2) ^ 3) s r a, S'.fn150 = S.fn150 ∧
    ∀ i, (S'.eqn i).derivative.eval₂ (aeval S'.fn150).toRingHom (fn80 S' i) ≠ 0

def FieldPolynomialPowerSeries : Prop := ∀ (L : Type) [Field L] (G : Polynomial (PowerSeries L)) (y : L),
  (G.map PowerSeries.constantCoeff).eval y = 0 →
    (G.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 → ∃ η : PowerSeries L, G.eval η = 0 ∧
        PowerSeries.constantCoeff η = y

def FinImpPolynomial : Prop := ∀ (X b s r : ℕ) (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
  (P : MvPolynomial (Fin s ⊕ Fin r) ℤ), 2 ≤ X → (∀ i, (G i).Monic ∧ NSEq.NatDegreeLeAndPredCoeff X b (G i)) →
    NSEq.Pred11 X b P → ∃ R : Polynomial (MvPolynomial (Fin s) ℤ), R.Monic ∧
      NSEq.NatDegreeLeAndPredCoeff X ((b + 2) ^ 16 ^ (r + 1)) R ∧ ∀ (A : Type) [CommRing A] (t : Fin s → A)
        (y : Fin r → A), (∀ i, (G i).eval₂ (aeval t).toRingHom (y i) = 0) →
            R.eval₂ (aeval t).toRingHom (aeval (Sum.elim t y) P) = 0

def FieldNumberFieldMvPolynomialFinFinrank : Prop := ∀ (X b e d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (P : MvPolynomial (Fin d) ℤ), Module.finrank ℚ F = d → 2 ≤ X → P.totalDegree ≤ e →
    ExplicitBounds2.sumMemSupportCoeffNatAbs P ≤ X ^ b → Height.logHeight₁ (aeval (NSEq.coeff2 d x₀) P) ≤
        e * d ^ 2 * (AbcStatement2.ht x₀ + 1) + b * Real.log X

def FintypeDecidableEqImpMatrixLe : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] (f : ι → ι') (x : ι' → ℚ)
  (V : Matrix σ ι' ℚ) (G G' : ℝ), G' ≤ G → ExistsFinsetPrimes (x ∘ f) (V.submatrix id f) G →
      ExistsFinsetPrimes x V G'

def rightInlAdd {X b s r d : ℕ} {a : Fin d → ℚ} (S : NSEq.Struct43 X b s r a) (w : Fin s → Fin r
    → ℚ)
    (c : Fin s) (l : Fin d) : ℚ :=
  S.right l (.inl c) + ∑ i, S.right l (.inr i) * (w c i / S.scale)

def EqnEval₂Aeval {X b s r d : ℕ} {a : Fin d → ℚ} (S : NSEq.Struct43 X b s r a) (w : Fin s → Fin r → ℚ) :
    Prop :=
  ∀ i, (S.eqn i).derivative.eval₂ (aeval S.fn150).toRingHom (fn80 S i) ≠ 0 ∧ ∀ c,
    (S.eqn i).derivative.eval₂ (aeval S.fn150).toRingHom (fn80 S i) * w c i +
      (S.eqn i).sum (fun k P => aeval S.fn150 (pderiv c P) * fn80 S i ^ k) = 0

def FinImpStruct : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : NSEq.Struct43 X b s r a)
    (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → EqnEval₂Aeval S w →
    (∀ i, NSEq.Pred11 2 c (ξ i)) → NSEq.ExistsMvPolynomialFin X ((4 * (c + 1) * (b + 1)) ^ 16 ^ (d +
        1)) S.fn150 ∨
        ImpExistsFin ξ a (Matrix.of (rightInlAdd S w))

def FinImpStructFinImp : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : NSEq.Struct43 X b s r a)
    (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → EqnEval₂Aeval S w →
      (∀ i, NSEq.Pred11 2 c (ξ i)) →
  (∀ i, S.fn150 i ≠ 0) → ∃ (r' : ℕ) (ρ : Fin r' → MvPolynomial (Fin s ⊕ Fin r') ℤ)
      (x : Fin s ⊕ Fin r' → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r') ℚ) (f : {i // aeval a (ξ i) ≠ 0} → Fin s ⊕ Fin r'),
        0 < r' ∧ s + r' ≤ d + N + 1 ∧
    (∀ i, NSEq.Pred11 X (4 * (c + 1) * (b + 1)) (ρ i) ∧ aeval x (ρ i) = 0) ∧
        aeval x (NS393.Zero4.eqGt ρ) ≠ 0 ∧ (∀ l, x l ≠ 0) ∧
    OneZero ρ x V ∧ (∀ i, x (.inl i) = S.fn150 i) ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l,
        aeval a (pderiv l (ξ i)) * rightInlAdd S w j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ ExplicitBounds2.sumMemSupportCoeffNatAbs P ≤ X ^ (c + 3 * b + 1) ∧
        x l = aeval a P

def powMulAddFactorialPow (d n L : ℕ) : ℕ := powMulAddOnePow (addFactorialPow d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3))

def Pred28 : Prop := ∀ (d n L m X s r : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (S : NSEq.Struct43 X (2 ^ 2 ^ L) s r (NSEq.coeff2 d x₀)), Module.finrank ℚ F = d → x₀ ≠
      0 → x₀ ≠ 1 → s + r =
      d → 0 < s → 2 ≤ X →
  d + n + 2 ≤ L → AbcStatement2.ht x₀ / (n + 2) ≤
      AbcStatement2.ht x₀ - AbcStatement2.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d →
  ((m + 2) ^ 2 ^ 2 ^ powMulAddFactorialPow d n L : ℕ) * Real.log X ≤ AbcStatement2.ht x₀ →
  NSEq.ExistsMvPolynomialNeZeroAnd (2 ^ 2 ^ powMulAddFactorialPow d n L) m (AbcStatement2.ht x₀) S.fn150

def FieldPolynomialImpFinImp : Prop := FieldPolynomialPowerSeries → FinImpPolynomial → FinImpStruct
def FinImpImpFinImp : Prop := FinImpStruct2 → FinImpStruct → FinImpStructFinImp → FieldNumberFieldMvPolynomialFinFinrank → FintypeDecidableEqImpMatrixLe → ExistsFinImpMvPolynomialFin →
    ZeroLtImpLePow → Pred28

def absZeroEqGtMulAdd (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => NSEq.mulAddOneTheoremField (2 ^ 2 ^ L)
  | s + 1, L => (4 * absZeroEqGtMulAdd d n s (powMulAddFactorialPow d n L + 6) + 2) ^ 2 ^ 2 ^ powMulAddFactorialPow d n L

def fn285 (d n : ℕ) : ℕ := absZeroEqGtMulAdd d n d (d + n + 2)

def FinImpMulAddImp : Prop := NSEq.FinImpStructAddOne NSEq.FinImpStructAddOne.mulAddMulAddAddMul →
    NSEq.FieldNumberFieldFinrank30 NSEq.mulAddOneTheoremField →
  NSEq.FinImpStructLeImp → Pred28 → ∀ d n : ℕ, AbcStatement2.SharpInequalityAt d (1 / (n + 1)) (fn285 d n)

def LeTower2Add : Prop := ∀ d n : ℕ,
  fn285 d n ≤ AbcStatement2.tower2 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end ExplicitBounds2.NS393.NSAddLePow
