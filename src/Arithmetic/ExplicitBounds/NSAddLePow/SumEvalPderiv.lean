import Arithmetic.ExplicitBounds.NSAddLePow.CoeffOneDiv

section

noncomputable section
namespace ExplicitBounds2.NS393.NSAddLePow
open Polynomial NumberField

def fn75 {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F) (u : Fin d → ℚ) : F :=
  let μ := rootMultiplicity x₀ ((powAddSum (NSEq.coeff2 d x₀)).map (algebraMap ℚ F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀
      (derivative (hasseDeriv μ (powAddSum (NSEq.coeff2 d x₀))))

def CoeffZeroEq {d : ℕ} (t u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ addSubOne γ, PowerSeries.coeff 0 f = 0 → f = 0

def sumEvalPderiv {d : ℕ} (t u : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) : ℚ :=
  (∑ l, MvPolynomial.eval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.eval t f

def FieldNumberFieldFieldCharZeroIsAlgClosed : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L] (d : ℕ) (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d →
  CoeffZeroEq (NSEq.coeff2 d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    powAddSum (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (fn75 x₀ u)

def FieldNumberFieldAbsoluteValueFinImp : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ) (d : ℕ)
    (x₀ : F) (u : Fin d → ℚ)
  (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
      CoeffZeroEq (NSEq.coeff2 d x₀) u γ →
  (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := addSubOne (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (sumEvalPderiv (NSEq.coeff2 d x₀) u f : F) ≤ 1) →
    w (fn75 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → (∀ z : ℚ, w z = padicNorm q z) → w (fn75 x₀ u) ≤
      min (w x₀) (w (1 - x₀)) ∧ ∀ ρ : ℚ, padicNorm q ρ ≤ 1 →
        (∀ f ∈ 𝒮, MvPolynomial.eval (NSEq.coeff2 d x₀) f ≠ 0 → padicNorm q (sumEvalPderiv
            (NSEq.coeff2 d x₀) u f - ρ * padicValRat q (MvPolynomial.eval
                (NSEq.coeff2 d x₀) f)) < 1) →
        w x₀ = 1 → w (fn75 x₀ u) < 1

def FieldNumberFieldFieldCharZeroFin : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ)
    (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d →
      LinearIndependent ℚ v.row →
  (∀ b, ∃ γ, CoeffZeroEq (NSEq.coeff2 d x₀) (v b) γ) →
    ∃ A : Fin s → Fin d, (Matrix.of fun b a => σ (A a) (fn75 x₀ (v b))).det ≠ 0

def ImpMatrixFin : Prop := ∀ (ι : Type) (s q : ℕ) (x : ι → ℚ) (V : Matrix (Fin (s + 1)) ι ℚ)
  (C : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ), q.Prime → (∀ a, ExistsZeroLe q x ((C * V) a)) →
    ∃ (C' : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ) (a₀ : Fin (s + 1)), C'.det = C.det ∧
      ExistsZeroLe q x ((C' * V) a₀) ∧ ∀ a ≠ a₀, ∀ l, 0 ≤ padicValRat q ((C' * V) a l / x l)

def FieldNumberFieldMatrix : Prop := ∀ (F ι : Type) [Field F] [NumberField F] (d s e : ℕ) (x₀ : F)
    (v : Matrix (Fin s) (Fin d) ℚ)
  (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
      LinearIndependent ℚ v.row →
  (∀ c : Fin s → ℚ, ∃ γ, CoeffZeroEq (NSEq.coeff2 d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ addSubOne (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
    MvPolynomial.eval (NSEq.coeff2 d x₀) f ≠ 0 → ∃ l, x l =
      (d.factorial : ℚ) ^ e * MvPolynomial.eval (NSEq.coeff2 d x₀) f ∧ ∀ b, V b l / x l =
      sumEvalPderiv (NSEq.coeff2 d x₀) (v b) f) →
  ExistsFinsetPrimes x V (s * (AbcStatement2.ht x₀ - AbcStatement2.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| /
      d) - addFactorialPow d)

def CommRingImpFieldCharImpFieldNumber : Prop := CommRingAlgebraCommRing → FieldCharZeroIsAlgClosedPowerSeriesMonic → FieldNumberFieldFieldCharZeroIsAlgClosed
def CommRingImpFieldNumber2 : Prop := CommRingAlgebraCommRing → FieldNumberFieldFieldCharZeroIsAlgClosed → FieldCharZeroIsAlgClosed2 → FieldCharZeroIsAlgClosed →
    FieldNumberFieldAbsoluteValueFinImp
def FieldNumberImpFieldNumberDefFieldNumber : Prop := FieldNumberFieldFieldCharZeroIsAlgClosed → FieldNumberFieldFieldCharZeroFin
def FieldNumberImpFieldNumberImpImpMatrix : Prop := FieldNumberFieldAbsoluteValueFinImp → FieldNumberFieldFieldCharZeroFin → ImpMatrixFin → FieldNumberFieldMatrix
def CommRingImpFieldNumber : Prop := CommRingAlgebraCommRing → FieldNumberFieldMatrix → ExistsFinImpMvPolynomialFin

theorem existsFin9 (h₀ : FieldPolynomialPowerSeries) (h₁ : CommRingAlgebraCommRing) (h₂ : FieldCharZeroIsAlgClosedAbsoluteValue) (h₃ : CommRingIsDomainAlgebra)
    (h₄ : FieldPolynomialImpCommRing)
    (h₅ : CommRingImpFieldChar) (h₆ : CommRingImpFieldCharImpFieldNumber) (h₇ : CommRingImpFieldNumber2) (h₈ : FieldNumberImpFieldNumberDefFieldNumber)
    (h₉ : ImpMatrixFin)
    (h₁₀ : FieldNumberImpFieldNumberImpImpMatrix) (h₁₁ : CommRingImpFieldNumber) : ExistsFinImpMvPolynomialFin :=
  have split := h₄ h₀ h₃
  have roots := h₅ h₃ split h₂
  have fieldPolynomial := h₆ h₁ split
  h₁₁ h₁ (h₁₀ (h₇ h₁ fieldPolynomial roots.1 roots.2) (h₈ fieldPolynomial) h₉)

end ExplicitBounds2.NS393.NSAddLePow
