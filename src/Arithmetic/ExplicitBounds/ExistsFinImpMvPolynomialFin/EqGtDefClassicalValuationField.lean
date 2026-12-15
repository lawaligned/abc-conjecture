import Arithmetic.ExplicitBounds.NSAddLePow.SumEvalPderiv
import Arithmetic.ExplicitBounds.NSEq.FalseDefImpField

section

noncomputable section
namespace ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
open Polynomial NumberField IsDedekindDomain NS393.NSAddLePow

def eqGtDefClassicalValuationField {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ} (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) : Matrix (Fin s) (Fin s) L :=
  Matrix.of fun a a' => ψ a' (NSAddLePow.fn75 x₀ (u a))

def classicalValuationEq {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ)
    (x₀ : F) : ℝ := by
  classical exact if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
              1 then 1 - 1 / (NSEq.subLogValuation P (q : F) : ℝ) else 1

def FieldNumberFieldFinImpSmul : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (x₀ : F) (c : ℚ)
  (u u' : Fin d → ℚ), NSAddLePow.fn75 x₀ (c • u + u') = (c : F) * NSAddLePow.fn75 x₀ u + NSAddLePow.fn75 x₀ u'

def FieldNumberFieldField5 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ)
    (x₀ : F)
  (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ),
  (eqGtDefClassicalValuationField x₀ ψ (C * v)).det = (C.det : L) * (eqGtDefClassicalValuationField x₀ ψ v).det

def FieldNumberFieldHeightOneSpectrum : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (q s : ℕ)
  (N : Matrix (Fin s) (Fin s) L) (β : Fin s → ℝ) (ℓ : Fin s → Fin s → ℝ), NSEq.LiesOver2 w q →
      (∀ a a', 0 ≤ ℓ a a') →
  (∀ a a', N a a' ≠ 0 → β a' - ℓ a a' ≤ NSEq.divDefValuationLe w q (N a a')) → N.det ≠ 0 →
    ∑ a', β a' - ∑ a, ∑ a', ℓ a a' ≤ NSEq.divDefValuationLe w q N.det

def MatrixFinImpZeroLe : Prop := ∀ (s : ℕ) (N : Matrix (Fin s) (Fin s) ℂ) (K : ℝ) (m : Fin s → ℝ), 0 ≤ K →
  (∀ a a', ‖N a a'‖ ≤ K * m a') → ‖N.det‖ ≤ s.factorial * K ^ s * ∏ a', m a'

def FieldNumberFieldFieldNumberFieldAlgHom : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (ψ : F →ₐ[ℚ] L)
  (w : HeightOneSpectrum (𝓞 L)) (q d : ℕ) (x₀ : F) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ),
  Module.finrank ℚ F = d → NSEq.LiesOver2 w q → x₀ ≠ 0 → x₀ ≠ 1 → CoeffZeroEq (NSEq.coeff2 d
      x₀) u γ →
      NSAddLePow.fn75 x₀ u ≠ 0 →
  let 𝒮 := addSubOne (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, padicNorm q (sumEvalPderiv (NSEq.coeff2 d x₀) u f) ≤ 1) →
    NSEq.maxZeroAdd (NSEq.divDefValuationLe w q) (ψ x₀) - d * (padicValNat q d.factorial +
        Real.logb q (4 * d * 4 ^ d)) ≤
      NSEq.divDefValuationLe w q (ψ (NSAddLePow.fn75 x₀ u)) ∧
    (d < q → NSEq.maxZeroAdd (NSEq.divDefValuationLe w q) (ψ x₀) ≤ NSEq.divDefValuationLe
        w q (ψ (NSAddLePow.fn75 x₀ u))) ∧
    (d < q → ∀ ρ : ℚ, padicNorm q ρ ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.eval (NSEq.coeff2 d x₀) f ≠
        0 →
      padicNorm q (sumEvalPderiv (NSEq.coeff2 d x₀) u f - ρ * padicValRat q
      (MvPolynomial.eval (NSEq.coeff2 d x₀) f)) < 1) → w.valuation L (ψ x₀) = 1 → ∀ P :
        HeightOneSpectrum (𝓞 F), (∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) →
            1 / (NSEq.subLogValuation P (q : F) : ℝ) ≤ NSEq.divDefValuationLe w q (ψ (NSAddLePow.fn75
                x₀ u)))

def FinrankEqAnd {F ι : Type} [Field F] [NumberField F] (d s e : ℕ) (x₀ : F)
    (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ)
    (V : Matrix (Fin s) ι ℚ) : Prop :=
  Module.finrank ℚ F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent ℚ v.row ∧
  (∀ c : Fin s → ℚ, ∃ γ, CoeffZeroEq (NSEq.coeff2 d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ addSubOne (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
    MvPolynomial.eval (NSEq.coeff2 d x₀) f ≠ 0 → ∃ l, x l =
      (d.factorial : ℚ) ^ e * MvPolynomial.eval (NSEq.coeff2 d x₀) f ∧ ∀ b, V b l / x l =
          sumEvalPderiv (NSEq.coeff2 d x₀) (v b) f

def FieldNumberFieldFieldNumberFieldMatrix : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (P : Fin s → HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (q : ℕ)
  (C : Matrix (Fin s) (Fin s) ℚ),
  FinrankEqAnd d s e x₀ v x V → NSEq.LiesOver2 w q → d < q →
      (∀ a' y, (P a').valuation F y < 1 ↔ w.valuation L (ψ a' y) < 1) →
  (eqGtDefClassicalValuationField x₀ ψ v).det ≠ 0 → C.det ≠ 0 → (∀ a, ExistsZeroLe q x ((C * V) a)) →
    ∑ a', (NSEq.maxZeroAdd (NSEq.divDefValuationLe w q) (ψ a' x₀) - classicalValuationEq (P a') q x₀) ≤
        NSEq.divDefValuationLe w q (eqGtDefClassicalValuationField x₀ ψ (C * v)).det

def FieldNumberFieldField3 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) (C : Matrix (Fin s) (Fin s) ℚ),
  FinrankEqAnd d s e x₀ v x V → NSEq.LiesOver2 w q → (eqGtDefClassicalValuationField x₀ ψ v).det ≠ 0 → C.det ≠ 0 →
    (∀ a, ExistsZeroLe q x ((C * V) a)) → ∑ a', NSEq.maxZeroAdd (NSEq.divDefValuationLe w q) (ψ
        a' x₀) - s *
      (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) ≤
          NSEq.divDefValuationLe w q (eqGtDefClassicalValuationField x₀ ψ (C * v)).det

def FieldNumberFieldField2 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (τ : L →+* ℂ)
  (C : Matrix (Fin s) (Fin s) ℚ), FinrankEqAnd d s e x₀ v x V → (eqGtDefClassicalValuationField x₀ ψ v).det ≠ 0 →
      C.det ≠ 0 →
  (∀ a l, |(C * V) a l / x l| ≤ 1) →
    ∑ a', NSEq.maxZeroAdd (fun y => -Real.log ‖τ y‖) (ψ a' x₀) -
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      -Real.log ‖τ (eqGtDefClassicalValuationField x₀ ψ (C * v)).det‖

def FieldNumberFieldIsGalois : Prop := ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F]
    [NumberField F]
  (σ : F →ₐ[ℚ] L) (w : Nat.Primes → HeightOneSpectrum (𝓞 L)) (τ : L →+* ℂ) (x : F)
  (S : Finset Nat.Primes),
  (∀ q : Nat.Primes, NSEq.LiesOver2 (w q) q) → x ≠ 0 → x ≠ 1 →
  (∀ q ∉ S, ∀ g : L ≃ₐ[ℚ] L, (w q).valuation L (g (σ x)) = 1 ∧
    (w q).valuation L (1 - g (σ x)) = 1) → AbcStatement2.ht x - Real.log 2 ≤
      ((∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, NSEq.maxZeroAdd (NSEq.divDefValuationLe (w q) q) (g (σ
          x)) * Real.log (q : ℕ)) +
        ∑ᶠ g : L ≃ₐ[ℚ] L, NSEq.maxZeroAdd
            (fun y => -Real.log ‖τ y‖) (g (σ x))) / Nat.card (L ≃ₐ[ℚ] L)

def FieldNumberFieldFinrank10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L), Nonempty (Fin d ≃ (F →ₐ[ℚ] L))

def FieldNumberImpFieldNumber4 : Prop := FieldNumberFieldFinrank10 → FieldNumberFieldFieldCharZeroFin → FieldNumberFieldField5 → FieldNumberFieldFieldNumberFieldMatrix → FieldNumberFieldField3 →
  FieldNumberFieldField2 → FieldNumberFieldIsGalois → NSEq.FieldNumberFieldIsGaloisPrimesImp → NSEq.FieldNumberFieldIsGalois2 → NSEq.ImpFieldNumberField →
      FieldNumberFieldMatrix

def ImpMatrixImpFieldNumber : Prop := ImpMatrixFin → FieldNumberFieldFinImpSmul → FieldNumberFieldField5 → FieldNumberFieldFieldNumberFieldAlgHom → FieldNumberFieldHeightOneSpectrum → FieldNumberFieldFieldNumberFieldMatrix
def FieldNumberImpFieldNumber3 : Prop := FieldNumberFieldFinImpSmul → FieldNumberFieldField5 → FieldNumberFieldFieldNumberFieldAlgHom → FieldNumberFieldHeightOneSpectrum → FieldNumberFieldField3
def FieldNumberImpFieldNumberImpMatrixFin : Prop := FieldNumberFieldField5 → FieldNumberFieldAbsoluteValueFinImp → MatrixFinImpZeroLe → FieldNumberFieldField2
def FieldNumberImpFieldNumber2 : Prop := FieldNumberFieldAbsoluteValueFinImp → FieldNumberFieldFieldNumberFieldAlgHom
def FieldNumberImpFieldNumberImpImpField : Prop := NSEq.FieldNumberFieldIsGaloisPrimesImp → NSEq.FieldNumberFieldIsGalois2 → NSEq.ImpFieldNumberFieldIsGaloisField → FieldNumberFieldIsGalois
def FieldNumberImpFieldNumberStructureLinearMul : Prop := FieldNumberFieldFinImpSmul → FieldNumberFieldField5

structure LinearMulOrder : Prop where
  linear : FieldNumberFieldFinImpSmul
  mul : FieldNumberImpFieldNumberStructureLinearMul
  order : FieldNumberFieldHeightOneSpectrum
  arch : MatrixFinImpZeroLe
  place : FieldNumberImpFieldNumber2
  struct2 : ImpMatrixImpFieldNumber
  field129 : FieldNumberImpFieldNumber3
  infinity : FieldNumberImpFieldNumberImpMatrixFin
  avg : FieldNumberImpFieldNumberImpImpField
  frame : FieldNumberFieldFinrank10
  mul2 : FieldNumberImpFieldNumber4

theorem fieldNumber38 (s : LinearMulOrder) (hP : NSEq.FieldNumberFieldIsGaloisPrimesImp) (hC : NSEq.FieldNumberFieldIsGalois2) (hH :
    NSEq.ImpFieldNumberFieldIsGaloisField)
    (hR : NSEq.ImpFieldNumberField) :
    FieldNumberImpFieldNumberImpImpMatrix := fun hB hM hL =>
  have mul := s.mul s.linear
  have place := s.place hB
  s.mul2 s.frame hM mul (s.struct2 hL s.linear mul place s.order) (s.field129 s.linear mul place s.order)
      (s.infinity mul hB s.arch)
    (s.avg hP hC hH) hP hC hR

end ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
