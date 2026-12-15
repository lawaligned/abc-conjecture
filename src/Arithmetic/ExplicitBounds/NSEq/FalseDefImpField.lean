import Arithmetic.ExplicitBounds.NSEq.MaxZeroAdd
import Arithmetic.ExplicitBounds.NSDecidableEqCls.FieldNumberFieldIsGalois

section

noncomputable section
namespace ExplicitBounds2.NSEq
open NumberField IsDedekindDomain

def FieldNumberFieldIsGaloisLiesOver2Imp : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : heightOneSpectrumSectionVariable L) (q : ℕ),
    LiesOver2 w q → Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ, ValuationLeAndValuationLe w γ

def FieldNumberFieldIsGalois3 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
    (σ : F →ₐ[ℚ] L) (w : heightOneSpectrumSectionVariable L) (P : heightOneSpectrumSectionVariable F) (q : ℕ) (γ : L ≃ₐ[ℚ] L), LiesOver2 w q →
        ValuationLeAndValuationLe w γ →
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (σ y) < 1) →
    ∀ y : F, (γ ^ (subLogValuation P (q : F)).toNat) (σ y) = σ y

def ImpFieldNumberField2 : Prop :=
  NSDecidableEqCls.FieldNumberFieldIsGalois4 →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d s : ℕ} (ζ : L) (x : Fin d → L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (w : heightOneSpectrumSectionVariable L) (q : ℕ) (γ : L ≃ₐ[ℚ] L)
      (π : Equiv.Perm (Fin d)) (e : Fin d → ℕ),
      Pred5 ζ x g → LiesOver2 w q → d < q → ValuationLeAndValuationLe w γ → EqAndEq ζ x γ π →
      (∀ i, 0 < e i ∧ (γ ^ e i) (x i) = x i) → (Matrix.of fun a => g (A a)).det ≠ 0 →
      ∃ H : Fin s → PermFinCoord d, (∀ a, (H a).perm = π ∧ (H a).Eq14) ∧ eqGt ζ x g H ≠ 0 ∧
        ∑ a, (maxZeroAdd (divDefValuationLe w q) (x (A a)) -
            if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then
              1 - 1 / (e (A a) : ℝ)
            else 1)
          ≤ divDefValuationLe w q (Matrix.of
              fun a => g (A a)).det - divDefValuationLe w q (eqGt ζ x g H) -
            classicalValuationEqOneZero ζ x w H

def FieldNumberFieldFin2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
    (A : Fin s → Fin d) (field15 : AbsoluteValue L ℝ),
    (∀ i, x i ≠ 0 ∧ x i ≠ 1) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → PermFinCoord d, (∀ a, (H a).perm = 1 ∧ (H a).Eq14) ∧ eqGt ζ x g H ≠ 0 ∧
      ∑ a, maxZeroAdd (fun y => -Real.log (field15 y)) (x (A a)) -
          s * (Real.log 2 - Real.log (field15 ((d.factorial : ℕ) : L)))
        ≤ -Real.log (field15 (Matrix.of fun a => g (A a)).det) + Real.log (field15 (eqGt ζ x g H))

def sumPrimesSum {L : Type} [Field L] [NumberField L] (w : Nat.Primes → heightOneSpectrumSectionVariable L) (τ : L →+* ℂ)
    (φ : ℝ → ℝ) (y : L) : ℝ :=
  ((∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, φ (divDefValuationLe (w q) q (g y)) * Real.log q) +
    ∑ᶠ g : L ≃ₐ[ℚ] L, φ (-Real.log ‖τ (g y)‖)) / Nat.card (L ≃ₐ[ℚ] L)

def FieldNumberFieldIsGaloisPrimesImp : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : Nat.Primes → heightOneSpectrumSectionVariable L)
    (τ : L →+* ℂ) (y : L), (∀ q : Nat.Primes, LiesOver2 (w q) q) → y ≠ 0 → sumPrimesSum w τ id y = 0

def FieldNumberFieldIsGalois2 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
    (σ : F →ₐ[ℚ] L) (w : heightOneSpectrumSectionVariable L) (q : ℕ) (P : heightOneSpectrumSectionVariable F), LiesOver2 w q →
    ((q : 𝓞 F) ∈ P.asIdeal) →
    (Nat.card {g : L ≃ₐ[ℚ] L // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} : ℝ) *
        Module.finrank ℚ F * Real.log q =
      Nat.card (L ≃ₐ[ℚ] L) * (subLogValuation P (q : F) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)

def ImpFieldNumberFieldIsGaloisField : Prop :=
  FieldNumberFieldIsGalois2 →
    ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
      (σ : F →ₐ[ℚ] L) (w : Nat.Primes → heightOneSpectrumSectionVariable L) (τ : L →+* ℂ) (x : F),
      (∀ q : Nat.Primes, LiesOver2 (w q) q) → x ≠ 0 →
      AbcStatement2.ht x ≤ sumPrimesSum w τ (fun v => max v 0) (σ x)

def ImpFieldNumberField : Prop :=
  FieldNumberFieldIsGalois2 →
    ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
      (σ : F →ₐ[ℚ] L) (w : Nat.Primes → heightOneSpectrumSectionVariable L) (x : F)
      (P : Nat.Primes → (L ≃ₐ[ℚ] L) → heightOneSpectrumSectionVariable F) (S : Finset Nat.Primes),
      (∀ q : Nat.Primes, LiesOver2 (w q) q) → x ≠ 0 → x ≠ 1 →
      (∀ q g y, (P q g).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1) →
      (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L,
          (if (P q g).valuation F x = 1 ∧ (P q g).valuation F (x - 1) = 1 then
            1 - 1 / (subLogValuation (P q g) ((q : ℕ) : F) : ℝ)
          else 1) * Real.log q) / Nat.card (L ≃ₐ[ℚ] L) ≤
        AbcStatement2.logarithmicRadical x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F

def FieldNumberImpFieldNumberImpFieldNumber : Prop :=
  FieldNumberFieldIsGaloisLiesOver2Imp → NSDecidableEqCls.FieldNumberFieldIsGalois4 → FieldNumberFieldIsGalois3 → ImpFieldNumberField2 → FieldNumberFieldFin2 →
    FieldNumberFieldIsGaloisPrimesImp → FieldNumberFieldIsGalois2 → ImpFieldNumberFieldIsGaloisField → ImpFieldNumberField → FieldNumberFieldIsGaloisFieldNumberField

def falseDefImpField {d : ℕ} (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
    (k : Fin d.factorial) : PermFinCoord d :=
  ⟨π, u, i, k, false⟩

def ImpFieldNumberFieldIsGaloisFin : Prop :=
  NSDecidableEqCls.FieldNumberFieldIsGalois4 →
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d : ℕ} (ζ : L) (x : Fin d → L)
      (w : heightOneSpectrumSectionVariable L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
      (k : Fin d.factorial) (e : ℕ),
      IsPrimitiveRoot ζ d.factorial → EqAndEq ζ x γ π →
      ζ ^ (k : ℕ) * γ ((falseDefImpField π u i k).eqEq16 ζ x) = (falseDefImpField π u i k).eqEq16 ζ x ∧
      (LiesOver2 w q → d < q → ValuationLeAndValuationLe w γ → (k : ℕ) ≠ 0 → 0 < e →
        (∀ j, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i)) →
        (∀ j, w.valuation L (eqGtEqGtOne u (x ((π ^ j) i))) ≤ 1) →
        (falseDefImpField π u i k).eqEq16 ζ x ≠ 0 →
        1 / (e : ℝ) ≤ divDefValuationLe w q ((falseDefImpField π u i k).eqEq16 ζ x))

end ExplicitBounds2.NSEq
