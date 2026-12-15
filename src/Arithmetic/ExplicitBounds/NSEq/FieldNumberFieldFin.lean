import Arithmetic.ExplicitBounds.NSEq.MvPolynomialFinAbbrev

section

noncomputable section
namespace ExplicitBounds2.NSEq
open MvPolynomial IntermediateField
structure AndMinpolyNatDegree (X b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) where
  Θ : integralClosureMvPolynomialAlgebraicClosure s
  hΘ : RingHomOneLe X b Θ ∧ (minpoly (mvPolynomialFinAbbrev s) Θ).natDegree ≤ b
  χ : integralClosureMvPolynomialAlgebraicClosure s →+* ℂ
  hχ : ∀ i, χ (algebraMapMvPolynomialDef (MvPolynomial.X i)) = t i
  g₀ : ℤ
  hg : g₀ ≠ 0 ∧ g₀.natAbs ≤ X ^ b
  y : Fin d → integralClosureMvPolynomialAlgebraicClosure s
  hy : ∀ i, (y i : algebraicClosureFractionRingAbbrev s) ∈ (fractionRingMvPolynomialAbbrev s)⟮(Θ : algebraicClosureFractionRingAbbrev s)⟯ ∧ RingHomOneLe X b (y i) ∧ χ (y i) = g₀ * c i
  ζ : integralClosureMvPolynomialAlgebraicClosure s
  hζ : (ζ : algebraicClosureFractionRingAbbrev s) ∈ (fractionRingMvPolynomialAbbrev s)⟮(Θ : algebraicClosureFractionRingAbbrev s)⟯ ∧ ζ ^ d.factorial = 1 ∧
    IsPrimitiveRoot (χ ζ) d.factorial
  coords : ∀ j, ∃ P : MvPolynomial (Fin d) ℤ,
    aeval (fun i => (y i : algebraicClosureFractionRingAbbrev s) / g₀) P = ((algebraMapMvPolynomialDef (MvPolynomial.X j) : integralClosureMvPolynomialAlgebraicClosure s) : algebraicClosureFractionRingAbbrev s)

def FieldNumberField (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S : Struct43 X b s r (coeff2 d x₀))
    (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)), Module.finrank ℚ F = d → s + r = d → 0 < d → 2 ≤ X → d ≤ b →
    Nonempty (AndMinpolyNatDegree X (G b) s d S.fn150 fun i => σ i x₀)

structure ImpPolynomialSmall (X b : ℕ) {s : ℕ} {Φ : Type} (Θ : integralClosureMvPolynomialAlgebraicClosure s)
    (f : Φ → (fractionRingMvPolynomialAbbrev s)⟮(Θ : algebraicClosureFractionRingAbbrev s)⟯) where
  dl : mvPolynomialFinAbbrev s
  δ : mvPolynomialFinAbbrev s
  el : Φ → Polynomial (mvPolynomialFinAbbrev s)
  small : Pred11 X b dl ∧ Pred11 X b δ ∧ NatDegreeLeAndPredCoeff X b (minpoly (mvPolynomialFinAbbrev s) Θ) ∧
    ∀ φ, NatDegreeLeAndPredCoeff X b (el φ) ∧ NatDegreeLeAndPredCoeff X b (minpoly (mvPolynomialFinAbbrev s) (Polynomial.aeval Θ (el φ)))
  ne : δ ≠ 0 ∧ dl ∣ δ
  rel : ∀ φ, ((algebraMapMvPolynomialDef dl : integralClosureMvPolynomialAlgebraicClosure s) : algebraicClosureFractionRingAbbrev s) * (f φ : algebraicClosureFractionRingAbbrev s) =
    (Polynomial.aeval Θ (el φ) : integralClosureMvPolynomialAlgebraicClosure s)
  A : Type
  [ring : CommRing A]
  ι : A →+* (fractionRingMvPolynomialAbbrev s)⟮(Θ : algebraicClosureFractionRingAbbrev s)⟯
  inj : Function.Injective ι
  T : Fin s → A
  x : Φ → A
  lift : (∀ i, ι (T i) = algebraMapDefRingHom _ i) ∧ ∀ φ, ι (x φ) = f φ
  spec : ∀ (S : Type) [CommRing S] (T' : Fin s → S) (field60 : S) (v : Φ → S), IsUnit (aeval T' dl) →
    (minpoly (mvPolynomialFinAbbrev s) Θ).eval₂ (aeval T').toRingHom field60 = 0 →
    (∀ φ, aeval T' dl * v φ = (el φ).eval₂ (aeval T').toRingHom field60) →
    IsUnit ((minpoly (mvPolynomialFinAbbrev s) Θ).derivative.eval₂ (aeval T').toRingHom field60) ∧
    (∀ φ, (minpoly (mvPolynomialFinAbbrev s) (Polynomial.aeval Θ (el φ))).eval₂ (aeval T').toRingHom
      ((el φ).eval₂ (aeval T').toRingHom field60) = 0) ∧
    ∃ ρ : A →+* S, (∀ i, ρ (T i) = T' i) ∧ ∀ φ, ρ (x φ) = v φ
  sep : ∀ χ : integralClosureMvPolynomialAlgebraicClosure s →+* ℂ, χ (algebraMapMvPolynomialDef δ) ≠ 0 → ∀ φ,
    ((minpoly (mvPolynomialFinAbbrev s) (Polynomial.aeval Θ (el φ))).map (χ.comp algebraMapMvPolynomialDef)).Separable ∧
    ∀ c, ((minpoly (mvPolynomialFinAbbrev s) (Polynomial.aeval Θ (el φ))).map (χ.comp algebraMapMvPolynomialDef)).IsRoot c →
      ∃ ϑ, ((minpoly (mvPolynomialFinAbbrev s) Θ).map (χ.comp algebraMapMvPolynomialDef)).IsRoot ϑ ∧ c = (el φ).eval₂ (χ.comp algebraMapMvPolynomialDef) ϑ

def elimDefFieldNumber {s : ℕ} {K : intermediateFieldFractionRingAbbrev s} {boolCubeImpFinAdd : Type} (v : boolCubeImpFinAdd → K) (β : Fin s → Option boolCubeImpFinAdd)
    (i : Fin s) : K :=
  (β i).elim (algebraMapDefRingHom K i) v

def FieldNumberFieldFin : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ))
      (x : F), Module.finrank ℚ F = d →
    ((Algebra.lmul ℚ F x).charpoly).map (algebraMap ℚ ℂ) = ∏ i, (Polynomial.X - Polynomial.C
    (σ i x))

def FieldNumberImpExistsImp : Prop := FieldNumberFieldFin → ExistsImpMonotone FieldNumberFieldStructFinrankEq

def MvPolynomialImpLeImp : Prop :=
  MvPolynomialLeImpPredImp → LeImpRingHomImpLe → FinImpExistsRingHomEq → PolynomialLeImp → PolynomialRingHomFin → PolynomialRingHomMonic → LeImpRingHom →
      FiniteDimensionalMemLe →
    ExistsImpMonotone FinImpStructAddOne

end ExplicitBounds2.NSEq
