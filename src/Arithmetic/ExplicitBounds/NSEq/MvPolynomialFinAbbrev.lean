import Arithmetic.ExplicitBounds.NSEq.MaxZeroAdd

section

noncomputable section
namespace ExplicitBounds2.NSEq
open MvPolynomial IntermediateField

abbrev mvPolynomialFinAbbrev (s : ℕ) := MvPolynomial (Fin s) ℤ

abbrev fractionRingMvPolynomialAbbrev (s : ℕ) := FractionRing (mvPolynomialFinAbbrev s)

abbrev algebraicClosureFractionRingAbbrev (s : ℕ) := AlgebraicClosure (fractionRingMvPolynomialAbbrev s)

abbrev integralClosureMvPolynomialAlgebraicClosure (s : ℕ) := integralClosure (mvPolynomialFinAbbrev s) (algebraicClosureFractionRingAbbrev s)

abbrev intermediateFieldFractionRingAbbrev (s : ℕ) := IntermediateField (fractionRingMvPolynomialAbbrev s) (algebraicClosureFractionRingAbbrev s)

abbrev algebraMapMvPolynomialDef {s : ℕ} : mvPolynomialFinAbbrev s →+* integralClosureMvPolynomialAlgebraicClosure s := algebraMap (mvPolynomialFinAbbrev s) (integralClosureMvPolynomialAlgebraicClosure s)

def algebraMapDefRingHom {s : ℕ} (K : intermediateFieldFractionRingAbbrev s) (i : Fin s) : K :=
  algebraMap (fractionRingMvPolynomialAbbrev s) K (algebraMap (mvPolynomialFinAbbrev s) (fractionRingMvPolynomialAbbrev s) (MvPolynomial.X i))

def RingHomOneLe (X b : ℕ) {s : ℕ} (y : integralClosureMvPolynomialAlgebraicClosure s) : Prop :=
  ∀ (χ : integralClosureMvPolynomialAlgebraicClosure s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (algebraMapMvPolynomialDef (MvPolynomial.X i))‖ ≤ r) →
    ‖χ y‖ ≤ (X * r) ^ b

def ExistsMemAnd (X b : ℕ) {s : ℕ} {K : intermediateFieldFractionRingAbbrev s} (f : K) : Prop :=
  ∃ y z : integralClosureMvPolynomialAlgebraicClosure s, (y : algebraicClosureFractionRingAbbrev s) ∈ K ∧ (z : algebraicClosureFractionRingAbbrev s) ∈ K ∧ RingHomOneLe X b y ∧ RingHomOneLe X b z ∧
    z ≠ 0 ∧ (f : algebraicClosureFractionRingAbbrev s) * z = y

structure FinImpDerivation {s : ℕ} (K : intermediateFieldFractionRingAbbrev s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (algebraMapDefRingHom K j) = if i = j then 1 else 0

def FinImpDerivation.eqGtDet {s : ℕ} {K : intermediateFieldFractionRingAbbrev s} (𝒟 : FinImpDerivation K) (v : Fin s → K) : K :=
  (Matrix.of fun a i => 𝒟.D i (v a)).det

def MvPolynomialLeImpPredImp : Prop :=
  ∀ (σ : Type) (X a b : ℕ) (P P' : MvPolynomial σ ℤ), 2 ≤ X →
    (Pred11 X a P → a ≤ b → Pred11 X b P) ∧ (Pred11 X b P → Pred11 X b (-P)) ∧
    (Pred11 X a P → Pred11 X b P' → Pred11 X (max a b + 1) (P + P')) ∧
    (Pred11 X a P → Pred11 X b P' → Pred11 X (a + b) (P * P')) ∧
    (∀ i, Pred11 X b P → Pred11 X (2 * b) (pderiv i P)) ∧
    ∀ (τ : Type) (Q : σ → MvPolynomial τ ℤ), Pred11 X a P → (∀ i, Pred11 X b (Q i)) →
      Pred11 X (a + a * b) (aeval Q P)

def LeImpRingHomImpLe : Prop :=
  ∀ (s X a b : ℕ) (y y' : integralClosureMvPolynomialAlgebraicClosure s), 2 ≤ X →
    (RingHomOneLe X a y → a ≤ b → RingHomOneLe X b y) ∧ (RingHomOneLe X b y → RingHomOneLe X b (-y)) ∧
    (RingHomOneLe X a y → RingHomOneLe X b y' → RingHomOneLe X (max a b + 1) (y + y')) ∧
    (RingHomOneLe X a y → RingHomOneLe X b y' → RingHomOneLe X (a + b) (y * y')) ∧
    (∀ P : mvPolynomialFinAbbrev s, Pred11 X b P → RingHomOneLe X b (algebraMapMvPolynomialDef P)) ∧
    (∀ (ι : Type) (P : MvPolynomial ι ℤ) (v : ι → integralClosureMvPolynomialAlgebraicClosure s), Pred11 X a P →
      (∀ i, RingHomOneLe X b (v i)) → RingHomOneLe X (a + a * b) (aeval v P)) ∧
    ∀ (φ : algebraicClosureFractionRingAbbrev s ≃ₐ[fractionRingMvPolynomialAbbrev s] algebraicClosureFractionRingAbbrev s) (hφ : IsIntegral (mvPolynomialFinAbbrev s) (φ y)), RingHomOneLe X b y →
      RingHomOneLe X b (⟨φ y, hφ⟩ : integralClosureMvPolynomialAlgebraicClosure s)

def FinImpExistsRingHomEq : Prop :=
  ∀ (s : ℕ) (t : Fin s → ℂ), ∃ χ : integralClosureMvPolynomialAlgebraicClosure s →+* ℂ, ∀ i, χ (algebraMapMvPolynomialDef (MvPolynomial.X i)) = t i

def PolynomialLeImp : Prop :=
  ∀ (X b s : ℕ) (q : Polynomial (integralClosureMvPolynomialAlgebraicClosure s)) (y : integralClosureMvPolynomialAlgebraicClosure s), 2 ≤ X → q.Monic →
    (∀ k, RingHomOneLe X b (q.coeff k)) → q.IsRoot y → RingHomOneLe X (b + 1) y

def PolynomialRingHomFin : Prop :=
  ∀ (s n : ℕ) (q : Polynomial (integralClosureMvPolynomialAlgebraicClosure s)) (χ : integralClosureMvPolynomialAlgebraicClosure s →+* ℂ) (c : Fin n → ℂ), q.Monic →
    q.map χ = ∏ i, (Polynomial.X - Polynomial.C (c i)) →
    ∃ y : Fin n → integralClosureMvPolynomialAlgebraicClosure s, q = ∏ i, (Polynomial.X - Polynomial.C (y i)) ∧ ∀ i, χ (y i) = c i

def PolynomialRingHomMonic : Prop :=
  ∀ (s : ℕ) (q : Polynomial (integralClosureMvPolynomialAlgebraicClosure s)) (χ : integralClosureMvPolynomialAlgebraicClosure s →+* ℂ) (c : ℂ), q.Monic → (q.map χ).IsRoot c →
    ∃ y, q.IsRoot y ∧ χ y = c

def LeImpRingHom : Prop :=
  ∀ (X b s : ℕ) (P : mvPolynomialFinAbbrev s), 2 ≤ X → RingHomOneLe X b (algebraMapMvPolynomialDef P) →
    P.totalDegree ≤ b ∧ (∀ a, (P.coeff a).natAbs ≤ X ^ b) ∧ Pred11 X (b + s * b) P

def FinImpImpLeImp : Prop := FinImpExistsRingHomEq → LeImpRingHom

def FiniteDimensionalMemLe : Prop :=
  ∀ (X b N s : ℕ) (K : intermediateFieldFractionRingAbbrev s) [FiniteDimensional (fractionRingMvPolynomialAbbrev s) K] (y : integralClosureMvPolynomialAlgebraicClosure s)
    (hy : (y : algebraicClosureFractionRingAbbrev s) ∈ K),
    2 ≤ X → Module.finrank (fractionRingMvPolynomialAbbrev s) K ≤ N → RingHomOneLe X b y →
    NatDegreeLeAndPredCoeff X ((s + 1) * (N * b + N)) (minpoly (mvPolynomialFinAbbrev s) y) ∧
    (minpoly (mvPolynomialFinAbbrev s) y).natDegree ≤ N ∧
    (∃ P : mvPolynomialFinAbbrev s, algebraMap (mvPolynomialFinAbbrev s) (fractionRingMvPolynomialAbbrev s) P = Algebra.trace (fractionRingMvPolynomialAbbrev s) K ⟨y, hy⟩ ∧
      RingHomOneLe X (b + N) (algebraMapMvPolynomialDef P)) ∧
    ∃ (P : mvPolynomialFinAbbrev s) (y' : integralClosureMvPolynomialAlgebraicClosure s), (y' : algebraicClosureFractionRingAbbrev s) ∈ K ∧ algebraMapMvPolynomialDef P = y * y' ∧ (y ≠ 0 → P ≠ 0) ∧
      RingHomOneLe X (2 * (N * b + N)) (algebraMapMvPolynomialDef P) ∧ RingHomOneLe X (2 * (N * b + N)) y'

def LeImpLeImpRingHom (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : integralClosureMvPolynomialAlgebraicClosure s), 2 ≤ X → s ≤ b → RingHomOneLe X b Θ → (minpoly (mvPolynomialFinAbbrev s) Θ).natDegree ≤ b →
    ∃ ν : mvPolynomialFinAbbrev s, ν ≠ 0 ∧ Pred11 X (G b) ν ∧
      (∃ e : Polynomial (mvPolynomialFinAbbrev s),
        Polynomial.aeval Θ (minpoly (mvPolynomialFinAbbrev s) Θ).derivative * Polynomial.aeval Θ e =
          algebraMapMvPolynomialDef (ν ^ 2)) ∧
      ∀ y : integralClosureMvPolynomialAlgebraicClosure s, (y : algebraicClosureFractionRingAbbrev s) ∈ (fractionRingMvPolynomialAbbrev s)⟮(Θ : algebraicClosureFractionRingAbbrev s)⟯ → RingHomOneLe X b y →
        ∃ e : Polynomial (mvPolynomialFinAbbrev s), NatDegreeLeAndPredCoeff X (G b) e ∧ algebraMapMvPolynomialDef ν * y = Polynomial.aeval Θ e

def FiniteDimensionalNonemptyFinImp : Prop :=
  ∀ (s : ℕ) (K : intermediateFieldFractionRingAbbrev s) [FiniteDimensional (fractionRingMvPolynomialAbbrev s) K], Nonempty (FinImpDerivation K)

def CommRingFintypeDerivation : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] (D : Derivation ℤ R R) (v : ι → R)
    (P : MvPolynomial ι ℤ),
    D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o)

def FiniteDimensionalFinImpLe (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (K : intermediateFieldFractionRingAbbrev s) [FiniteDimensional (fractionRingMvPolynomialAbbrev s) K] (𝒟 : FinImpDerivation K), 2 ≤ X → s ≤ b →
    Module.finrank (fractionRingMvPolynomialAbbrev s) K ≤ b →
    (∀ f : K, ExistsMemAnd X b f → ExistsMemAnd X b f⁻¹ ∧ ∀ i, ExistsMemAnd X (G b) (𝒟.D i f)) ∧
    (∀ v : Fin s → K, (∀ a, ExistsMemAnd X b (v a)) → ExistsMemAnd X (G b) (𝒟.eqGtDet v)) ∧
    ∀ (ι : Type) [Fintype ι] (v : ι → K) (P : MvPolynomial ι ℤ), Fintype.card ι ≤ b →
      (∀ i, ExistsMemAnd X b (v i)) → Pred11 X b P → ExistsMemAnd X (G b) (aeval v P)

def FinImpOptionFin (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : integralClosureMvPolynomialAlgebraicClosure s) (𝒟 : FinImpDerivation (fractionRingMvPolynomialAbbrev s)⟮(Θ : algebraicClosureFractionRingAbbrev s)⟯)
    (v : Option (Fin s) → (fractionRingMvPolynomialAbbrev s)⟮(Θ : algebraicClosureFractionRingAbbrev s)⟯) (j : Fin s),
    2 ≤ X → s ≤ b → RingHomOneLe X b Θ → (minpoly (mvPolynomialFinAbbrev s) Θ).natDegree ≤ b →
    (∀ o, ExistsMemAnd X b (v o)) → 𝒟.eqGtDet (fun i => v (some i)) ≠ 0 →
    𝒟.eqGtDet (Function.update (fun i => v (some i)) j (v none)) ≠ 0 →
    ∃ P, Pred11 X (G b) P ∧ aeval v P = 0 ∧ aeval v (pderiv none P) ≠ 0 ∧
      aeval v (pderiv (some j) P) ≠ 0

def Imp10 : Prop := LeImpRingHomImpLe → LeImpRingHom → FiniteDimensionalMemLe

end ExplicitBounds2.NSEq
