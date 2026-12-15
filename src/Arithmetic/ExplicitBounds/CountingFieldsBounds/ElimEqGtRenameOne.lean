import Arithmetic.ExplicitBounds.CountingFieldsBounds.FintypeDecidableImpFintypeFin
import Arithmetic.V.NSExistsFiniteImp.MvPolynomialImpZeroLt
import Arithmetic.ExplicitBounds.CountingFieldsBounds.AllCountsWith2

section

noncomputable section
namespace ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.NSExistsFiniteImp2 MvPolynomial _root_.NumberField _root_.AbcStatement2 Arithmetic2.V.EffectiveForm
  Arithmetic2.V.NSExistsFiniteImp2.NSCommRingFintype
open Fintype (card)

def ImpMulAbs {σ Φ : Type} [Fintype σ] (ξ : Φ → MvPolynomial σ ℤ) (c M : ℕ) (e : σ → ℚ) : Prop :=
  ∀ v : σ → ℚ,
  (∀ i, c * |fn164 e v (ξ i)| ≤ |aeval e (ξ i)| ∧ PrimeImpPadicNormLePadicNorm M e v (ξ i)) → v = 0

def AbsAevalSub {σ Φ : Type} (ξ : Φ → MvPolynomial σ ℤ) (η : ℝ) (e e' : σ → ℚ) : Prop :=
  ∀ i, |((aeval e (ξ i) - aeval e' (ξ i) : ℚ) : ℝ)| ≤ η * |((aeval e (ξ i) : ℚ) : ℝ)|

def elimEqGtRenameOne (k : ℕ) {σ Φ : Type} (ξ : Φ → MvPolynomial σ ℤ) :
    Option (Fin k) × Φ ⊕ Fin k × Φ → MvPolynomial (Option (Fin k) × σ) ℤ :=
  Sum.elim (fun p => rename (Prod.mk p.1) (ξ p.2))
    fun p => rename (Prod.mk (some p.1)) (ξ p.2) - rename (Prod.mk none) (ξ p.2)

def FintypeImpMvPolynomial2 : Prop := ∀ (c M k ρ : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (η : ℝ)
  (e : Option (Fin k) → σ → ℚ), 0 < c → 0 < ρ → 4 * c * ρ * η ≤ 1 → (∀ j, ImpMulAbs ξ c M (e j)) →
  (∀ j, AbsAevalSub ξ η (e (some j)) (e none)) → ∃ of_exists10 : _ → Fin ((8 * c * ρ + 1) ^ card Φ),
    ¬ ExistsNeAnd (elimEqGtRenameOne k ξ) (fun l => e l.1 l.2) M ρ of_exists10

def FintypeImpMvPolynomialBounded2Imp : Prop := ∀ (c : ℕ) (σ Φ : Type) [Fintype Φ] (ξ : Φ → MvPolynomial σ ℤ) (L Λ : ℝ),
  (∀ i, Bounded2 c (ξ i)) → 0 ≤ L → 0 ≤ Λ → ∃ (C : ℕ) (cell : (σ → ℤ) → Fin C),
    (C : ℝ) ≤ ((4 * c * (L + 1) + 3) * Real.exp Λ) ^ card Φ ∧ ∀ e e' : σ → ℤ,
      (∀ l, |(e l : ℝ)| ≤ Real.exp L ∧ |(e' l : ℝ)| ≤ Real.exp L) → cell e = cell e' →
        AbsAevalSub ξ (Real.exp (-Λ)) (fun l => e l) fun l => e' l

def FintypeImpMvPolynomialOptionFin : Prop := ∀ (a c M m : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (i : σ)
  (J : ℝ) (e : Option (Fin (40 * a ^ 2)) → σ → ℤ), card σ + card Φ ≤ a →
      (∀ i, Bounded2 (2 ^ a) (ξ i)) →
  c ≤ tower2 2 a → 0 < M → (M : ℝ) ≤ Real.exp J → ((m + 2) ^ tower2MulAdd (243 * a ^ 3 + 2) : ℕ) ≤ J →
  (∀ j l, |(e j l : ℝ)| ≤ Real.exp (a * J)) → (∀ j, ImpMulAbs ξ c M fun l => e j l) →
  (∀ j, AbsAevalSub ξ (Real.exp (-(J / (4 * a ^ 2)))) (fun l => e (some j) l) fun l => e none l) →
    ExistsLeAnd m (tower2MulAdd (243 * a ^ 3 + 2)) J fun j => (e (some j) i : ℚ)

def FintypeImpMvPolynomialFinsetImp : Prop := ∀ (a c M : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (J : ℝ)
  (T : Finset (σ → ℤ)), card σ + card Φ ≤ a → (∀ i, Bounded2 (2 ^ a) (ξ i)) → c ≤ tower2 2 a → 0 < M →
  (M : ℝ) ≤ Real.exp J → (tower2 4 (10 ^ 7 * a ^ 6) : ℕ) ≤ J →
  (∀ e ∈ T, (∀ l, |(e l : ℝ)| ≤ Real.exp (a * J)) ∧ ImpMulAbs ξ c M fun l => e l) → (T.card : ℝ) ≤
      Real.exp (J / a)

def mulAddOne (g : ℕ) : ℕ := (8 * (g + 1)) ^ 2 ^ g

def FieldAbsoluteValueFinImpStruct {d : ℕ} {Φ : Type} (B : ℕ) (ξ : Φ → MvPolynomial (Fin d) ℤ)
    (x : MvPolynomial (Fin d) ℤ) : Prop :=
  ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (θ Λ : ℝ) (z β : Fin d → F) (r : F), Struct8 w B θ →
    Function.Injective z → 0 ≤ Λ → (∀ i, w (fn164 (fn273 z) (fn12 z β) (ξ i)) ≤
      Λ * w (aeval (fn273 z) (ξ i))) → w (r * aeval z x) ≤ 1 → θ ^ B * w (r * fn164 z β x) ≤ Λ

def ExistsEqAnd {d : ℕ} {Φ : Type} (B g : ℕ) (ξ : Φ → MvPolynomial (Fin d) ℤ) : Prop :=
  (∀ a, ∃ i, ξ i = X a) ∧
  ∀ lam : Fin d → ℤ, (∀ a, (lam a).natAbs ≤ g) → FieldAbsoluteValueFinImpStruct B ξ (∑ a, C (lam a) * X a)

def MvPolynomialFinLe : Prop := ∀ (g d : ℕ) (x : MvPolynomial (Fin d) ℤ), d ≤ g →
  Bounded2 ((g + 2) ^ 2) x → ∃ ξ : (Option (Option (Fin d × Fin d)) → Fin (d ^ d + 1)) →
    MvPolynomial (Fin d) ℤ, (∀ i, Bounded2 (tower2 2 ((g + 2) ^ 4)) (ξ i)) ∧
        FieldAbsoluteValueFinImpStruct (tower2 2 ((g + 2) ^ 2)) ξ x

def LeImpExistsFintypeImp : Prop := ∀ g d : ℕ, d ≤ g →
  ∃ (Φ : Type) (_ : Fintype Φ) (ξ : Φ → MvPolynomial (Fin d) ℤ), d + card Φ ≤ 2 ^ (g + 3) ^ 4 ∧
    (∀ i, Bounded2 (tower2 2 ((g + 3) ^ 4)) (ξ i)) ∧ ExistsEqAnd (tower2 2 ((g + 3) ^ 2)) g ξ

def FieldNumberFieldRingHomFinImp : Prop := ∀ (B d m : ℕ) (F Φ : Type) [Field F] [NumberField F] (τ : F →+* ℂ)
    (z : Fin d → F)
  (R : Polynomial ℚ) (e v : Fin d → ℚ) (a : Fin d) (ξ : Φ → MvPolynomial (Fin d) ℤ), d ≤ B →
      ExistsEqAnd B 1 ξ →
  Function.Injective z → (∀ b, IsIntegral ℤ (z b)) → NSFieldNumberField.PrimeImpNot m (τ (z a)) →
      (fn273 z = fun i => (e i : F)) →
  ((fn12 z fun b => Polynomial.aeval (z b) R) = fun i => (v i : F)) →
  (∀ i, PrimeImpPadicNormLePadicNorm (m * (B * B).factorial) e v (ξ i)) →
    IsIntegral ℤ (((B * B).factorial : F) * Polynomial.aeval (z a) R)

def FinAddOneImpFin : Prop := ∀ (B c d n m : ℕ) (Φ : Type) (π : Fin (n + 1) → Fin (n + 1))
    (z : Fin (n + 1) → ℂ)
  (ξ : Φ → MvPolynomial (Fin d) ℤ), n < B → (B * B).factorial * B ^ B < c →
      ExistsEqAnd B (n + 1) ξ → NSFieldNumberField.IntegralIsIntegralZero m π z →
  (minpoly ℚ (z 0)).natDegree = d → ImpMulAbs ξ c (m * (B * B).factorial) fun i : Fin d =>
      (minpoly ℚ (z 0)).coeff i

def FinAddOne3 : Prop := ∀ (g n m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (J : ℝ)
  (T : Finset ℂ), n ≤ g → (tower2 5 (6 * (g + 4) ^ 4 + 24) : ℕ) ≤ J → 0 < m → (m : ℝ) ≤ Real.exp J →
  (∀ t ∈ T, ∃ z, NSFieldNumberField.IntegralIsIntegralZero m π z ∧ ‖z‖ ≤ Real.exp (2 ^ (g + 4) ^ 2 * J) ∧ z 0 = t) →
    (T.card : ℝ) ≤ Real.exp (J / 2 ^ (g + 4) ^ 2)

def ZeroLtEqGt : Prop := CountingFields2.ZeroLtImpLeImp fun g => tower2 6 (7 * (g + 4) ^ 4)

def AllCountsWith2EqGt : Prop := CountingFieldsBounds2.AllCountsWith2 fun g => tower2 6 ((g + 2) ^ 27)

def MvPolynomialImpFintypeImpImpFintypeImp : Prop := MvPolynomialLeImp → FintypeImpMvPolynomialFinImp → FintypeImpMvPolynomial2 → FintypeImpMvPolynomialOptionFin
def FinsetZeroImpFintypeImp : Prop := FinsetZeroLt → FintypeImpMvPolynomialBounded2Imp → FintypeImpMvPolynomialOptionFin → FintypeImpMvPolynomialFinsetImp
def MvPolynomialImpFinImpImpFintypeImp : Prop := MvPolynomialLeImp → FinImpMvPolynomialOptionBounded2 → FintypeImpMvPolynomialFinAdd fun g => mulAddOne (2 * g + 1)
def MvPolynomialImpCommRing : Prop := MvPolynomialLeImp → CommRingFintypeImp → FieldFintypeDecidableEq → FieldAbsoluteValueFin → FieldFintypeAbsoluteValue →
  (FintypeImpMvPolynomialFinAdd fun g => mulAddOne (2 * g + 1)) → MvPolynomialFinLe
def MvPolynomialImpMvPolynomial : Prop := MvPolynomialLeImp → MvPolynomialFinLe → LeImpExistsFintypeImp
def FieldNumberImpFieldNumberImpZeroLt : Prop := NSFieldCharZero2.LabelledNetwork.FieldNumberFieldExists → NSFieldNumberField.FieldNumberFieldRingHomImpPrime →
    ZeroLtImpStructToAbsoluteValue → FieldAbsoluteValueFinImpIsNonarchimedean →
    FieldNumberFieldRingHomFinImp
def ZeroLtImpPolynomialFin : Prop := ZeroLtImpStructToAbsoluteValue → PolynomialFinImp → IsIntegralImpMinpoly → FieldNumberFieldRingHomFinImp →
    FinAddOneImpFin
def FinAddImpLeImp : Prop :=
  FinAddOne4 → LeImpExistsFintypeImp → FinAddOneImpFin → FintypeImpMvPolynomialFinsetImp → FinAddOne3
def FieldNumberImpFieldNumberImpFinAdd : Prop := NSFieldNumberField.FieldNumberFieldRingHomPrimeImp → FieldNumberFieldRingHom2 →
    FinAddOne3 →
    ZeroLtEqGt
def ZeroLtImpAllCounts : Prop := ZeroLtEqGt → AllCountsWith2EqGt

structure RadicalDiscriminantGenerated : Prop where
  field133 : MvPolynomialLeImp
  fn268 : NSFieldCharZero2.NSExistsFiniteImp.ExistsFinitePlaceEquiv
  field161 : NSFieldCharZero2.LabelledNetwork.FieldNumberFieldExists
  radical : NSFieldNumberField.FieldNumberFieldRingHomImpPrime
  discriminant : NSFieldNumberField.FieldNumberFieldRingHomPrimeImp
  generated : FieldNumberFieldRingHom2
  finAdd : FinAddOne4
  short : FintypeImpFinImpFin
  roots : NSCommRingFintype.Struct68
  mono : NS393.NSAddLePow.FintypeDecidableEqImpMatrixLe

structure Struct68 : Prop where
  cut : FintypeDecidableEqFinset
  field12 : FintypeFinImpMvPolynomialImp
  mul2 : ExistsFiniteImpFintypeImp
  height : FintypeImpMvPolynomial3
  step : FintypeFinImpFintypeImp
  frames : FintypeDecidableImpFintypeFin
  mvPolynomial : MvPolynomialImpFintypeImp
  avoid : FinsetZeroLt
  fintypeImp4 : FintypeImpMvPolynomial2
  cells : FintypeImpMvPolynomialBounded2Imp
  cluster : MvPolynomialImpFintypeImpImpFintypeImp
  count : FinsetZeroImpFintypeImp
  mvPolynomial2 : MvPolynomialImpFinImpImpFintypeImp
  speed : MvPolynomialImpCommRing
  linear : MvPolynomialImpMvPolynomial
  integral : FieldNumberImpFieldNumberImpZeroLt
  field120 : ZeroLtImpPolynomialFin
  minimal : FinAddImpLeImp
  core : FieldNumberImpFieldNumberImpFinAdd
  all : ZeroLtImpAllCounts

theorem allCounts (k : RadicalDiscriminantGenerated) (s : Struct68) (fn84 : NS393.NSAddLePow.ZeroLtImpLePow) :
    AllCountsWith2EqGt :=
  have mvPolynomial := s.mvPolynomial k.field133 k.short
      (s.frames s.cut (s.step s.field12 (s.mul2 k.fn268) k.mono s.height fn84))
  have linear := s.linear k.field133 (s.speed k.field133 k.roots.dual k.roots.product k.roots.separation
    k.roots.vector (s.mvPolynomial2 k.field133 (k.roots.roots k.field133)))
  s.all (s.core k.discriminant k.generated (s.minimal k.finAdd linear
    (s.field120 k.roots.struct2 k.roots.fn12 k.roots.split
    (s.integral k.field161 k.radical k.roots.struct2 k.roots.strict))
        (s.count s.avoid s.cells (s.cluster k.field133 mvPolynomial s.fintypeImp4))))

end ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
