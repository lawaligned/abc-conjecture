module

public import Arithmetic.CoreLib.JetTheory.CarrierEqAbs
public import Arithmetic.CoreLib.JetTheory.WeightEqGt

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp
open FinSystem LatticeSystem

abbrev Fpbar (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure (ZMod p)

section Zero4
variable {B : Type} [Fintype B]
abbrev Def2 (B : Type) : Type := B → ℝ × ℝ
def fn61 (j : B → ℕ) (κ : ℝ) : Measure (Def2 B) := Measure.pi fun β =>
  (gaussianReal 0 ((j β + 1) * κ).toNNReal).prod (gaussianReal 0 ((j β + 1) * κ).toNNReal)
def mulSum (s t : B → ℝ≥0) (ω : Def2 B) : ℝ := ∑ β, (s β * (ω β).1 + t β * (ω β).2)
def add2 (ω : Def2 B) (β : B) : ℝ := (ω β).1 + (ω β).2
def fn126 [DecidableEq B] (T : Finset B) : B → ℝ≥0 := fun β => if β ∈ T then 1 else 0

structure Struct39 where
  A : ℝ
  N : ℝ
  Δ : ℝ
  R : ℝ
  ε : ℝ
  r : ℝ
  s : ℝ

namespace Struct39
variable (P : Struct39)
def absLeAddAndZero : Set (Def2 B) := {ω | ∀ β, P.A ≤ add2 ω β ∧ 0 ≤ (ω β).2}
def absLeInterAbs : Set (Def2 B) := P.absLeAddAndZero ∩ ({ω | ∃ β, P.A + P.Δ ≤ add2 ω β} ∪ {ω | P.N ≤ ∑ β, (ω β).2})
def absLeAdd : Set (Def2 B) := {ω | ∀ β, P.A ≤ add2 ω β ∧ add2 ω β < P.A + P.Δ}
def interAbsZero : Set (Def2 B) := P.absLeAdd ∩ {ω | ∀ β, 0 ≤ (ω β).2 ∧ (ω β).2 < P.R}
def y (ω : Def2 B) (β : B) : ℝ := P.A + P.Δ - (ω β).1
def interAbsEq (G : Set (B → ℝ)) : Set (Def2 B) := P.absLeAdd ∩ {ω | (fun β => (ω β).2) ∈ G}
def interAbsMem (G : Set (B → ℝ)) : Set (Def2 B) := P.absLeAdd ∩ {ω | P.y ω ∈ G}
structure IsValid (j : B → ℕ) (κ : ℝ) : Prop where
  ε_pos : 0 < P.ε
  one12 : 100 * (Fintype.card B + 1) * P.ε ≤ 1
  eqMul : P.Δ = P.ε * P.N
  le24 : 8 ≤ P.ε * P.Δ
  zeroLt8 : 0 < P.A
  mulLe2 : 5 * P.N ≤ P.R
  r_pos : 0 < P.r
  setImpMeasurableSet : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(fn61 j κ).real (P.interAbsEq G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  setImpMeasurableSetImpMem : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(fn61 j κ).real (P.interAbsMem G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  tail : (fn61 j κ).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  zeroLe : 0 ≤ P.s
  field32 : ∀ β, P.s ≤ (P.A + P.Δ) / (j β + 1) - 5 * P.N - 15
  small : Real.exp (-P.s ^ 2 / (4 * κ)) * (3 * P.N) ^ Fintype.card B ≤ P.ε ^ 2 * P.Δ ^ Fintype.card B
end Struct39

def absZeroLeAndSum (τ : B → ℝ) (c N : ℝ) : Set (B → ℝ) := {x | (∀ β, 0 ≤ x β) ∧ ∑ β, x β < N ∧ ∑ β, τ β * x β ≤ c}
def absZeroZeroSection (B : Type) [Fintype B] (N : ℝ) : Set (B → ℝ) := absZeroLeAndSum 0 0 N
end Zero4

section Geometry
variable {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]

structure Struct20 (Ω : FinSystem.{0} (Fpbar p)) (j : B → ℕ) (κ : ℝ) where
  C : MeasureFinIsFiniteMeasure (Def2 B) (Ω.Sub Unit)
  law : C.ν = fn61 j κ
  Y : (B → ℤ) → (B → ℝ≥0) → (B → ℝ≥0) → ℝ → Ω.Sub Unit
  zeroEqCell : ∀ s t c, Y 0 s t c = C.cell {ω | c ≤ mulSum s t ω}
  fix : ∀ z s t c, s ≤ t → Y z s t c = Y 0 s t c
  move : ∀ z, ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, dimOf (g S) = dimOf S) ∧ ∀ s t c, g (Y 0 s t c) = Y z s t c
  field72 : ∀ β c (F : Set (B → ℝ)), MeasurableSet F →
    Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c =
      Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (add2 ⁻¹' F) ⊔
        Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (add2 ⁻¹' F)ᶜ
  meet : ∀ β (E : Set (Def2 B)) (a a' s : ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') →
    dimOf (C.cell E ⊓ Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 a') ≤ Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real E

abbrev oneAddOne (j : B → ℕ) : B → ℕ := fun β => j β + 1

variable {p} {j : B → ℕ}
abbrev fn219 {A : Type} [Ring A] [Algebra (Fpbar p) A] (T : Jet.Mon (oneAddOne j) →₀ A) (ε : Jet.WittPt p B (Fpbar p)) : A :=
  Jet.val T ε

namespace Struct20
variable {Ω : FinSystem.{0} (Fpbar p)} {κ : ℝ} (X : Struct20 p Ω j κ)
def e : Set (Def2 B) → Ω.toLatticeSystem.carrierEqAbsExistsMemMul_mem' := (mapEnd_le_of_exists_set X.C).choose
def eq45 (D : ℕ) (k : B → ℤ) : Set (Def2 B) := {ω | ∀ β, ⌊(ω β).1 * (p : ℝ) ^ D⌋ = k β}
def M (P : Struct39) : Ω.Sub Unit := X.C.cell P.absLeAddAndZero
def Alg (P : Struct39) : Ω.Sub Unit := X.C.cell P.absLeInterAbs
def fn272 (P : Struct39) : Ω.Sub Unit := X.C.cell (P.absLeAddAndZero \ P.interAbsZero)
def relAlgDef (P : Struct39) : ℝ := ModularVal.rel (X.M P) (X.Alg P)
def ImpExistsMon (D : ℕ) (F : Jet.WittPt p B (Fpbar p) → Ω.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : Prop :=
  ∀ k k' : B → ℤ, ∃ co : Jet.Mon (oneAddOne j) →₀ Ω.toLatticeSystem.carrierEqAbsExistsMemMul_mem',
    (∀ I ∈ co.support, ∀ β, (Jet.pdeg p I β : ℤ) = (k β - k' β) * p ^ j β) ∧
    ∀ ξ, X.e (eq45 (p := p) D k') * F ξ * X.e (eq45 (p := p) D k) = fn219 co ξ
end Struct20

structure WittPtFpbarImp {Ω : FinSystem.{0} (Fpbar p)} {κ : ℝ} (X : Struct20 p Ω j κ) (D c : ℕ) where
  U : Jet.WittPt p B (Fpbar p) → Ω.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ
  zero : U 0 = 1
  poly : X.ImpExistsMon D fun ξ => (U ξ).1
  impExistsEqGt : X.ImpExistsMon D fun ξ => (U ξ)⁻¹.1
  setImpMeasurableSetImpCommute : ∀ ξ (F : Set (B → ℝ)), MeasurableSet F → Commute (U ξ).1 (X.e (add2 ⁻¹' F))
  cellAbsLe : ∀ ξ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).mapEnd (U ξ).1 = X.C.cell {ω | a ≤ (ω β).2}
  field29 : ∀ ξ ε β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).1}).mapEnd ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 ≤
    X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1}
  pt : ∀ (z : B → ℤ) (T : Finset B) (a : ℝ), (X.Y 0 (fn126 T) 0 a).mapEnd (U (Jet.intPt p (Fpbar p) z)).1 ≤
    X.Y z (fn126 T) 0 (a - c / (p : ℝ) ^ D)

structure Zero3 (M : FinSystem.{0} (Fpbar p)) (j : B → ℕ) (c : ℕ) where
  G : Eq6 M (B → ℕ)
  U : Jet.WittPt p B (Fpbar p) → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ
  zero : U 0 = 1
  co : Jet.Mon (oneAddOne j) →₀ M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'
  imp9 : Jet.Mon (oneAddOne j) →₀ M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'
  U_eq : ∀ ξ, (U ξ).1 = fn219 co ξ
  inv_eq : ∀ ξ, (U ξ)⁻¹.1 = fn219 imp9 ξ
  hom : ∀ I h h', G.π h' * co I * G.π h ≠ 0 ∨ G.π h' * imp9 I * G.π h ≠ 0 →
    ∀ β, h' β * p ^ j β = h β * p ^ j β + Jet.pdeg p I β
  field29 : ∀ ξ ε h h' β, h β + c < h' β → G.π h' * ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 * G.π h = 0

structure ImpMonImp (N : FinSystem.{0} (Fpbar p)) (j : B → ℕ) where
  G : Eq6 N (B → ℕ)
  T : Jet.Mon (oneAddOne j) →₀ N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'
  rep : Jet.ZeroEqOneAddWittPt p (Fpbar p) T
  mulEqAddPdegMul : ∀ I d, T I * G.π d = G.π (d + Jet.pdeg p I) * T I

structure FinSystemZeroFpbar {M : FinSystem.{0} (Fpbar p)} {c : ℕ} (w : Zero3 M j c) (s : ℕ) (η : ℝ) where
  N : FinSystem.{0} (Fpbar p)
  a : ImpMonImp N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  dimOfLeDimOf : ∀ S, dimOf S ≤ dimOf (lift S)
  dimOfLe : ∀ S, dimOf (lift S) ≤ (1 + η) * dimOf S
  auxLeLiftAuxAbs : ∀ d, a.G.aux36 {d} ≤ lift (w.G.aux36 {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s})
  field69 : ∀ H : Set (B → ℕ),
    lift (w.G.aux36 H) ≤ a.G.aux36 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.aux36 {d}).mapEnd (fn219 a.T ε) ≤
    lift ((w.G.aux36 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).mapEnd (w.U ε).1)

def relDim (p : ℕ) (j : B → ℕ) (D : ℕ) (d : B → ℕ) (β : B) : ℝ := d β / (p : ℝ) ^ (D + j β)

structure Struct19 {Ω : FinSystem.{0} (Fpbar p)} {κ : ℝ} (X : Struct20 p Ω j κ) (P : Struct39) (D : ℕ) where
  N : FinSystem.{0} (Fpbar p)
  a : ImpMonImp N j
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.fn272 P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  liftEqLift2 : ∀ S, lift (S ⊓ X.M P ⊔ X.fn272 P) = lift S
  lift_top : lift ⊤ = ⊤
  dimOfLeDimOf : ∀ S, dimOf (S ⊓ X.M P) - dimOf (S ⊓ X.fn272 P) ≤ dimOf (lift S)
  dimOfLe : ∀ S, dimOf (lift S) ≤ dimOf (S ⊓ X.M P) - dimOf (S ⊓ X.fn272 P) + P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  top : ∀ d, a.G.π d ≠ 0 → ∀ β, relDim p j D d β ≤ P.R + P.Δ + 2
  auxLeLiftCellInterAbs : ∀ d, a.G.aux36 {d} ≤ lift (X.C.cell (P.interAbsZero ∩ {ω | ∀ β, |P.y ω β - relDim p j D d β| ≤ 2}))
  field108 : ∀ E, MeasurableSet E →
    lift (X.C.cell E) ≤ a.G.aux36 {d | ∃ ω ∈ E ∩ P.interAbsZero, ∀ β, |P.y ω β - relDim p j D d β| ≤ 2}
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - relDim p j D d β) →
    (a.G.aux36 {d}).mapEnd (fn219 a.T (Jet.intPt p (Fpbar p) z)) ≤ lift (X.Y z (fn126 T) 0 c)
end Geometry

end CoreLib.JetTheory.TransferProp
