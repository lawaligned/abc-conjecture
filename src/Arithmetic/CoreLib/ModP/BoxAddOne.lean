module

public import Arithmetic.CoreLib.ModP.AverageEqAverageAnd

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone

variable {A : GlobalSystem} (d : DegreeFn A) (n C₀ : ℕ)

def OmegaImpPredImpAbs (j a c : ℕ) : Prop := ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) (V : Omega → ℤ), Pred4 s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.fn65 n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧ Eq20 𝒮 (s.invPowDefDef a) (s.invPowDefDef a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
abbrev boxAddOne (s : Sc) (n C₀ j : ℕ) := Box (s.fn65 n C₀ (ex n j + 1)) (s.fn65 n C₀ (ex n j))
structure One2 {s : Sc} (𝒮 : fn2 A n C₀ s) {j : ℕ} (B : boxAddOne s n C₀ j) (G : A.M.F) (ε D : ℝ) : Prop where
  rat : IsRat d G (s.t + 1) D
  lift : Eq20 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (toInt B.Y)
  off : ∃ I, SupportedIn I G ∧ coordIdx (s.fn65 n C₀ (ex n j + 1)) B.field84 ∉ I
structure Struct43 {s : Sc} (𝒮 : fn2 A n C₀ s) {j : ℕ} (B : boxAddOne s n C₀ j) (y : A.M.F) (R D ε : ℝ) : Prop where
  rat : IsRat d y R D
  distCondProjLe : dist y (condProj B.X y) ≤ s.lamInvPow 2
  shadow : AlmostAll ε fun p => ∃ yo, Struct49 (𝒮 p).T j (ε * s.lam) yo ∧ StepSubEq (yo B.X) R ∧
    dist (A.pushforwardEqRes p.1 y) ((𝒮 p).fn271 (yo B.X)) ≤ ε * s.lam
def Eq10 {s : Sc} {j : ℕ} (B : boxAddOne s n C₀ j) (y G : A.M.F) (ς e : ℝ) : Prop :=
  AlmostAll ς fun p : PrimeWindow C₀ s.J => dist (B.g p.1 • (A.pushforwardEqRes p.1 y ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • A.pushforwardEqRes p.1 G))
    (A.pushforwardEqRes p.1 y ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • A.pushforwardEqRes p.1 G) ≤ e
variable (n C₀)
def Struct56 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in abs5, ∀ 𝒮 : fn2 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ AlmostAll (s.invPowDefDef a) fun p => ∃ yo, Struct49 (𝒮 p).T j (s.invPowDefDef a * s.lam) yo ∧
    Pred38 (𝒮 p).T s j (s.invPowDefDef a * s.lam) (s.fn65 n C₀ (ex n j)) yo ∧
    dist (A.pushforwardEqRes p.1 y) ((𝒮 p).fn271 (yo (coordOf (s.fn65 n C₀ (ex n j + 1)) l))) ≤ s.invPowDefDef a * s.lam
def ExistsIsRatLam (j a c : ℕ) : Prop := ∀ᶠ s : Sc in abs5, ∀ 𝒮 : fn2 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ AlmostAll (s.invPowDefDef a) fun p => ∃ yh, EqvEqGt (𝒮 p).T j (s.invPowDefDef a * s.lam) yh ∧
    ∀ E, IsUniformEqGtAnd s E (toInt (coordOf (s.fn65 n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.pushforwardEqRes p.1 y) ((𝒮 p).fn271 (yh E)) ≤ s.invPowDefDef a * s.lam
def Struct44 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in abs5, ∀ 𝒮 : fn2 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    Eq20 𝒮 (s.invPowDefDef a) (s.invPowDefDef a * s.lam) y (fun p => (𝒮 p).T.q j) (toInt (coordOf (s.fn65 n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
def PredImpExistsIsRatAdd {s : Sc} (𝒮 : fn2 A n C₀ s) (x : ∀ p : PrimeWindow C₀ s.J, (Omega → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, Pred45 s.J z L → ∃ y, IsRat d y (s.t + 1) D ∧ Eq20 𝒮 ε ε y x L
def Sc.fn75 (s : Sc) : ℝ := (1 + 3 / √s.t) * lo s.invPow s.lam * logRatio s.invPow
variable (n C₀)
def MulLogDefLeImpLe (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) (z : ℝ), 10 * s.logDefFilter n C₀ ≤ z →
  z ≤ C₁ * s.J → PredImpExistsIsRatAdd d 𝒮 (fun p => (𝒮 p).T.G j) z (s.invPowDefDef a) (s.fn75 * j * z + s.lam ^ c)

end CoreLib.ModP
