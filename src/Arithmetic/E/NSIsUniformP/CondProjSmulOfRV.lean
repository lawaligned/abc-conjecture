import Arithmetic.CoreLib.ModP.FactorsThruAddMul
import Arithmetic.CoreLib.ModP.AverageEqAverageAnd
import Arithmetic.CoreLib.ModP.ExistsFinSystemLift

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone

structure LeSumAdd (p n : ℕ) (l θ R : ℝ≥0) (t J : ℝ) : Prop where
  le2 : 7 ≤ p
  sum : θ + R = 3 * l
  le : θ ≤ 2 * l ∧ l ≤ R ∧ R ≤ 2 * l
  entropy : n * Real.log p ≤ t ^ 2 ∧ 4 ≤ t ∧ t ^ 2 ≤ J
  field119 : 16 * l * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) ≤ 1

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {j : ℕ}

def pre (c : ℝ≥0) (x : OmegaImpZMod W j) : OmegaImpZMod W (j + 1) := fun L => c • ofRV W (pDigit p 0 ∘ L) ⊞₂ x (divZModPow p j ∘ L)
def aux33 {D : ImpGeZeroImpOmega W} {η l : ℝ} (L : Zero4 D η l) : ℕ → ∀ j, OmegaImpZMod W j
  | i + 1, j + 1 => ofRVPDigitZero (aux33 L i j)
  | _, j => L.G j
structure EqvIsAndEqvIs (l θ R : ℝ≥0) (t : ℝ) (x : OmegaImpZMod W (j + 1)) (x' : OmegaImpZMod W j) (q : OmegaImpZMod W (j + 1)) : Prop where
  eqvIsEqvIsEqvIs : EqvIsUniformImp x ∧ EqvIsUniformImp x' ∧ EqvIsUniformImp q
  le : Le x (ofRV W) ∧ Le x' (ofRV W) ∧ Le q fun E => R • ofRV W E
  split : ∀ {Δ : Type} A₁ A₂ (Z : Omega → Δ) (c : Fin 3 → W.M.F), IsUniform (paired A₁ A₂) → Indep (paired A₁ A₂) Z → (∀ v, DependsOnRV Z (c v)) →
    dist (fn295 θ fun v => (l • x (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ c v)
      ((q (addMul A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ fn295 θ c) ^ 2 ≤ 20 * l * t * nrm (projAbsRenSmul (fn295 θ c))
def eqGtAddMul (θ : ℝ≥0) (y : OmegaImpZMod W (j + 1)) (y' : OmegaImpZMod W j) (E E₂ : Omega → ZMod (p ^ (j + 1))) : W.M.F :=
  fn295 θ fun v => y (addMul E E₂ ((zeroDefGe v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂
def EqvAndIsUniform (θ : ℝ≥0) (y : OmegaImpZMod W (j + 1)) (y' : OmegaImpZMod W j) (y₄ : OmegaImpZMod W (j + 1)) : Prop :=
  Eqv y₄ ∧ ∀ E E₂, IsUniform (paired E E₂) → y₄ E = condProj E (eqGtAddMul θ y y' E E₂)

section Source
variable {Δ : Type} {Q : ℕ} [NeZero Q] (Z : Omega → Δ) (x : Δ → ZMod Q) (a : W.M.F)
structure LocIsUniformComp (j : ℕ) (m J : ℝ) : Prop where
  loc : Loc Z
  isUniform : IsUniform (x ∘ Z)
  fix : DependsOnRV Z a
  size : 2 * (p : ℝ) ^ j ≤ m ∧ m * J ^ 5 ≤ Q ∧ Real.log Q ≤ J
def condProjSmulOfRV (l : ℝ≥0) (V : Omega → ℤ) : W.M.F := condProj V (a ⊞₂ l • ofRV W (fn210 (x ∘ Z) V))
def EqvAndIsUniformImpIndep (l : ℝ≥0) (Y : OmegaImpZMod W j) : Prop := Eqv Y ∧ ∀ E, IsUniform E → Indep E Z → Y E = condProjSmulOfRV Z x a l (toInt E)
def Struct55 {Γ : Type} (J : ℝ) (T : Omega → Γ) (S : Γ → ℤ) (g : Ren) : Prop :=
  permute g T = T ∧ prOf (fun ω => permute g (x ∘ Z) ω ≠ fn210 (x ∘ Z) (S ∘ T) ω) ≤ J⁻¹ ^ 3
def Pred38 (j : ℕ) (m J d : ℝ) : Prop := ∀ {Γ : Type} (T : Omega → Γ) (S : Γ → ℤ), Indep T Z →
  (∀ ω, |(S (T ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (T ω)) → ∃ g, Struct55 Z x J T S g ∧ dist (g • a) a ≤ d
def OmegaImpIndep (q : OmegaImpZMod W j) (m J d : ℝ) : Prop := ∀ {Γ : Type} (T : Omega → Γ) (S : Γ → ℤ), Indep T Z → (∀ ω, |(S (T ω) : ℝ)| ≤ m) →
  IsUniform (zModDefOmega (p ^ j) (S ∘ T)) → ∃ g, Struct55 Z x J T S g ∧ dist (g • a ⊞₂ q (zModDefOmega _ (S ∘ T))) (a ⊞₂ q (zModDefOmega _ (S ∘ T))) ≤ d
def Pred53 (r : OmegaImpZMod W j) (d : ℝ) : Prop := IsUniformImpIndep d r Z (fun z => ((x z).val : ZMod (p ^ j))) a
end Source

def eqGt11 {D : ImpGeZeroImpOmega W} {η l : ℝ} (L : Zero4 D η l) (n : ℕ) (E : Omega → Fin n → ZMod (p ^ n)) : W.M.F :=
  bigSum Finset.univ fun i : Fin n => toNNRealDefAddMul η l • (L.G (n - i)).up n fun ω => E ω i
structure PosPath (n : ℕ) (q : ℕ → ℕ) where
  idx : ℕ → ℕ
  box : ∀ i : Fin n, Box (q i) (q (i + 1))
  fn156 : ∀ i : Fin n, (box i).field84 = idx i ∧ (box i).field67 = idx (i + 1)
abbrev PosPath.X {n q} (c : PosPath n q) (i : ℕ) : Omega → ZMod (q i) := coordOf (q i) (c.idx i)
abbrev PosPath.name {n q} (c : PosPath n q) (i : ℕ) : CoordIdx := coordIdx (q i) (c.idx i)
def Pred43 {D : ImpGeZeroImpOmega W} {η l : ℝ} (L : Zero4 D η l) {n q} (c : PosPath n q) (I : Finset CoordIdx) (δ : ℝ) (u : W.M.F) : Prop :=
  ∀ E : Omega → Fin n → ZMod (p ^ n), IsUniform E → Indep E (coordsOn I) →
    dist (eqGt11 L n (fun ω i => E ω i + zModDefOmega _ (toInt (c.X i)) ω) ⊞₂ u) (eqGt11 L n E ⊞₂ u) ≤ δ

end Arithmetic2.E.NSIsUniformP
