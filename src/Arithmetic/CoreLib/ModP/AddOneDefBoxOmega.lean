module

public import Arithmetic.CoreLib.ModP.UpperEndToNNRealDefToNNGe
public import Arithmetic.CoreLib.ModP.AlmostAllLamInvPrimeWindowEq
public import Arithmetic.CoreLib.ModP.StepSubInjectiveCompMul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone

namespace Sc
def fn65 (s : Sc) (n C₀ k : ℕ) : ℕ := s.eqEq16 n C₀ ^ k + 2
instance (s : Sc) (n C₀ k : ℕ) : NeZero (s.fn65 n C₀ k) := ⟨Nat.succ_ne_zero _⟩
theorem le187 (s : Sc) (n C₀ k : ℕ) : 2 ≤ s.fn65 n C₀ k := Nat.le_add_left _ _
def eq24 (s : Sc) : ℝ≥0 := s.lam.toNNReal
def fn258 (s : Sc) (r : ℕ) : ℝ≥0 := (s.t ^ r).toNNReal
def fn55 (s : Sc) (c : ℕ) : ℝ≥0 := (s.lamInvPow c).toNNReal
def powMulDef (s : Sc) (C₀ : ℕ) : ℕ := ⌊s.J ^ (3 * C₀)⌋₊
end Sc
def ex (n j : ℕ) : ℕ := 50 + 2 * (n - j)
def addOneDefBoxOmega (K : Type) [Field K] {m : ℕ} (i : Fin (m + 1)) : K := (((i : ℕ) + 1 : ℕ) : K)
def Box.permuteVariableFact {q q' : ℕ} (B : Box q q') : Omega → ZMod q := permute (B.g 6) B.X

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {n : ℕ} {lam η : ℝ} (T : TowerConstants2 W n lam η)
variable {q : ℕ} [NeZero q]

structure Struct49 (j : ℕ) (δ : ℝ) (yo : (Omega → ZMod q) → W.M.F) : Prop where
  eqv : Eqv yo
  field98 : ∀ X, IsUniform X → IsUniformImpIndep δ (T.q j) X (fun x => (x.val : ZMod (p ^ n))) (yo X)
  up : IsUniformPairedImp δ yo fun X => upperEndToNNRealDefToNNGe η lam • ofRV W X
def Pred38 (s : Sc) (j : ℕ) (δ : ℝ) (q' : ℕ) [NeZero q'] (yo : (Omega → ZMod q) → W.M.F) : Prop :=
  ∀ (X : Omega → ZMod q) (Y : Omega → ZMod q') (E : Omega → ZMod (p ^ n)), IsUniform (paired X Y) → IsUniformEqGtAnd s E (toInt Y) →
    dist (yo (fn210 X fun ω => p * toInt Y ω) ⊞₂ upperEndToNNRealDefToNNGe η lam • T.G j E) (yo X ⊞₂ upperEndToNNRealDefToNNGe η lam • T.G j E) ≤ δ
structure OneOmegaImp (j : ℕ) (δ m : ℝ) (yo : (Omega → ZMod q) → W.M.F) : Prop where
  one : ∀ (X : Omega → ZMod q) (V : Omega → ℤ), IsUniform X → Indep X V → (∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) →
    dist (yo (fn210 X V)) (yo X) ≤ δ
  two : ∀ (X : Omega → ZMod q) (E : Omega → ZMod (p ^ n)), IsUniform (paired X E) →
    dist (yo (fn210 X fun ω => -(p * toInt E ω)) ⊞₂ upperEndToNNRealDefToNNGe η lam • T.G j E) (yo X ⊞₂ upperEndToNNRealDefToNNGe η lam • T.G j E) ≤ δ
structure EqvEqGt (j : ℕ) (δ : ℝ) (yh : (Omega → ZMod (p ^ n)) → W.M.F) : Prop where
  eqv : Eqv yh
  up : IsUniformPairedImp δ yh fun E => lam.toNNReal • ofRV W E
  low : IsUniformPairedImp δ (fun E => lam.toNNReal • T.G (j + 1) E) yh
  high : IsUniformPairedImp δ yh fun E => lam.toNNReal • T.f j E
def zeroEqGtEq {q q' : ℕ} (θ : ℝ≥0) (B : Box q q') (z : W.M.F) : W.M.F :=
  zero3 W θ (eqGt5 p (fun v => (zeroDefGe v : ℤ)) (fun v => B.g (zeroDefGe v) • z) 6)

variable {T}
theorem Struct49.mono {j δ δ'} {yo : (Omega → ZMod q) → W.M.F} (h : Struct49 T j δ yo) (hδ : δ ≤ δ') : Struct49 T j δ' yo :=
  ⟨h.eqv, fun X hX E hE hi => (h.field98 X hX E hE hi).trans hδ, fun E E' hE => (h.up E E' hE).trans hδ⟩
theorem Pred38.mono {s j δ δ' q'} [NeZero q'] {yo : (Omega → ZMod q) → W.M.F} (h : Pred38 T s j δ q' yo) (hδ : δ ≤ δ') :
    Pred38 T s j δ' q' yo := fun X Y E h₁ h₂ => (h X Y E h₁ h₂).trans hδ
theorem OneOmegaImp.mono {j δ δ' m} {yo : (Omega → ZMod q) → W.M.F} (h : OneOmegaImp T j δ m yo) (hδ : δ ≤ δ') :
    OneOmegaImp T j δ' m yo :=
  ⟨fun X V h₁ h₂ h₃ => (h.one X V h₁ h₂ h₃).trans hδ, fun X E h₁ => (h.two X E h₁).trans hδ⟩
theorem EqvEqGt.mono {j δ δ'} {yh : (Omega → ZMod (p ^ n)) → W.M.F} (h : EqvEqGt T j δ yh) (hδ : δ ≤ δ') : EqvEqGt T j δ' yh :=
  ⟨h.eqv, fun E E' hE => (h.up E E' hE).trans hδ, fun E E' hE => (h.low E E' hE).trans hδ,
    fun E E' hE => (h.high E E' hE).trans hδ⟩

end CoreLib.ModP
