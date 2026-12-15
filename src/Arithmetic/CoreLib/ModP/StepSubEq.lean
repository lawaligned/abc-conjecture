module

public import Arithmetic.CoreLib.ProjLine.Lemmas4Imports

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone

def StepSubEq {L : Type*} [ValLattice L] (z : RFiltration L) (R : ℝ) : Prop := z.step (-R) = ⊤ ∧ ∀ a > R, z.step a = ⊥

def StepEqStepMulDiv {L : Type*} [ValLattice L] (z : RFiltration L) (δ R : ℝ) : Prop :=
  (∀ a, z.step a = z.step (δ * ⌈a / δ⌉)) ∧ StepSubEq z R

variable {K : Type} [Field K] [Infinite K]

structure ValLatticeTotalOfEq (M : FinSystem.{0} K) (hM : M.totalOf = 1) where
  S : Type
  [rk : ValLattice S]
  totalOfEqOne : totalOf S = 1
  ev : K → S →o M.Sub Unit
  eq66 : ∀ s x, val (ev s x) = val x
  topEqTop : ∀ s, ev s ⊤ = ⊤
  fn274 : BoundedLatticeHom (M.Sub Unit) S
  eq75 : ∀ s U, ev s (fn274 U) = U
  dg : S → ℝ≥0∞
  eqZero2 : ∀ U, dg (fn274 U) = 0
  aux66 : ∀ (x : ℕ → S) (y : S) (c : ℝ≥0∞), Tendsto (fun i => ModularVal.spread (x i) y) atTop (𝓝 0) →
    (∀ i, dg (x i) ≤ c) → dg y ≤ c
  drop : ∀ (x y : S) (T : Finset K),
    dg (x ⊔ y) + dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (ev s x ⊓ ev s y) - val (x ⊓ y)) ≤ dg x + dg y
  push : ∀ φ : M.toLatticeSystem.Hom M.toLatticeSystem, (∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FinSystem.dimOf (M := M) (φ.app ι A) = FinSystem.dimOf A) →
    ∃ ψ : BoundedLatticeHom S S, (∀ x, val (ψ x) = val x) ∧ (∀ s x, ev s (ψ x) = φ.app Unit (ev s x)) ∧
      ∀ x, dg (ψ x) ≤ dg x
  hn : ∀ {k : ℕ} (D : ProjLine.Data2 M k), ∃ h : RFiltration S,
    (∀ s a, ev s (h.step a) = ((D.h hM).eq20 (s, 1)).step a) ∧
    ∫⁻ a, dg (h.step a) ≤ ENNReal.ofReal (D.h hM).fn179 ∧
    ∀ (U : Fin k → M.Sub Unit) (c : Fin k → K), (∀ v, D.z v = RFiltration.indic (U v)) →
      (∀ v, D.g v = ProjLine.ptMatrix (c v : OnePoint K)) → ∀ x, dg x ≠ ∞ →
      ∑ v, val (U v ⊓ ev (c v) x) - (dg x).toReal ≤ inner_ (RFiltration.indic x) h
attribute [instance] ValLatticeTotalOfEq.rk

namespace ValLatticeTotalOfEq
variable {M : FinSystem.{0} K} {hM : M.totalOf = 1} (L : ValLatticeTotalOfEq M hM)
def pushforwardDefRFiltration (s : K) (ξ : RFiltration L.S) : M.F := RFiltration.pushforward (L.ev s) (L.eq66 s) (L.topEqTop s) ξ
def integralStepTheorem (ξ : RFiltration L.S) : ℝ≥0∞ := ∫⁻ a, L.dg (ξ.step a)
theorem eq482 (U : M.Sub Unit) : val (L.fn274 U) = val U := by rw [← L.eq66 0, L.eq75]
def pushforwardMonoSub (x : M.F) : RFiltration L.S :=
  RFiltration.pushforward (⟨L.fn274, OrderHomClass.mono L.fn274⟩ : M.Sub Unit →o L.S) L.eq482 L.fn274.map_top' x
variable {ι : Type} [Fintype ι]
def distPowDiv (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : RFiltration L.S) : ℝ :=
  (𝔼 i, dist (z i) (L.pushforwardDefRFiltration (ν i) ξ) ^ 2) / 2 + ϑ * (L.integralStepTheorem ξ).toReal
def inner_SubMul (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : RFiltration L.S) : ℝ :=
  (𝔼 i, inner_ (z i) (L.pushforwardDefRFiltration (ν i) ξ)) - ϑ * (L.integralStepTheorem ξ).toReal
def NeAndNe (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : RFiltration L.S) : Prop :=
  L.integralStepTheorem ξ ≠ ∞ ∧ ∀ ζ, L.integralStepTheorem ζ ≠ ∞ → L.distPowDiv ν ϑ z ξ + dist ζ ξ ^ 2 / 2 ≤ L.distPowDiv ν ϑ z ζ
end ValLatticeTotalOfEq

open Classical in
def Pred16 {ι K : Type} [Fintype ι] (ν : ι → K) (π : ℝ) : Prop :=
  ∀ c, ((Finset.univ.filter fun i => ν i = c).card : ℝ) ≤ π * Fintype.card ι

end CoreLib.ModP
