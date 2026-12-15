module

public import Arithmetic.CoreLib.NSAbsFinEq.PredUniv

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq

def eqZeroDef {n : ℕ} (o : Fin n) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if j = o then t else 0

def eqLtOne {n : ℕ} (o : Fin n) (i : ℕ) (j : Fin n) : ℝ≥0 := if j = o then i else if j < o then 1 else 0

def eqZeroOneNamespace {σ : Type} {n : ℕ} (o : σ → Fin n) (t : σ → ℝ≥0) (p : σ × Fin n) : ℝ≥0 := eqZeroDef (o p.1) (t p.1) p.2

namespace UltrafilterFilterLeAtTopImp
variable (R : UltrafilterFilterLeAtTopImp)

def Pred11 (Y : impOmegaImp) : Prop := ∀ ε > 0, R.Pred2 Y fun i => Real.exp (ε * R.J i)

end UltrafilterFilterLeAtTopImp

namespace ConeActMulAction
variable {R : UltrafilterFilterLeAtTopImp} (W : ConeActMulAction R)

def unitEqGtEqGt (o : Fin R.n) (t : ℝ≥0) (Z : impOmegaImp) : W.X := W.K (fun _ : Unit => Z) fun p => eqZeroDef o t p.2

def ZeroZero2 : Prop := ∀ (u u' : ℕ → ℕ) (ξ field47 : ℝ≥0) (x z : W.X), (fn3.inf u).IsValid R → (fn3.inf u').IsValid R →
  ξ * (fn3.inf u).depth R = field47 * (fn3.inf u').depth R →
  (fn3.inf u).depth R * W.field5 _ x (W.ν (.inf u) (ξ • z)) = (fn3.inf u').depth R * W.field5 _ x (W.ν (.inf u') (field47 • z))

def Top (𝔭 : fn3) (w : W.X) : Prop := ∀ x, W.field5 𝔭 x (W.ν 𝔭 w) ≤ W.D x

def Inner_ (𝔭 : fn3) (w Θ : W.X) : Prop := ∀ x, W.field5 𝔭 x (W.ν 𝔭 w) + inner_ x Θ ≤ W.field5 𝔭 x (W.ν 𝔭 (w ⊞ Θ))

end ConeActMulAction
end CoreLib.NSAbsFinEq
