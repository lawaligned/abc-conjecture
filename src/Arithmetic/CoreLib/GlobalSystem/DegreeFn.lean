module

public import Arithmetic.CoreLib.GlobalSystem.GlobalSystem

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

def supEqGtOneNatAbs {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) : ℕ :=
  Finset.univ.sup fun p : κ × ι => (t p.1 p.2).natAbs
open Classical in
def eqInlOne (ι κ : Type) : Matrix ι (ι ⊕ κ) ℤ := fun i j => if j = .inl i then 1 else 0
open Classical in
def eqInrOne (ι κ : Type) : Matrix (ι ⊕ κ) κ ℤ := fun j k => if j = .inr k then 1 else 0

open Classical in
def eqOneZero (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : Matrix κ ι R := fun k i => if e i = k then 1 else 0
open Classical in
def sumLogOne {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) : ℝ :=
  ∑ k, Real.log (1 + (Finset.univ.filter fun i => g k i ≠ 0).card)

namespace GlobalSystem
variable (A : GlobalSystem) {ι κ : Type} [Fintype ι] [Fintype κ]
def relInclOfMap (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.inclOf ℓ (S.map (castMat ℚ t))) ((A.inclOf ℓ S).map t)
def sumPrimesOfReal (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * A.relInclOfMap ℓ t S
def relInclOfToReal (ℓ : Nat.Primes) (S S' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.inclOf ℓ (S ⊔ S')) (A.inclOf ℓ S ⊔ A.inclOf ℓ S')).toReal
variable {A}
abbrev aux23 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub κ := LatticeSystem.Sub.map (castMat ℚ t) S
abbrev botEq (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub ι := S ⊓ LatticeSystem.Sub.pullback (castMat ℚ t) ⊥
abbrev flat (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub κ := LatticeSystem.Sub.pullback (castMat ℚ (eqInrOne ι κ)) S
abbrev aux50 (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub ι := LatticeSystem.Sub.map (castMat ℚ (eqInlOne ι κ)) S
abbrev aux21 (e : ι ≃ κ) (S : A.M.Sub ι) : A.M.Sub κ := LatticeSystem.Sub.map (eqOneZero ℚ e) S
abbrev aux51 (S : A.M.Sub ι) (S' : A.M.Sub κ) : A.M.Sub (ι ⊕ κ) := LatticeSystem.Sub.oplus S S'
abbrev aux10 (n : ℕ) (S : A.M.Sub ι) : A.M.Sub (ι × Fin n) := LatticeSystem.Sub.piProd fun _ : Fin n => S
end GlobalSystem

open GlobalSystem in
structure DegreeFn (A : GlobalSystem) where
  deg : ∀ {ι : Type} [Fintype ι], A.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι), A.Struct70 S → A.sumPrimesOfReal t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), A.Struct70 S → deg S ≤ 0
  oplus : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.Struct70 S → A.Struct70 S' →
    deg (aux51 S S') = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.Struct70 S → deg (aux21 e S) = deg S
  act : ∀ g {ι} [Fintype ι] (S : A.M.Sub ι), A.Struct70 S → deg ((A.act.hom g).app ι S) = deg S
  step : ∀ U ∈ A.fn143, -Real.binEntropy (FinSystem.dimOf U) ≤ deg U
  aux23 : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.Struct70 S →
    Function.Injective g.mulVec →
    deg S + A.fn119 g S - FinSystem.dimOf S * Real.log (supEqGtOneNatAbs g) - sumLogOne g ≤ deg (GlobalSystem.aux23 g S)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.Struct70 S →
    deg S + A.fn119 (eqInlOne ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤ deg (flat S) + deg (aux50 S)

end CoreLib
