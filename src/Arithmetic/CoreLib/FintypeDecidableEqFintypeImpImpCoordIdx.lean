module

public import Arithmetic.CoreLib.FinSystemZeroMass.NonemptyCoordIdx
public import Arithmetic.CoreLib.TendstoEqGtIntegralOfExistsPow

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

def FinImpFintypeDecidableEq (f : ImpImpImpStructure CoordIdx) : Prop :=
  ∀ {m : ℕ} (c : FinImpFinset m) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → VarPath CoordIdx) (β : κ → ℝ), ExistsEqOne v → (∀ i j, (x i j).Tame (c.I j)) →
    f ⟨v, fun i => c.pow (x i), β⟩ = f ⟨v, fun i => VarPath.foldrAddTrivObj (List.ofFn (x i)), β⟩

structure Full extends CoordIdxImpCoordIdx where
  normal : ∀ x x' : VarPath CoordIdx, x.IsTame → x'.IsTame → ∃ p q r, ∀ a b,
    FinSystem.dimOf (M := M) ((F x).step a ⊓ (F x').step b) = gaussianRealZeroOne p q r a b
  finImp2 : FinImpFintypeDecidableEq J
  primeImpFinImp : ∀ ℓ, ℓ.Prime → FinImpFintypeDecidableEq (Δ ℓ)

namespace CoordIdxImpCoordIdx
variable (P : CoordIdxImpCoordIdx) (W : ℕ → FinsetImpPos) (𝒰 : Ultrafilter ℕ)
def FintypeDecidableEqFintypeImpImpCoordIdx (J : ImpImpImpStructure CoordIdx) (Δ : ℕ → ImpImpImpStructure CoordIdx) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : ImpImp4 CoordIdx ρ κ), s.AndAnd VarPath.IsTame →
    Tendsto (fun i => P.J (s.eqGtDefDefRescaleImpImp (W i).eqEq17)) 𝒰 (𝓝 (J s)) ∧
      ∀ ℓ : ℕ, ℓ.Prime → Tendsto (fun i => P.Δ ℓ (s.eqGtDefDefRescaleImpImp (W i).eqEq17)) 𝒰 (𝓝 (Δ ℓ s))
end CoordIdxImpCoordIdx

end CoreLib
