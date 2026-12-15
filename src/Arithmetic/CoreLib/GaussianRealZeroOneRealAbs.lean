module

public import Arithmetic.CoreLib.ISupAlongEq
public import Arithmetic.CoreLib.CastMat

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : FinSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def ExistsEqOne [DecidableEq ρ] (v : Matrix ρ κ ℤ) : Prop := ∀ j, ∃ i, ∀ j', v j' i = if j' = j then 1 else 0

def dimOfEqGt (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  FinSystem.dimOf (iSupAlongEq v fun i => (y i).step (b - β i)) - if b < 0 then (Fintype.card ρ : ℝ) else 0
def fn254 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : ℝ := ∫ b, dimOfEqGt v y β b

theorem iSup_eq_castMat (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) : iSupAlongEq v U = LatticeSystem.Sub.fn46 (castMat K v) U :=
  (FinSystem.sub_eq_iSup_along (castMat K v) U).symm

def gaussianRealZeroOneRealAbs (d b : ℝ) : ℝ := (ProbabilityTheory.gaussianReal 0 1).real {z | b ≤ d * z}

def oneStepCoreLib {A : Type} (y : A → M.F) (p : A × ℝ) : M.Sub Unit := (y p.1).step p.2

end CoreLib
