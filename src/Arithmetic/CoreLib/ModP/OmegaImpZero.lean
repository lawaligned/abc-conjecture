module

public import Arithmetic.CoreLib.ModP.NrmPowLeNrm
public import Arithmetic.CoreLib.ModP.DistCondProjSmulOfRVOfExistsAbs
import Arithmetic.CoreLib.ModP.AlmostAllAddEqGt
import Arithmetic.CoreLib.ModP.Lemmas6

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone

variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n C₀ : ℕ} (hA : Struct65 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem struct_of_exists_omegaImp {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, OmegaImpPredImpAbs d n C₀ j a c → Struct56 d n C₀ j a' C' :=
  PosPath.one_one2 hA h₀ hj a'
theorem existsIs_of_exists_struct {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, Struct56 d n C₀ j a c → ExistsIsRatLam d n C₀ j a' C' :=
  PosPath.aux17 hA h₀ hj a'
theorem struct_of_exists_existsIs {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ExistsIsRatLam d n C₀ j a c → OmegaImpPredImpAbs d n C₀ j a c → Struct44 d n C₀ j a' C' :=
  PosPath.of_exists4 hA h₀ hj a'
theorem omegaImp_add_one_of_exists_struct {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, Struct44 d n C₀ j a c → OmegaImpPredImpAbs d n C₀ (j + 1) a' C' :=
  PosPath.add_one_of_exists hA h₀ hj a'
set_option linter.unusedSectionVars false in
theorem omegaImp_zero (a : ℕ) : OmegaImpPredImpAbs d n C₀ 0 a 0 :=
  PosPath.omegaImp_zero2 hA a

end CoreLib.ModP
