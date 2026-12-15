module

public import Arithmetic.CoreLib.JetTheory.ExistsAtSingleOne
import Arithmetic.CoreLib.JetTheory.MapEqGtEqZero

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP
variable {p m : ℕ} [Fact p.Prime] {Ω : FinSystem.{0} (Fbar p)} {κ : ℝ} (X : ActSysActionStruct m Ω κ) {ι : Type}

namespace ActSysActionStruct
def mapEqGtZeroOne (D : ℕ) (𝔴 : List (VecPow p m × Fbar p)) : carrierEqAbs (Ω.Sub Unit) := (𝔴.map fun l => X.fn231 0 l.1 D l.2).prod
def powerOf (D : ℕ) (𝔴 : List (VecPow p m × Fbar p)) : Ω.F := X.mapEqGtZeroOne D 𝔴 • X.ζ (fn287 (basisVec 0))
abbrev _root_.CoreLib.JetTheory.listVecPowImp (p m : ℕ) [Fact p.Prime] (ι : Type) := List (VecPow p m × (ι → Fbar p))
def _root_.CoreLib.JetTheory.listVecPowImp.at (𝔴 : listVecPowImp p m ι) (i : ι) : List (VecPow p m × Fbar p) := 𝔴.map fun l => (l.1, l.2 i)
def defEqPowerOf (𝔴 : listVecPowImp p m ι) (D : ℕ) (i : ι) : carrierEqAbs (Ω.Sub Unit) := X.mapEqGtZeroOne D (𝔴.at i)
def powerOfTheoremDefEq (𝔴 : listVecPowImp p m ι) (D : ℕ) (i : ι) : Ω.F := X.powerOf D (𝔴.at i)
theorem defEq_add_eq_defEq (𝔴 h6 : listVecPowImp p m ι) (D : ℕ) (i : ι) : X.defEqPowerOf (𝔴 ++ h6) D i = X.defEqPowerOf 𝔴 D i * X.defEqPowerOf h6 D i := by
  simp [defEqPowerOf, mapEqGtZeroOne, listVecPowImp.at]
theorem powerOf_add_eq_defEq (𝔴 h6 : listVecPowImp p m ι) (D : ℕ) (i : ι) : X.powerOfTheoremDefEq (𝔴 ++ h6) D i = X.defEqPowerOf 𝔴 D i • X.powerOfTheoremDefEq h6 D i := by
  rw [powerOfTheoremDefEq, powerOfTheoremDefEq, powerOf, powerOf, ← mul_smul, ← defEqPowerOf, ← defEqPowerOf, defEq_add_eq_defEq]
theorem powerOf_listVec_eq_basisVec (D : ℕ) (i : ι) : X.powerOfTheoremDefEq ([] : listVecPowImp p m ι) D i = X.ζ (fn287 (basisVec 0)) := one_smul _ _

def _root_.CoreLib.JetTheory.mapEqGtBasisVecOne (p m : ℕ) [Fact p.Prime] (𝔞 : List (ℕ × (ι → Fbar p))) : listVecPowImp p m ι := 𝔞.map fun l => (basisVec l.1, l.2)
section
variable {𝔞 arg29 : List (ℕ × (ι → Fbar p))} (nd : (𝔞.map Prod.fst).Nodup) (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0)
include nd h0
open Classical in
theorem existsAt_powerOf_mapEq_eq : ExistsAtTopDiv p (X.powerOfTheoremDefEq (mapEqGtBasisVecOne p m 𝔞)) fun D i =>
    eqMapEndOne (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.singleOneTheoremImpEq l.1).tor p D (Units.mk0 _ h)).prod •
      X.ζ (fn287 (basisVec 0 + (𝔞.map fun l => if l.2 i = 0 then 0 else basisVec l.1).sum)) := by
  change ExistsAtTopDiv p _ (NSAddLapplyMem.rhs X 𝔞)
  induction 𝔞 with
  | nil => exact ExistsAtTopDiv.aux409 fun D i => by simp [mapEqGtBasisVecOne, powerOf_listVec_eq_basisVec, NSAddLapplyMem.rhs, NSAddLapplyMem.mapEqGtEqZero, NSAddLapplyMem.fn118]
  | cons l 𝔞 ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    have ih := (ih nd.2 fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')).smul fun D i => X.fn231 0 (basisVec l.1) D (l.2 i)
    have ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1 := fun l' hl' e => nd.1 (List.mem_map.2 ⟨l', hl', e⟩)
    refine (ExistsAtTopDiv.aux409 fun D i => ?_).trans (ih.trans (NSAddLapplyMem.existsAt_eq_gt_zero X h0 ha))
    simp [powerOfTheoremDefEq, powerOf, mapEqGtZeroOne, mapEqGtBasisVecOne, listVecPowImp.at, mul_smul]
theorem existsAt_powerOf_mapEq_powerOf (h : 𝔞.Perm arg29) : ExistsAtTopDiv p (X.powerOfTheoremDefEq (mapEqGtBasisVecOne p m 𝔞)) (X.powerOfTheoremDefEq (mapEqGtBasisVecOne p m arg29)) :=
  (X.existsAt_powerOf_mapEq_eq nd h0).trans ((ExistsAtTopDiv.aux409 (NSAddLapplyMem.rhs_eq_rhs2 X h)).trans
    (X.existsAt_powerOf_mapEq_eq ((h.map _).nodup_iff.1 nd) fun l hl => h0 l (h.mem_iff.2 hl)).symm)
theorem existsAt_singleOne_zero_powerOf_mapEq : ExistsAtTopNamespace (X.singleOneTheoremImpEq 0) p (X.powerOfTheoremDefEq (mapEqGtBasisVecOne p m 𝔞)) := (NSAddLapplyMem.existsAt_singleOne_zero_rhs X h0).existsAt2 (X.existsAt_powerOf_mapEq_eq nd h0).symm
end
end ActSysActionStruct

end CoreLib.JetTheory
