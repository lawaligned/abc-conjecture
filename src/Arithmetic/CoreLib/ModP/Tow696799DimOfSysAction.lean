module

public import Arithmetic.CoreLib.ModP.Fbar
public import Arithmetic.CoreLib.ModP.FrobLimitEqGtEqGtFrobLimitEq
public import Arithmetic.CoreLib.FinSystem.OppositeInner

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSDistEq
open MetricCone Convexity

section SysAction
variable {K : Type} [Field K] {M : FinSystem.{0} K} {Γ : Type} [Group Γ]
def toF (a : SysAction Γ M) : FinSystem.SysAction Γ M := ⟨a.toSysAction, a.dimOf⟩
def tow696799DimOfSysAction (a : FinSystem.SysAction Γ M) : SysAction Γ M := ⟨a.toSysAction, a.dimOf⟩
end SysAction

variable {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} (Fbar p)}
variable (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p))

theorem sum_mem_map_ptEmb_eq_invFun (f : M.F → ℝ) :
    ∑ v ∈ C.map (ptEmb (K := Fbar p) p), f (z (Function.invFun (ptEmb p) v)) = ∑ v ∈ C, f (z v) := by
  simp only [Finset.sum_map, Function.leftInverse_invFun (ptEmb (K := Fbar p) p).injective _]

theorem eq_gt_unit_eqGt {I : Type} {𝒰 : Ultrafilter I} (D : I → M.FinAddOne) {N : FinSystem.{0} (Fbar p)}
    (U : FinSystem.Struct29 𝒰 (fun i => (D i).eq53) N) {V : M.F}
    (hD : ∀ i j, (D i).c j = ⊤ ∨ (D i).c j = ⊥ ∨ ∃ t, (D i).c j = V.step t)
    (h : inner_ V (eqGtEq5 p C z s) ≤ ∑ v ∈ C, inner_ V (z v)) :
    (U.eq54 fun i => (D i).eq54).unit2 (eqGtEq5 p C z s) =
      eqGtEq5 p C (fun v => (U.eq54 fun i => (D i).eq54).unit2 (z v)) s :=
  eq_gt_unit_frobLimit p _ _ _ D U hD (h.trans_eq (sum_mem_map_ptEmb_eq_invFun C z (inner_ V)).symm)

theorem unit_eqGt_eq_eqGt {I : Type} {𝒰 : Ultrafilter I} {P : I → FinSystem.{0} (Fbar p)} {N : FinSystem.{0} (Fbar p)}
    (U : FinSystem.Struct29 𝒰 P N) (d : ∀ i, FinSystem.FintypeSubImp M (P i))
    (h : ∀ᶠ i in (𝒰 : Filter I), (d i).unit2 (eqGtEq5 p C z s) = eqGtEq5 p C (fun v => (d i).unit2 (z v)) s) :
    (U.eq54 d).unit2 (eqGtEq5 p C z s) = eqGtEq5 p C (fun v => (U.eq54 d).unit2 (z v)) s := by
  simp only [U.unit_eq_unit6]
  refine ((U.clsEqEqEqMap_sup'Eq Unit).eq470 h).trans (frobLimit_eq_gt_eq_gt_frobLimit_eq p _ _ U (fun i => (d i).totalOf.le)
    (fun v i => (d i).unit2 (z (Function.invFun (ptEmb p) v))) fun v _ => FinSystem.Struct29.gtZero_eq_gt_unit _ _).symm

end CoreLib.ModP.NSDistEq
