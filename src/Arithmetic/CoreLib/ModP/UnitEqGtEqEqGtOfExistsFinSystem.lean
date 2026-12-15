module

public import Arithmetic.CoreLib.ModP.Fbar
import Arithmetic.CoreLib.ModP.Tow696799DimOfSysAction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} (Fbar p)} {Γ : Type} [Group Γ]

theorem unit_eqGt_eq_eqGt_eq_gt_unit (a : SysAction Γ M) (V : M.F) (h : ∀ g, a.unit2 g V = V) :
    ∃ (N : FinSystem.{0} (Fbar p)) (d : FinSystem.FintypeSubImp M N) (V' : N.F) (b : SysAction Γ N), FinSystem.OppositeInner_Eq d V V' ∧
      (∀ g, b.unit2 g V' = V') ∧
      (∀ g (ι : Type) [Fintype ι] (S : M.Sub ι), (b.hom g).app ι (d.eq53 ι S) = d.eq53 ι ((a.hom g).app ι S)) ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        inner_ V (eqGtEq5 p C z s) ≤ ∑ v ∈ C, inner_ V (z v) → d.unit2 (eqGtEq5 p C z s) = eqGtEq5 p C (fun v => d.unit2 (z v)) s := by
  obtain ⟨D, 𝒰, N, U, V', b, hD, -, eq53, field157, fix, -⟩ := M.eq_top_or_eq3 V (NSDistEq.toF a) h
  exact ⟨N, _, V', NSDistEq.tow696799DimOfSysAction b, eq53, fix, fun g ι _ S => (field157 g ι S).symm, fun C z s hz =>
    NSDistEq.eq_gt_unit_eqGt C z s D U hD hz⟩
theorem unit_eqGt_eq_eqGt_of_exists_finSystem (V : M.F) :
    ∃ (N : FinSystem.{0} (Fbar p)) (d : FinSystem.FintypeSubImp M N) (V' : N.F), FinSystem.OppositeInner_Eq d V V' ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        inner_ V (eqGtEq5 p C z s) ≤ ∑ v ∈ C, inner_ V (z v) → d.unit2 (eqGtEq5 p C z s) = eqGtEq5 p C (fun v => d.unit2 (z v)) s := by
  obtain ⟨N, d, V', -, eq53, -, -, bot⟩ := unit_eqGt_eq_eqGt_eq_gt_unit (NSDistEq.tow696799DimOfSysAction (FinSystem.SysAction.triv Unit M)) V fun _ => rfl
  exact ⟨N, d, V', eq53, bot⟩

end CoreLib.ModP
