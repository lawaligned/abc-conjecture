import Arithmetic.ExplicitBounds.NSGlobalSystemDegree.SubLogMul
import Arithmetic.CoreLib.Closed.AppOneTheoremOne
import Arithmetic.CoreLib.Closed.LimUnderAtTopEqGtPow
import Arithmetic.CoreLib.NSMemAnd.RelInclOfWindow

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSGlobalSystemDegree
open CoreLib CoreLib.GlobalSystem MetricCone

section Sec66
variable {T : Closed2} {Γ : Type} [Group Γ] (a : T.SysAction Γ) (g : Γ)

private theorem limUnder_app_eq_limUnder {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.limUnderAtTopEqGtPow (a.app g S) (a.app g n) = T.limUnderAtTopEqGtPow S n := by
  unfold Closed2.limUnderAtTopEqGtPow Closed2.fn248
  congr 1
  funext φ
  simp only [LatticeSystem.Sub.pow_unit_eq2]
  have hp := T.fintypeMemPowerOf (-φ) _ hS
  have hi := (T.C Unit).inf_mem hn hp
  rw [← a.powerOf g (-φ) S hS, ← a.aux41 g hn hp, a.rel g _ hi _ hS, a.rel g _ hS _ hi]

private theorem sup_eq_gt_app {α : Type} (s : Finset α) (f : α → T.Sub Unit)
    (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨(a.bot_bot g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩

private theorem window_app_eq_app (φ : ℝ) {S : T.Sub Unit} (hS : S ∈ T.C Unit) :
    T.window φ (a.app g S) = a.app g (T.window φ S) := by
  unfold Closed2.window
  rw [a.sup g _ hS _ (T.fintypeMemPowerOf _ _ Closed2.mem54), a.powerOf_pow_eq]

end Sec66

private theorem inclOf_mem_unit (A : GlobalSystem) (q : Nat.Primes) (S : A.M.Sub Unit) :
    A.inclOf q S ∈ (A.pl q).T.C Unit :=
  (A.fintypeSubMemAnd q S).1.1

private theorem inclOf_appUnit_smul_eq (A : GlobalSystem) (q : Nat.Primes) (g : RenamingGroup CoordIdx) (n : A.X q)
    (S : A.M.Sub Unit) : A.inclOfOneDef q (appUnitDef A g S) (g • n) = A.inclOfOneDef q S n := by
  unfold GlobalSystem.inclOfOneDef appUnitDef
  rw [← A.fintypeSubSysAction q g Unit S]
  exact limUnder_app_eq_limUnder (A.sysActionRenamingGroupCoordIdx q) g (inclOf_mem_unit A q S) ((A.pl q).T.fintypeLe Unit n.pt.2)

private theorem along_eqEq_eq_along (A : GlobalSystem) (q : Nat.Primes) (g : RenamingGroup CoordIdx) (y z : A.M.F) :
    A.along q (A.toFieldSystem.eqEq9 g y) (A.toFieldSystem.eqEq9 g z) = A.along q y z := by
  unfold GlobalSystem.along
  congr 1
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toFieldSystem.eqEq_eq_eqEq11]
  simp only [FieldSystem.eqEq_step_eq_app, ← map_inf, ← A.fintypeSubSysAction q g Unit]
  have h := sup_eq_gt_app (A.sysActionRenamingGroupCoordIdx q) g s (fun a => A.inclOf q (y.step a ⊓ z.step (c - a)))
    fun _ => inclOf_mem_unit A q _
  rw [h.1, (A.sysActionRenamingGroupCoordIdx q).rel g _ (inclOf_mem_unit A q _) _ h.2]

theorem globalSystem97 : GlobalSystemDegreeFnPrimesRenamingGroup := by
  intro A d q g n
  refine ⟨inclOf_appUnit_smul_eq A q g n, fun S hS => ?_, fun y hy => ?_, along_eqEq_eq_along A q g⟩
  · rw [def3, def3, inclOf_appUnit_smul_eq, appUnitDef, d.act g S hS]
  · rw [subLogMul, subLogMul, d.eqEq_eq5 g hy, (A.smul_eq_smul39 q g y y n).2]

private theorem relIncl_appUnit_eq_relIncl (A : GlobalSystem) (ℓ : Nat.Primes) (g : RenamingGroup CoordIdx) (φ : ℝ)
    (U U' : A.M.Sub Unit) :
    NSMemAnd.relInclOfWindow ℓ φ (appUnitDef A g U) (appUnitDef A g U') =
      NSMemAnd.relInclOfWindow ℓ φ U U' := by
  have hU' := inclOf_mem_unit A ℓ U'
  have hW : (A.pl ℓ).T.window φ (A.inclOf ℓ U') ∈ (A.pl ℓ).T.C Unit :=
    ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.fintypeMemPowerOf _ _ Closed2.mem54)
  unfold NSMemAnd.relInclOfWindow appUnitDef
  rw [← A.fintypeSubSysAction ℓ g Unit U, ← A.fintypeSubSysAction ℓ g Unit U', window_app_eq_app (A.sysActionRenamingGroupCoordIdx ℓ) g φ hU',
    (A.sysActionRenamingGroupCoordIdx ℓ).rel g _ (inclOf_mem_unit A ℓ U) _ hW]

theorem globalSystem : GlobalSystemRenamingGroupCoordIdx := fun A g m φ U U' =>
  Finset.sum_congr rfl fun ℓ _ => by rw [relIncl_appUnit_eq_relIncl]

end ExplicitBounds2.NSGlobalSystemDegree
