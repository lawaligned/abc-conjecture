module

public import Arithmetic.CoreLib.FieldSystem.FieldSystem

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

namespace RFiltration
variable {L L' : Type*} [ValLattice L] [ValLattice L'] (f : L →o L') (fn94 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

def StepEqStepVariableTheorem (x y : RFiltration L) : Prop := ∀ a b, val (f (x.step a) ⊓ f (y.step b)) = val (x.step a ⊓ y.step b)

variable {f}
theorem StepEqStepVariableTheorem.dist_eq_dist10 {x y : RFiltration L} (h : StepEqStepVariableTheorem f x y) :
    dist (pushforward f fn94 ht x) (pushforward f fn94 ht y) = dist x y := by
  have h' : ∀ a b, val (f (y.step a) ⊓ f (x.step b)) = val (y.step a ⊓ x.step b) := fun a b => by
    rw [inf_comm, h b a, inf_comm]
  simp only [dist_eq_sqrt_mul_integral_ioi_zero, fn87, ModularVal.rel, pushforward_step_eq_step, fn94, h _ _, h']

theorem StepEqStepVariableTheorem.pushforward_eq_pushforward {x y : RFiltration L} (h : StepEqStepVariableTheorem f x y) :
    pushforward f fn94 ht (x ⊞₂ y) = pushforward f fn94 ht x ⊞₂ pushforward f fn94 ht y :=
  pushforward_eq_pushforward3 f fn94 ht (h.dist_eq_dist10 fn94 ht)

include fn94 ht in
theorem StepEqStepVariableTheorem.smul8 {x y : RFiltration L} (h : StepEqStepVariableTheorem f x y) (t : ℝ≥0) : StepEqStepVariableTheorem f (t • x) y := fun a b => by
  rcases eq_or_ne t 0 with rfl | ne
  · rw [smul_eq11, rescaleBy_zero_eq_const_zero, const_rFiltration_step_eq_le_top_bot]
    split_ifs
    · rw [ht, top_inf_eq, top_inf_eq, fn94]
    · rw [bot_eq_bot4 f fn94, bot_inf_eq, bot_inf_eq, ValLattice.val_bot, ValLattice.val_bot]
  · rw [smul_step_step ne, h]
end RFiltration

namespace FieldSystem
variable {K K' : Type} [Field K] [Field K'] (A : FieldSystem K)

structure DimOfEqDimOf (N : FinSystem.{0} K') (f : A.M.Sub Unit →o N.Sub Unit) (b : FinSystem.SysAction (RenamingGroup CoordIdx) N) : Prop where
  dimOf : ∀ S, FinSystem.dimOf (f S) = FinSystem.dimOf S
  top : f ⊤ = ⊤
  act : ∀ g S, (b.hom g).app Unit (f S) = f ((A.act.hom g).app Unit S)
  pair : ∀ x x' : VarPath CoordIdx, x.IsTame → x'.IsTame → RFiltration.StepEqStepVariableTheorem f (A.F x) (A.F x')
  power : ∀ {m} (c : FinImpFinset m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K')
    (x : κ → Fin m → VarPath CoordIdx) (a : κ → ℝ), (∀ i j, (x i j).Tame (c.I j)) →
    FinSystem.dimOf (M := N) (⨆ i, LatticeSystem.Sub.along (fun r => v r i) (f ((A.F (c.pow (x i))).step (a i)))) =
      FinSystem.dimOf (M := N) (⨆ i, LatticeSystem.Sub.along (fun r => v r i)
        (f ((A.F (VarPath.foldrAddTrivObj (List.ofFn (x i)))).step (a i))))

variable {A} {N : FinSystem.{0} K'} {f : A.M.Sub Unit →o N.Sub Unit} {b : FinSystem.SysAction (RenamingGroup CoordIdx) N} (h : A.DimOfEqDimOf N f b)

def DimOfEqDimOf.eqEq22 : FieldSystem K' where
  M := N
  mass := by rw [FinSystem.totalOf, ← h.top, h.dimOf, ← A.mass, FinSystem.totalOf]
  F x := RFiltration.pushforward f h.dimOf h.top (A.F x)
  act := b.toSysAction
  fintypeSubDimOf := b.dimOf
  aux68 g x a hx := (h.act g _).trans (congrArg f (A.aux68 g x a hx))
  chain I x x' hx hx' hc p q r hp hq hr a a' :=
    (h.pair x x' hx hx' a a').trans (A.chain I x x' hx hx' hc p q r hp hq hr a a')
  normal x x' hx hx' :=
    let ⟨p, q, r, e⟩ := A.normal x x' hx hx'
    ⟨p, q, r, fun a a' => (h.pair x x' hx hx' a a').trans (e a a')⟩
  scale ξ x hξ hx := by rw [A.scale ξ x hξ hx, RFiltration.pushforward_smul_eq_smul]
  add I I' x x' hx hx' hd := by rw [A.add I I' x x' hx hx' hd, (h.pair x x' ⟨I, hx⟩ ⟨I', hx'⟩).pushforward_eq_pushforward]
  lift ϱ I x hx := by
    rw [A.lift ϱ I x hx, ((h.pair _ x ⟨I, VarPath.tame4 le_rfl⟩ ⟨I, hx⟩).smul8 h.dimOf h.top ϱ).pushforward_eq_pushforward,
      RFiltration.pushforward_smul_eq_smul]
  aux67 ϱ I x x' hx hx' := by
    rw [(h.pair _ _ ⟨I, hx.lift ϱ.coe_nonneg⟩ ⟨I, hx'.lift ϱ.coe_nonneg⟩).dist_eq_dist10 h.dimOf h.top,
      (h.pair x x' ⟨I, hx⟩ ⟨I, hx'⟩).dist_eq_dist10 h.dimOf h.top,
      A.aux67 ϱ I x x' hx hx']
  power := h.power

end FieldSystem

end CoreLib
