module

public import Arithmetic.CoreLib.FieldSystem.FieldSystem
import Arithmetic.CoreLib.FinSystem.DimOfEqAppEqApp

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone
variable {K : Type} [Field K]

structure Pred2 (W : FieldSystem K) where
  M : FinSystem.{0} K
  φ : M.toLatticeSystem.Hom W.M.toLatticeSystem
  pred5 : FinSystem.FintypeSubDimOf φ
  F : VarPath CoordIdx → M.F
  map_F : ∀ x : VarPath CoordIdx, x.IsTame → FinSystem.fn101 φ (pred5 Unit) (F x) = W.F x
  act : FinSystem.SysAction (RenamingGroup CoordIdx) M
  map_act : ∀ g ι [Fintype ι] (S : M.Sub ι), φ.app ι ((act.hom g).app ι S) = (W.act.hom g).app ι (φ.app ι S)

namespace Pred2
variable {W : FieldSystem K} (b : Pred2 W)
theorem app_unit_step_eq_step {x : VarPath CoordIdx} (h : x.IsTame) (a : ℝ) : b.φ.app Unit ((b.F x).step a) = (W.F x).step a := by
  rw [← b.map_F x h, FinSystem.step_eq_app_unit]
theorem injective_pred_unit : Function.Injective (FinSystem.fn101 b.φ (b.pred5 Unit)) := (FinSystem.isometry4 _ _).injective
theorem totalOf : b.M.totalOf = 1 := b.pred5.totalOf.symm.trans W.mass
theorem aux68 (g : RenamingGroup CoordIdx) (x : VarPath CoordIdx) (a : ℝ) (h : x.IsTame) :
    (b.act.hom g).app Unit ((b.F x).step a) = (b.F (x.move g.1)).step a := b.pred5.injective2 <| by
  rw [b.map_act, b.app_unit_step_eq_step h, b.app_unit_step_eq_step (h.move g.2), W.aux68 g x a h]
theorem dimOf_eq_step_eq_dimOf_eq_step {x x' : VarPath CoordIdx} (h : x.IsTame) (h' : x'.IsTame) (a a' : ℝ) :
    FinSystem.dimOf (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') =
      FinSystem.dimOf (M := W.M) ((W.F x).step a ⊓ (W.F x').step a') := by
  rw [← b.pred5, b.φ.app_eq_app, b.app_unit_step_eq_step h, b.app_unit_step_eq_step h']
theorem eq26 : FinsetVarPathImp VarPath.IsTame b.F := fun I x x' h h' hc p q r hp hq hr a a' =>
  (b.dimOf_eq_step_eq_dimOf_eq_step h h' a a').trans (W.chain I x x' h h' hc p q r hp hq hr a a')
theorem eq_eq6 (x x' : VarPath CoordIdx) (h : x.IsTame) (h' : x'.IsTame) : ∃ p q r, ∀ a a',
    FinSystem.dimOf (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') = gaussianRealZeroOne p q r a a' := by
  simpa only [b.dimOf_eq_step_eq_dimOf_eq_step h h'] using W.normal x x' h h'
theorem rescaleBy (ξ : ℝ≥0) (x : VarPath CoordIdx) (hξ : ξ ≠ 0) (h : x.IsTame) : b.F (x.rescaleBy ξ) = ξ • b.F x :=
  b.injective_pred_unit <| by
    have plus : (x.rescaleBy ξ).IsTame := h.imp fun _ hI => hI.rescaleBy (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ))
    rw [FinSystem.smul_eq_smul42, b.map_F _ plus, b.map_F _ h, W.scale ξ x hξ h]
theorem add (I I' : Finset CoordIdx) (x x' : VarPath CoordIdx) (h : x.Tame I) (h' : x'.Tame I') (hd : Disjoint I I') :
    b.F (x.add x') = b.F x ⊞₂ b.F x' := b.injective_pred_unit <| by
  rw [FinSystem.eq551, b.map_F _ ⟨_, h.add h' hd⟩, b.map_F _ ⟨_, h⟩, b.map_F _ ⟨_, h'⟩, W.add I I' x x' h h' hd]
theorem lift (ϱ : ℝ≥0) (I : Finset CoordIdx) (x : VarPath CoordIdx) (h : x.Tame I) :
    b.F (x.lift ϱ I) = (ϱ • b.F (VarPath.F (ofCoords I))) ⊞₂ b.F x := b.injective_pred_unit <| by
  rw [FinSystem.eq551, FinSystem.smul_eq_smul42, b.map_F _ ⟨_, h.lift ϱ.coe_nonneg⟩, b.map_F _ ⟨I, VarPath.tame4 le_rfl⟩,
    b.map_F _ ⟨_, h⟩, W.lift ϱ I x h]
theorem dist_eq3 {x x' : VarPath CoordIdx} (h : x.IsTame) (h' : x'.IsTame) : dist (b.F x) (b.F x') = dist (W.F x) (W.F x') := by
  rw [← b.map_F x h, ← b.map_F x' h', (FinSystem.isometry4 _ _).dist_eq]
theorem aux67 (ϱ : ℝ≥0) (I : Finset CoordIdx) (x x' : VarPath CoordIdx) (h : x.Tame I) (h' : x'.Tame I) :
    dist (b.F (x.lift ϱ I)) (b.F (x'.lift ϱ I)) = dist (b.F x) (b.F x') := by
  rw [b.dist_eq3 ⟨_, h.lift ϱ.coe_nonneg⟩ ⟨_, h'.lift ϱ.coe_nonneg⟩, b.dist_eq3 ⟨_, h⟩ ⟨_, h'⟩,
    W.aux67 ϱ I x x' h h']
theorem dimOf_eq_iSup_eq {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) {y : κ → VarPath CoordIdx} (h : ∀ i, (y i).IsTame) (a : κ → ℝ) :
    FinSystem.dimOf (M := b.M) (⨆ i, LatticeSystem.Sub.along (fun r => v r i) ((b.F (y i)).step (a i))) =
      FinSystem.dimOf (M := W.M) (⨆ i, LatticeSystem.Sub.along (fun r => v r i) ((W.F (y i)).step (a i))) := by
  rw [← b.pred5, b.pred5.app_iSup_eq_iSup_app]
  simp only [b.φ.app_along_eq_app, b.app_unit_step_eq_step (h _)]
theorem power2 {m : ℕ} (c : FinImpFinset m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → VarPath CoordIdx) (a : κ → ℝ) (h : ∀ i j, (x i j).Tame (c.I j)) :
    FinSystem.dimOf (M := b.M) (⨆ i, LatticeSystem.Sub.along (fun r => v r i) ((b.F (c.pow (x i))).step (a i))) =
      FinSystem.dimOf (M := b.M) (⨆ i, LatticeSystem.Sub.along (fun r => v r i)
        ((b.F (VarPath.foldrAddTrivObj (List.ofFn (x i)))).step (a i))) := by
  rw [b.dimOf_eq_iSup_eq v fun i => (c.pow_isTame_and_foldrAdd (h i)).1, b.dimOf_eq_iSup_eq v fun i => (c.pow_isTame_and_foldrAdd (h i)).2, W.power c v x a h]

def eqEq22 : FieldSystem K where
  M := b.M
  mass := b.totalOf
  F := b.F
  act := b.act.toSysAction
  fintypeSubDimOf := b.act.dimOf
  aux68 := b.aux68
  chain := b.eq26
  normal := b.eq_eq6
  scale := b.rescaleBy
  add := b.add
  lift := b.lift
  aux67 := b.aux67
  power := b.power2
theorem pred_unit_smul_eq (g : RenamingGroup CoordIdx) (y : b.eqEq22.M.F) :
    FinSystem.fn101 b.φ (b.pred5 Unit) (g • y) = g • FinSystem.fn101 b.φ (b.pred5 Unit) y :=
  RFiltration.ext (funext fun a => b.map_act g Unit (y.step a))
theorem app_unit_eq2 : ∀ U ∈ W.fn143, ∃ V ∈ b.eqEq22.fn143, b.φ.app Unit V = U := by
  rintro _ ⟨x, a, h, rfl⟩
  exact ⟨(b.F x).step a, ⟨x, a, h, rfl⟩, b.app_unit_step_eq_step h a⟩
theorem exists_eq_univ {ι : Type} [Fintype ι] (h : ∀ S : b.M.Sub ι, b.φ.app ι S ∈ W.M.exists2 W.fn143 ι) :
    b.eqEq22.M.exists2 b.eqEq22.fn143 ι = Set.univ := Set.eq_univ_of_forall fun S ε hε => by
  obtain ⟨B, hB, d⟩ := h S ε hε
  obtain ⟨B', hB', rfl⟩ := FinSystem.struct_and_app_eq b.φ b.app_unit_eq2 hB
  exact ⟨B', hB', (b.pred5.spread S B').symm.trans_lt d⟩
end Pred2

theorem aux467 (W : FieldSystem K) :
    ∃ b : Pred2 W, ∀ (ι : Type) [Fintype ι], Set.range (b.φ.app ι) = W.M.exists2 W.fn143 ι := by
  have field39 : ∀ x : VarPath CoordIdx, ∃ y : (W.M.gen W.fn143).F, x.IsTame →
      FinSystem.fn101 (W.M.appEqOneMap_sup'Eq W.fn143) (FinSystem.fintypeSub_appEq Unit) y = W.F x := fun x => by
    by_cases h : x.IsTame
    · obtain ⟨y, hy⟩ := (FinSystem.range_appEq_fintypeSub_unit (M := W.M) (𝒰 := W.fn143)).ge
        fun a => FinSystem.mem_exists4 (.gen ⟨x, a, h, rfl⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose F hF using field39
  obtain ⟨act, hact⟩ := FinSystem.SysAction.aux228 (𝒰 := W.fn143) ⟨W.act, W.fintypeSubDimOf⟩
    fun g _ hU => FinSystem.mem_exists4 (FieldSystem.Struct70.actOn (.gen hU) g)
  exact ⟨⟨_, _, FinSystem.fintypeSub_appEq, F, hF, act, hact⟩, fun _ _ => FinSystem.range_appEq_app_eq⟩

end CoreLib.ModP
