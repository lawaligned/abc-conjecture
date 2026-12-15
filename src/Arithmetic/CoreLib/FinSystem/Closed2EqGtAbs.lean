module

public import Arithmetic.CoreLib.ISupAlongEq
public import Arithmetic.CoreLib.CastMat
import Arithmetic.CoreLib.BotMemTop.JointProdJointRealEqGtOne
import Arithmetic.CoreLib.FinSystem.DimOfEqAppEqApp
import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.EqGtSupEq
import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {R : Type} [CommRing R]

structure LatticeSystem.Closed2 {M : LatticeSystem.{u} R} (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ 𝒲 ι
  inf : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊓ B ∈ 𝒲 ι
  sup : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊔ B ∈ 𝒲 ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ 𝒲 ι, A.map t ∈ 𝒲 κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ B ∈ 𝒲 κ, B.pullback t ∈ 𝒲 ι
theorem LatticeSystem.closed2_eq_gt_abs {M : LatticeSystem.{u} R} (𝒰 : Set (M.Sub Unit)) : LatticeSystem.Closed2 fun ι _ => {S | LatticeSystem.Struct70 𝒰 ι S} :=
  ⟨fun ι _ => .bot ι, fun _ hA _ hB => .inf hA hB, fun _ hA _ hB => .sup hA hB, fun t _ h => .map t h,
    fun t _ h => .comap t h⟩
theorem FinSystem.closed2_eq_gt_exists {M : FinSystem.{u} R} (𝒰 : Set (M.Sub Unit)) : LatticeSystem.Closed2 fun ι _ => M.exists2 𝒰 ι := by
  have lift : ∀ {ι : Type} [Fintype ι] {A : M.Sub ι}, A ∈ M.exists2 𝒰 ι ↔ ∃ B, (M.appEqOneMap_sup'Eq 𝒰).app ι B = A :=
    (M.mem_range_appEq_app 𝒰).symm
  refine ⟨fun ι _ => lift.2 ⟨⊥, LatticeSystem.Hom.appBotEqBot _⟩, fun _ hA _ hB => ?_, fun _ hA _ hB => ?_, fun t _ hA => ?_,
    fun t _ hA => ?_⟩ <;> obtain ⟨A, rfl⟩ := lift.1 hA
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, LatticeSystem.Hom.app_eq_app _ A B⟩
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, LatticeSystem.Hom.appEqApp2 _ A B⟩
  · exact lift.2 ⟨_, LatticeSystem.Hom.fintypeMatrix2 _ t A⟩
  · exact lift.2 ⟨_, LatticeSystem.Hom.fintypeMatrix3 _ t A⟩

namespace LatticeSystem.Closed2
variable {M : LatticeSystem.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : LatticeSystem.Closed2 𝒲)
include c
private theorem top (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix ι ι R) _ (c.bot ι)
private theorem piProd {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι} (h : ∀ j, A j ∈ 𝒲 ι) :
    LatticeSystem.Sub.piProd A ∈ 𝒲 (ι × J) := by
  rw [LatticeSystem.Sub.piProd_eq_inf_eq]
  exact Finset.inf_induction (c.top _) c.inf fun j _ => c.comap _ _ (h j)
private def fn77 : Sublattice (M.Sub Unit) := ⟨𝒲 Unit, fun _ a _ b => c.sup _ a _ b, fun _ a _ b => c.inf _ a _ b⟩
end LatticeSystem.Closed2

namespace LatticeSystem.Sub
variable {M : LatticeSystem.{u} R} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
private theorem mem_one_iff_eq_gt_mem_one2 {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.fn169 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr mem_piProd_one_iff_eq_gt (mem_pullback_one_iff_actOn_mem_one.trans ?_)
  rw [actOn_eq_gt Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact mem_piProd_one_iff_eq_gt
open Classical in
theorem eq_pullback (S : M.Sub ι) (T : M.Sub κ) :
    T.fn169 S = (S.fn169 T).pullback fun (p : ι × κ) (q : κ × ι) => if p = q.swap then 1 else 0 :=
  eq213 fun x => by
    refine Iff.trans ?_ mem_pullback_one_iff_actOn_mem_one.symm
    rw [actOn_eq_gt Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact mem_one_iff_eq_gt_mem_one2.trans (and_comm.trans (mem_one_iff_eq_gt_mem_one2 (x := fun k => x k.swap)).symm)
open Classical in
theorem eq_pow_pullback_unit (S : M.Sub ι) (U : M.Sub Unit) :
    S.fn169 U = (S ⊓ U.pow ι).pullback fun (i : ι) (p : ι × Unit) => if i = p.1 then 1 else 0 :=
  eq213 fun x => by
    refine Iff.trans ?_ mem_pullback_one_iff_actOn_mem_one.symm
    rw [actOn_eq_gt (fun i => (i, ())) _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact mem_one_iff_eq_gt_mem_one2.trans (and_congr ⟨fun h => h (), fun h _ => h⟩ (mem_one_iff_eq_gt_mem (x := fun i => x (i, ()))).symm)

private theorem piProd_eq_gt_eq_piProd_pow_unit (V : κ → M.Sub Unit) (U : M.Sub Unit) :
    (piProd fun i => V i ⊓ U) = piProd V ⊓ U.pow (Unit × κ) :=
  eq213 fun x => by
    simp only [mem_one_iff_mem_one_and_mem, mem_piProd_one_iff_eq_gt, mem_one_iff_eq_gt_mem, forall_and, Prod.forall]
    exact and_congr Iff.rfl ⟨fun h _ => h, fun h => h ()⟩
end LatticeSystem.Sub

namespace FinSystem
variable {M : FinSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem dimOf_eq_pullback_eq_dimOf (e : κ ≃ ι) (t : Matrix κ ι R) (h₁ : ∀ k, t k (e k) = 1)
    (h₀ : ∀ k i, i ≠ e k → t k i = 0) (X : M.Sub κ) : dimOf (M := M) (X.pullback t) = dimOf X := by
  have field49 : (X.pullback t).map t = X := LatticeSystem.Sub.eq213 fun y => by
    simp only [LatticeSystem.Sub.mem_map_one_iff_exists_mem_one, LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one, actOn_eq_gt e t h₁ h₀]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa using hy, by simp⟩⟩
  have ker : X.pullback t ⊓ LatticeSystem.Sub.pullback t ⊥ = ⊥ := bot_unique fun x hx => LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero.2 <| by
    have := LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero.1 (LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one.1 hx.2)
    rw [actOn_eq_gt e t h₁ h₀] at this
    exact funext fun i => by simpa using congrFun this (e.symm i)
  rw [dimOf_eq_dimOf_map t, field49, ker, dimOf_bot_sub_eq, add_zero]
open Classical in
private theorem dimOf_eq_dimOf_eq2 (S : M.Sub ι) (T : M.Sub κ) : dimOf (M := M) (T.fn169 S) = dimOf (M := M) (S.fn169 T) := by
  rw [LatticeSystem.Sub.eq_pullback]
  exact dimOf_eq_pullback_eq_dimOf (Equiv.prodComm ι κ) _ (fun k => by simp) (fun k i h => ite_eq_right fun e => h (by simp [e])) _
open Classical in
private theorem dimOf_eq_dimOf_eq (S : M.Sub ι) (U : M.Sub Unit) :
    dimOf (M := M) (S.fn169 U) = dimOf (M := M) (S ⊓ U.pow ι) := by
  rw [LatticeSystem.Sub.eq_pow_pullback_unit]
  exact dimOf_eq_pullback_eq_dimOf (Equiv.prodPUnit ι).symm _ (fun k => by simp)
    (fun k i h => ite_eq_right fun e => h (by simp [e])) _

end FinSystem

def FinSystem.Indep (M : FinSystem.{u} R) (𝒲 h6 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ h6 κ,
    FinSystem.dimOf (M := M) (S.fn169 T) = FinSystem.dimOf S * FinSystem.dimOf T

namespace FinSystem.Indep
variable {M : FinSystem.{u} R} {𝒲 h6 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ : Type} [Fintype ι]
  [Fintype ι'] [Fintype κ]
theorem symm (h : M.Indep 𝒲 h6) : M.Indep h6 𝒲 := fun T hT S hS => by
  rw [dimOf_eq_dimOf_eq2, h S hS T hT, mul_comm]
variable (h : M.Indep 𝒲 h6) (c : LatticeSystem.Closed2 𝒲) (c' : LatticeSystem.Closed2 h6)
include h c c'
theorem dimOf_eq_pow_eq_dimOf_mul_dimOf {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h6 Unit) :
    FinSystem.dimOf (M := M) (S ⊓ U.pow ι) = FinSystem.dimOf S * FinSystem.dimOf U := by
  rw [← dimOf_eq_dimOf_eq, h S hS U hU]
theorem eq_gt_eq_pow2 (v : Matrix ι κ R) {V : κ → M.Sub Unit} (hV : ∀ i, V i ∈ 𝒲 Unit) {U : M.Sub Unit}
    (hU : U ∈ h6 Unit) : LatticeSystem.Sub.fn46 v (fun i => V i ⊓ U) = LatticeSystem.Sub.fn46 v V ⊓ U.pow ι := by
  rw [LatticeSystem.Sub.eq_piProd_map_unit, LatticeSystem.Sub.eq_piProd_map_unit, LatticeSystem.Sub.piProd_eq_gt_eq_piProd_pow_unit]
  generalize (fun j (p : Unit × κ) => v j p.2 : Matrix ι (Unit × κ) R) = t
  have hS := c.piProd hV
  refine eq282 (le_inf (LatticeSystem.Sub.map_le_map2 t inf_le_left)
    ((LatticeSystem.Sub.map_le_map2 t inf_le_right).trans (LatticeSystem.Sub.pow_map_le_pow t U))) ?_
  have h₁ := dimOf_eq_dimOf_map (M := M) t (LatticeSystem.Sub.piProd V ⊓ U.pow _)
  rw [inf_right_comm, h.dimOf_eq_pow_eq_dimOf_mul_dimOf c c' hS hU, h.dimOf_eq_pow_eq_dimOf_mul_dimOf c c' (c.inf _ hS _ (c.comap t _ (c.bot ι))) hU,
    dimOf_eq_dimOf_map t (LatticeSystem.Sub.piProd V)] at h₁
  rw [h.dimOf_eq_pow_eq_dimOf_mul_dimOf c c' (c.map t _ hS) hU]
  linarith
private theorem botMem_eq_sub_unit : BotMemTop (L := M.Sub Unit) c.fn77 c'.fn77 :=
  ⟨c.bot _, c.top _, c'.bot _, c'.top _, fun U hU V hV => by
    simpa only [LatticeSystem.Sub.pow_unit_eq2, eq_dimOf] using h.dimOf_eq_pow_eq_dimOf_mul_dimOf c c' hU hV⟩
variable {y y' z z' : M.F} (hm : M.totalOf = 1) (hy : ∀ a, y.step a ∈ 𝒲 Unit) (hz : ∀ a, z.step a ∈ h6 Unit)
include hm hy hz
theorem joint_eq_joint_joint_map_eq (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ h6 Unit) :
    RFiltration.joint (y ⊞₂ z) (y' ⊞₂ z') = ((RFiltration.joint y y').prod (RFiltration.joint z z')).map fun p => p.1 + p.2 :=
  (h.botMem_eq_sub_unit c c').joint_eq_joint_joint_map_eq hy hz hy' hz'
theorem dist_pow_eq_dist_pow_add_dist (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ h6 Unit)
    (h0 : y.average = y'.average) : dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 :=
  (h.botMem_eq_sub_unit c c').dist_pow_eq_dist_pow_add_dist hy hz hy' hz' hm h0
end FinSystem.Indep

theorem FinsetDisjointImp.aux451 {N : Type} [Alphabet N] [DecidableEq N] {K : Type} [Field K] {M : FinSystem.{u} K}
    {Q : VarPath N → Prop} {F : VarPath N → M.F} (h : FinsetDisjointImp Q F) {I I' : Finset N} (hd : Disjoint I I') :
    M.Indep (fun ι _ => {S | LatticeSystem.Struct70 (absExistsAnd Q F I) ι S}) fun ι _ => {S | LatticeSystem.Struct70 (absExistsAnd Q F I') ι S} :=
  fun S hS T hT => h I I' hd S T hS hT

end CoreLib
