module

public import Arithmetic.CoreLib.VarPathMemNamespace.VarPathMemNamespace
public import Arithmetic.CoreLib.Closed.AlongUnitEqGtOneEq

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace CoreLib

variable {N : Type} [Alphabet N] [DecidableEq N] {Q : VarPath N → Prop} {J f : ImpImpImpStructure N} {Δ : ℕ → ImpImpImpStructure N}
  {hQ : PlusImpIsTame Q} {h : StructUnitFintype Q J Δ} {hf : FintypeDecidableEqFintype Q J f} (W : (hf.eqTrivObjZero hQ h).Real)

namespace FintypeDecidableEqFintype
theorem eq_powerOf_sub_mem (l : VarPathMemNamespace Q) : W.U l = W.C.powerOf (-l.β) (W.U ⟨l.x, l.mem, 0⟩) := by
  rw [← W.eqPowerOfSub]
  exact congrArg W.U (by simp [FintypeDecidableEqFintype.eqTrivObjZero, VarPathMemNamespace.fn210])

theorem eq_gt_mem_and_eq_gt_eq {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → VarPathMemNamespace Q)
    (fn94 : (VarPathMemNamespace.eqGtEq6 v l).AndAnd Q) : LatticeSystem.Sub.fn46 v (fun i => W.U (l i)) ∈ W.C.L ρ ∧
      W.C.toSubUnitFintype.fn269 (LatticeSystem.Sub.fn46 v fun i => W.U (l i)) = f (VarPathMemNamespace.eqGtEq6 v l) := by
  have e : ∀ φ, W.C.toSubUnitFintype.fn269 (W.C.window φ (LatticeSystem.Sub.fn46 v fun i => W.U (l i))) = f ((VarPathMemNamespace.eqGtEq6 v l).window φ) :=
    fun φ => (W.value φ v l).trans (sub_eq_iff_eq_add.2 (VarPathMemNamespace.eq_eqGt_window_add φ v l))
  have hL := Closed2.mem45 (Closed2.mem60 v fun i => W.mem (l i))
    fun φ => (hf.field133.le_window hQ.zero fn94 φ).trans (e φ).ge
  exact ⟨hL, tendsto_nhds_unique ((Closed2.tendsto_eq_gt_window_atTop hL).congr e) (hf.tendsto_eq_gt_window hQ h fn94)⟩

theorem mem_unit3 (l : VarPathMemNamespace Q) : W.U l ∈ W.C.L Unit := by
  have := (eq_gt_mem_and_eq_gt_eq W 1 (fun _ : Unit => l) (ImpImp4.andAnd (fun _ => l.mem) _)).1
  rwa [LatticeSystem.Sub.one_matrix_unit_eq] at this

open Classical in
def zeroBotTheorem (x : VarPath N) : W.C.Sub Unit := if hx : Q x then W.U ⟨x, hx, 0⟩ else ⊥

theorem zeroBot_eq_zero {x : VarPath N} (hx : Q x) : zeroBotTheorem W x = W.U ⟨x, hx, 0⟩ := dite_eq_left hx

theorem zeroBot_trivObj_eq : zeroBotTheorem W VarPath.trivObj = W.C.o := (zeroBot_eq_zero W hQ.zero).trans W.eq72

theorem generalPosition_div_eq_gt : W.C.toSubUnitFintype.GeneralPosition fun p : {x // Q x} × ℝ => W.C.powerOf p.2 (zeroBotTheorem W p.1.1) := by
  refine ⟨fun p => Closed2.powerOf_mem _ (zeroBot_eq_zero W p.1.2 ▸ mem_unit3 W _), fun ι _ S hS ε hε => ?_⟩
  obtain ⟨e, he⟩ := W.gen.2 ι S hS ε hε
  obtain ⟨e', h6⟩ := AbsGenUnit.eval_eq_eval2 (V := fun p : {x // Q x} × ℝ => W.C.powerOf p.2 (zeroBotTheorem W p.1.1))
    (U := fun p : VarPathMemNamespace Q × ℝ => W.C.window p.2 (W.U p.1)) (fun p => by
      have := AbsGenUnit.eq481 (fun p : {x // Q x} × ℝ => W.C.powerOf p.2 (zeroBotTheorem W p.1.1)) (⟨p.1.x, p.1.mem⟩, -p.1.β)
        (⟨_, hQ.zero⟩, p.2)
      rwa [zeroBot_trivObj_eq, zeroBot_eq_zero W p.1.mem, ← eq_powerOf_sub_mem, ← LatticeSystem.Sub.pow_unit_eq2 W.C.o] at this) e
  exact ⟨e', h6 ▸ he⟩

def eqU_zeroEq : Closed2VarPathImp Q f where
  T := W.C
  U := zeroBotTheorem W
  U_zero := zeroBot_trivObj_eq W
  mem _ hx := zeroBot_eq_zero W hx ▸ W.mem _
  gen := generalPosition_div_eq_gt W
  value s hs := by
    have := (eq_gt_mem_and_eq_gt_eq W s.v (fun i => ⟨s.x i, hs.1 i, s.β i⟩) hs).2
    simp only [eq_powerOf_sub_mem W ⟨_, _, s.β _⟩, ← zeroBot_eq_zero] at this
    exact this
end FintypeDecidableEqFintype

end CoreLib
