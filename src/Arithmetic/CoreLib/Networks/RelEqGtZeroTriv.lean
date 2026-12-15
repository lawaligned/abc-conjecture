module

public import Arithmetic.CoreLib.Networks.AuxMoveEqAux
public import Arithmetic.CoreLib.Networks.RelEqRel
import Arithmetic.CoreLib.Networks.StructUnitEqGt

@[expose] public section

noncomputable section
namespace CoreLib.Networks.NSAddTrivObj
open LatticeSystem.Sub

def eqMapEqCongrArg {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem rel_eq_gt_zeroTriv {r : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)} (h : MoveFintypeImp r) (ρ : ZeroImpSubUnitImp r) {ι σ : Type} [Fintype ι]
    [Fintype σ] (v : Matrix σ ι ℚ) {x : ι → VarPath BitIdx} (hx : ∀ i, (x i).PosPath) (b : ι → ℝ)
    {g : Equiv.Perm (Sample BitIdx)} (hg : IsRenaming g) :
    ρ.M.rel ((fn86 v fun i => zeroTrivObjZero ρ ((x i).move g) 0 (b i)) ⊔ pow σ (ρ.K ⟨VarPath.trivObj, 0⟩))
        (pow σ (ρ.K ⟨VarPath.trivObj, 0⟩)) =
      ρ.M.rel ((fn86 v fun i => zeroTrivObjZero ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨VarPath.trivObj, 0⟩))
        (pow σ (ρ.K ⟨VarPath.trivObj, 0⟩)) := by
  let val : Tag {y : VarPath BitIdx // y.PosPath} →o Tag (VarPath BitIdx) := eqMapEqCongrArg Subtype.val
  let one3 : Tag {y : VarPath BitIdx // y.PosPath} →o Tag (VarPath BitIdx) := eqMapEqCongrArg fun y => y.1.move g
  let k₀ : Tag {y : VarPath BitIdx // y.PosPath} := ⟨⟨VarPath.trivObj, (field_trivObj2 ∅).1⟩, 0⟩
  have steps := NSBotLeLe.struct_unit_eq_gt2 v fun i => (ρ.pull val val).struct_unit_eq_gt_unit_zero (ρ.pull one3 one3) k₀
    (fun y => ⟨aux48 (x i) y, aux_posPath (hx i) y⟩) 0 (b i)
  have statement_eq := ZeroImpSubUnitImp.Struct58.rel_eq_rel12 (c := 1) (fun b a m => (h.move (val ∘ b) (val ∘ a) m g (fun k => (b k).c.2)
    (fun i => (a i).c.2) hg).trans (one_mul _).symm) steps (NSBotLeLe.struct_unit_eq_gt_pow k₀)
  rw [ENNReal.coe_one, one_mul] at statement_eq
  refine Eq.trans ?_ statement_eq
  change _ = ρ.M.rel ((fn86 v fun i => ρ.zero3 ⟨VarPath.trivObj.move g, 0⟩ (fun y => (aux48 (x i) y).move g) 0 (b i)) ⊔
    pow σ (ρ.K ⟨VarPath.trivObj.move g, 0⟩)) (pow σ (ρ.K ⟨VarPath.trivObj.move g, 0⟩))
  simp only [move_eq, ← aux_move_eq_aux]

end CoreLib.Networks.NSAddTrivObj
