module

public import Arithmetic.CoreLib.Networks.TrivObjAbbrevZeroZero

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks.NSBotLeLe
open LatticeSystem LatticeSystem.Sub

variable {r : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)} {I : Finset BitIdx} {A : VarPathBitIdxImp r I}
  {ι σ : Type} [Fintype ι] [Fintype σ]

def eqMapEqCongrArg {C C' : Type} (f : C → C') : Tag C →o Tag C' :=
  ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem rel_eq_gt_zeroZero (ρ : ZeroImpSubUnitImp r) (ρ' : ZeroImpSubUnitImp A.r) (v : Matrix σ ι ℚ) {x : ι → VarPath BitIdx} (hx : ∀ i, field45 I (x i))
    (b : ι → ℝ) : ρ'.M.rel ((fn86 v fun i => zeroZeroEq ρ' (x i) 0 (b i)) ⊔ pow σ (fn272 ρ')) (pow σ (fn272 ρ')) =
      ρ.M.rel ((fn86 v fun i => zeroTrivObjZero ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨VarPath.trivObj, 0⟩))
        (pow σ (ρ.K ⟨VarPath.trivObj, 0⟩)) := by
  let val : Tag {y // field45 I y} →o Tag (VarPath BitIdx) := eqMapEqCongrArg Subtype.val
  let ρ₀ := ρ.pull val val
  let ρ₁ := ρ'.pull (eqMapEqCongrArg fun y : {y // field45 I y} => A.pc y) (eqMapEqCongrArg fun y : {y // field45 I y} => A.pr y)
  let k₀ : Tag {y // field45 I y} := ⟨⟨VarPath.trivObj, field_trivObj2 I⟩, 0⟩
  have steps := struct_unit_eq_gt2 v fun i => ρ₀.struct_unit_eq_gt_unit_zero ρ₁ k₀ (fun y => ⟨aux48 (x i) y, (hx i).aux48 y⟩) 0 (b i)
  have := ZeroImpSubUnitImp.Struct58.rel_eq_rel12 (c := 1) (fun b a m => (A.agree (val ∘ b) (val ∘ a) m (fun k => (b k).c.2)
    fun i => (a i).c.2).trans (one_mul _).symm) steps (struct_unit_eq_gt_pow k₀)
  rw [ENNReal.coe_one, one_mul] at this
  exact this

theorem dimOf_iSup_eq_gt_step_sub_eq {ρ : ZeroImpSubUnitImp r} (m : ZeroTrivObjZero ρ) (ρ' : ZeroImpSubUnitImp A.r) (v : Matrix σ ι ℤ) {x : ι → VarPath BitIdx}
    (hx : ∀ i, field45 I (x i)) (β₀ : ι → ℝ) (β : ℝ) :
    FinSystem.dimOf (iSupAlongEq v fun i => (m.F (x i)).step (β - β₀ i)) = relEqGtZero ρ' (v.map (↑)) x β₀ β := by
  have up : ∀ i, zeroTrivObjZero ρ (x i) 0 (β - β₀ i) ≤ ρ.U ⟨VarPath.trivObj, 0⟩ ⊔ ρ.K ⟨VarPath.trivObj, 0⟩ := fun i => by
    simpa only [aux_zero_eq_trivObj] using zero_le_zero3 ρ ⟨VarPath.trivObj, 0⟩ (aux48 (x i)) 0 (β - β₀ i)
  rw [relEqGtZero, eqGt8, rel_eq_gt_zeroZero ρ ρ' _ hx, ← dimOf_iSup_eq_gt_read_unit_eq m.W le_sup_right v (fun i => le_zero12 ρ _ _ _ _) up]
  simp only [fun i => m.step (x i) (hx i).1]

end CoreLib.Networks.NSBotLeLe
