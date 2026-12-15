module

public import Arithmetic.CoreLib.FinAddFinFinOption.OneSuccOne
public import Arithmetic.CoreLib.Counting.ZModDefExistsFin
import Arithmetic.CoreLib.FinAddFinFinOption.DistFamBoxOne

@[expose] public section

open Finset Filter Topology

namespace CoreLib

namespace finAddFinFinOption

def zeroFalseOne : Fin 4 → NS3 := ![(0, false), (1, false), (0, true), (1, true)]

def zeroFalseTheoremStruct (i : Fin 4) (b : Bool) : NS3 := zeroFalseOne (Counting.fn192 i b)

open NSPred11 in
private theorem pred_one_oneSucc_zeroFalse {g : ℕ} (s : Struct63 g) (i : Fin 4) :
    Pred28 (one2 (oneSuccOne s (zeroFalseTheoremStruct i false))) (one2 (oneSuccOne s (zeroFalseTheoremStruct i true))) ∨
      Pred28 (one2 (oneSuccOne s (zeroFalseTheoremStruct i true))) (one2 (oneSuccOne s (zeroFalseTheoremStruct i false))) := by
  fin_cases i <;> simp [Pred28, one2, oneSuccOne, zeroFalseTheoremStruct, zeroFalseOne, Counting.fn192] <;> omega

theorem sum_load_mul_dist (κ : ℕ) : ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → Plane)
    (hm : LabelledNetwork κ → Λ), Function.Injective pos ∧ (∀ i j, dist (pos (hm (i, true, j))) (pos (hm (i, false, j))) = κ) ∧
    (∀ p q, dist (pos p) (pos q) ≤ 4 * κ + 8) ∧
    ∀ h : ℕ, 0 < h → ∀ load : Struct63 (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) → ∃ π : Pred58 (κ * h) → Λ,
      ∑ s, ∑ i, load s i * dist (pos (π (oneSuccOne s (zeroFalseTheoremStruct i false)))) (pos (π (oneSuccOne s (zeroFalseTheoremStruct i true)))) ≤
        √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
      ∀ e, dist (pos (π (oneLastZero e))) (pos (hm (oneDivNatDef e))) ≤ 3 := by
  refine ⟨NSPred11.eq5 κ, inferInstance, inferInstance, fun p => NSPred11.fam p, fun e => ⟨_, NSPred11.eqEq_mem e⟩,
    NSPred11.injective_fam.comp Subtype.val_injective, NSPred11.dist3, fun p q => ?_, fun h hh load hl => ?_⟩
  · linarith [NSPred11.dist_fam_le_mul p.2 q.2]
  · obtain ⟨t, ht, x2⟩ := NSPred11.aux74 hh
      (fun w : Struct63 (κ * h) × Fin 4 => NSPred11.one2 (oneSuccOne w.1 (zeroFalseTheoremStruct w.2 false)))
      (fun w => NSPred11.one2 (oneSuccOne w.1 (zeroFalseTheoremStruct w.2 true))) (fun w => pred_one_oneSucc_zeroFalse w.1 w.2)
      (fun w => load w.1 w.2) fun w => hl w.1 w.2
    refine ⟨fun e => ⟨_, NSPred11.box_one_mem ht e⟩, ?_, fun e => ?_⟩
    · simpa only [Fintype.sum_prod_type] using x2
    · linarith [NSPred11.dist_fam_box_one ht e]

end finAddFinFinOption

end CoreLib
