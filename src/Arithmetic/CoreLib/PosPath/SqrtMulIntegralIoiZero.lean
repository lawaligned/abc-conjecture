module

public import Arithmetic.CoreLib.ModularVal.ZeroLeRel
public import Arithmetic.CoreLib.Convexity.GeodPtEqGeodPt
import Arithmetic.CoreLib.IntegrableOnEqGtAdd

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

@[ext] structure PosPath (L : Type*) [Lattice L] [ShiftLattice L] where
  pt : L
  chain : ∀ s, 0 ≤ s → pt ≤ ShiftLattice.shift s pt
  field160 : IntegrableOn (fun r => ModularVal.rel pt (ShiftLattice.shift r ShiftLattice.base)) (Set.Ioi 0)
  field158 : IntegrableOn (fun r => ModularVal.rel ShiftLattice.base (ShiftLattice.shift r pt)) (Set.Ioi 0)
namespace PosPath
variable {L : Type*} [Lattice L] [ShiftLattice L]
def fn87 (F G : PosPath L) (r : ℝ) : ℝ := ModularVal.rel F.pt (ShiftLattice.shift r G.pt)
def sqrtMulIntegralIoiZero (F G : PosPath L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (fn87 F G r + fn87 G F r))
theorem integrableOn_eq_gt_rel_base_shift_base : IntegrableOn
    (fun r => ModularVal.rel (ShiftLattice.base : L) (ShiftLattice.shift r ShiftLattice.base)) (Set.Ioi 0) :=
  integrableOn_zero.congr_fun (fun r hr => (ModularVal.rel2 (ShiftLattice.zeroLeImpBaseLe r (le_of_lt hr))).symm)
    measurableSet_Ioi
def o : PosPath L := ⟨ShiftLattice.base, ShiftLattice.zeroLeImpBaseLe, integrableOn_eq_gt_rel_base_shift_base, integrableOn_eq_gt_rel_base_shift_base⟩
def fn269 (F : PosPath L) : ℝ := val F.pt
end PosPath
namespace ShiftLattice
variable {L : Type*} [Lattice L] [ShiftLattice L]
theorem shift_zero_eq (a : L) : shift 0 a = a := (shift 0).injective (by rw [← shift_add, add_zero])
theorem shift_sub_shift_eq (s : ℝ) (a : L) : shift (-s) (shift s a) = a := by rw [← shift_add, neg_add_cancel, shift_zero_eq]
theorem shift_eq_shift (s t : ℝ) (a : L) : shift s (shift t a) = shift t (shift s a) := by
  rw [← shift_add, ← shift_add, add_comm]
theorem rel_shift_eq_rel (s : ℝ) (a b : L) : ModularVal.rel (shift s a) (shift s b) = ModularVal.rel a b := by
  simp only [ModularVal.rel, ← OrderIso.map_inf, shiftEqAdd]; ring
theorem zero_le56 : 0 ≤ rank L := by
  have := ModularVal.le79 (zeroLeImpBaseLe (L := L) 1 zero_le_one)
  rw [shiftEqAdd] at this; linarith
end ShiftLattice
namespace PosPath
variable {L : Type*} [Lattice L] [ShiftLattice L]
theorem monotone_eq_gt_shift2 (F : PosPath L) : Monotone fun s => ShiftLattice.shift s F.pt := fun s t h => by
  have := (ShiftLattice.shift s).monotone (F.chain (t - s) (sub_nonneg.2 h))
  rwa [← ShiftLattice.shift_add, add_sub_cancel] at this
private theorem antitone_eq_gt_rel (a : L) (G : PosPath L) : Antitone fun r => ModularVal.rel a (ShiftLattice.shift r G.pt) :=
  fun _ _ h => ModularVal.rel_le_rel3 a (G.monotone_eq_gt_shift2 h)
theorem integrableOn_eq_gt_rel_shift_base_ioi (s : ℝ) (F : PosPath L) :
    IntegrableOn (fun r => ModularVal.rel (ShiftLattice.shift s F.pt) (ShiftLattice.shift r ShiftLattice.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => ModularVal.rel ShiftLattice.base (ShiftLattice.shift r (ShiftLattice.shift s F.pt))) (Set.Ioi 0) := by
  constructor
  · refine (integrableOn_eq_gt_add (antitone_eq_gt_rel F.pt o) F.field160 (-s)).congr_fun (fun r _ => ?_)
      measurableSet_Ioi
    refine (ShiftLattice.rel_shift_eq_rel s _ _).symm.trans ?_
    rw [← ShiftLattice.shift_add, add_add_neg_cancel'_right]
    rfl
  · simpa only [← ShiftLattice.shift_add] using integrableOn_eq_gt_add (antitone_eq_gt_rel _ F) F.field158 s
def shift (s : ℝ) (F : PosPath L) : PosPath L where
  pt := ShiftLattice.shift s F.pt
  chain t ht := by rw [ShiftLattice.shift_eq_shift]; exact (ShiftLattice.shift s).monotone (F.chain t ht)
  field160 := (integrableOn_eq_gt_rel_shift_base_ioi s F).1
  field158 := (integrableOn_eq_gt_rel_shift_base_ioi s F).2
@[simp] theorem shift_eq2 (s : ℝ) (F : PosPath L) : (F.shift s).pt = ShiftLattice.shift s F.pt := rfl
@[simp] theorem posPath_eq_base : (o : PosPath L).pt = ShiftLattice.base := rfl
theorem shift_eq_add_mul (s : ℝ) (F : PosPath L) : (F.shift s).fn269 = F.fn269 + s * ShiftLattice.rank L := ShiftLattice.shiftEqAdd s F.pt
theorem integrableOn_eq_gt_rel2 {F G : PosPath L} {a : L} (h₁ : F.pt ≤ a) (h₂ : a ≤ G.pt) :
    IntegrableOn (fun r => ModularVal.rel a (ShiftLattice.shift r ShiftLattice.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => ModularVal.rel ShiftLattice.base (ShiftLattice.shift r a)) (Set.Ioi 0) := by
  have back : ∀ r, ModularVal.rel ShiftLattice.base (ShiftLattice.shift r a) = ModularVal.rel (ShiftLattice.shift (-r) o.pt) a :=
    fun r => by rw [← ShiftLattice.rel_shift_eq_rel (-r), ShiftLattice.shift_sub_shift_eq, posPath_eq_base]
  have anti : Antitone fun r => ModularVal.rel ShiftLattice.base (ShiftLattice.shift r a) := fun r r' h => by
    simpa only [back] using ModularVal.rel_le_rel7 (o.monotone_eq_gt_shift2 (neg_le_neg h)) a
  exact ⟨G.field160.mono_nonneg (antitone_eq_gt_rel a o).measurable.aestronglyMeasurable
      (.of_forall fun _ => ModularVal.zero_le_rel _ _) (.of_forall fun _ => ModularVal.rel_le_rel7 h₂ _),
    F.field158.mono_nonneg anti.measurable.aestronglyMeasurable (.of_forall fun _ => ModularVal.zero_le_rel _ _)
      (.of_forall fun r => ModularVal.rel_le_rel3 _ ((ShiftLattice.shift r).monotone h₁))⟩
variable {L' : Type*} [Lattice L'] [ShiftLattice L']
def eqChainEq (f : L → L') (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b) (fn94 : ∀ a, val (f a) = val a)
    (hs : ∀ s a, f (ShiftLattice.shift s a) = ShiftLattice.shift s (f a)) (hb : f ShiftLattice.base = ShiftLattice.base)
    (F : PosPath L) : PosPath L' where
  pt := f F.pt
  chain s h := by rw [← hs, ← inf_eq_left, ← hi, inf_eq_left.2 (F.chain s h)]
  field160 := by simpa only [← hb, ← hs, ModularVal.rel, ← hi, fn94] using F.field160
  field158 := by simpa only [← hb, ← hs, ModularVal.rel, ← hi, fn94] using F.field158
end PosPath

end CoreLib
