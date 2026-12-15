module

public import Arithmetic.CoreLib.PosPath.DistShiftPowEq

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace CoreLib
namespace PosPath
open ShiftLattice
variable {L : Type*} [Lattice L] [ShiftLattice L]

private theorem integrableOn_eq_gt_shift (F H : PosPath L) :
    IntegrableOn (fun β => val (ShiftLattice.shift β F.pt) - val (H.pt ⊓ ShiftLattice.shift β F.pt)) (Iic 0) := by
  have h : IntegrableOn (fn87 F H) (Ioi (-0)) := by rw [neg_zero]; exact integrableOn_ioi_zero3 F H
  refine (integrableOn_Iic_iff_integrableOn_Iio).2 (h.comp_neg_Iio.congr_fun (fun β _ => ?_) measurableSet_Iio)
  have back : ShiftLattice.shift β (ShiftLattice.shift (-β) H.pt) = H.pt := by
    rw [← shift_add, add_neg_cancel, shift_zero_eq]
  dsimp only
  rw [fn87, ← rel_shift_eq_rel β, back, ModularVal.rel, inf_comm]

theorem dist_pow_sub_dist (F H H' : PosPath L) : (dist F H' ^ 2 - dist F H ^ 2) / 2 =
    ∫ β, (val (H.pt ⊓ ShiftLattice.shift β F.pt) - val (H'.pt ⊓ ShiftLattice.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0) := by
  have high : ∀ H : PosPath L, IntegrableOn (fun β => val H.pt - val (H.pt ⊓ ShiftLattice.shift β F.pt)) (Ioi 0) :=
    fun H => integrableOn_ioi_zero3 H F
  have e₁ : EqOn (fun β => (val (ShiftLattice.shift β F.pt) - val (H'.pt ⊓ ShiftLattice.shift β F.pt)) -
      (val (ShiftLattice.shift β F.pt) - val (H.pt ⊓ ShiftLattice.shift β F.pt)))
      (fun β => val (H.pt ⊓ ShiftLattice.shift β F.pt) - val (H'.pt ⊓ ShiftLattice.shift β F.pt) -
        if 0 < β then val H.pt - val H'.pt else 0) (Iic 0) := fun β hβ => by
    simp only [ite_eq_right (not_lt.2 (mem_Iic.1 hβ))]
    ring
  have e₂ : EqOn (fun β => (val H'.pt - val (H'.pt ⊓ ShiftLattice.shift β F.pt)) -
      (val H.pt - val (H.pt ⊓ ShiftLattice.shift β F.pt)))
      (fun β => val (H.pt ⊓ ShiftLattice.shift β F.pt) - val (H'.pt ⊓ ShiftLattice.shift β F.pt) -
        if 0 < β then val H.pt - val H'.pt else 0) (Ioi 0) := fun β hβ => by
    simp only [ite_eq_left (mem_Ioi.1 hβ)]
    ring
  rw [← intervalIntegral.integral_Iic_add_Ioi
      (((integrableOn_eq_gt_shift F H').sub (integrableOn_eq_gt_shift F H)).congr_fun e₁ measurableSet_Iic)
      (((high H').sub (high H)).congr_fun e₂ measurableSet_Ioi),
    ← setIntegral_congr_fun measurableSet_Iic e₁, ← setIntegral_congr_fun measurableSet_Ioi e₂,
    integral_sub (integrableOn_eq_gt_shift F H') (integrableOn_eq_gt_shift F H), integral_sub (high H') (high H), sub_div,
    dist_pow_div_eq, dist_pow_div_eq]
  ring

end PosPath
end CoreLib
