module

public import Arithmetic.CoreLib.PosPath.SqrtMulIntegralIoiZero
import Arithmetic.CoreLib.IntegrableOnEqGtAdd
import Arithmetic.CoreLib.ConvexOnUniv

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace CoreLib
namespace PosPath
open ModularVal ShiftLattice
variable {L : Type*} [Lattice L] [ShiftLattice L] (F G H : PosPath L)

theorem zero_le61 (r : ℝ) : 0 ≤ fn87 F G r := zero_le_rel _ _

theorem antitone7 : Antitone (fn87 F G) := fun _ _ h => rel_le_rel3 _ (G.monotone_eq_gt_shift2 h)

theorem add_le_add13 (r r' : ℝ) : fn87 F H (r + r') ≤ fn87 F G r + fn87 G H r' := by
  have := rel_le_rel_add_rel F.pt (ShiftLattice.shift r G.pt) (ShiftLattice.shift (r + r') H.pt)
  rwa [shift_add, rel_shift_eq_rel, ← shift_add] at this

theorem sub_eq_add_sub (r : ℝ) : fn87 F G (-r) = fn87 G F r + (F.fn269 - G.fn269) + r * rank L := by
  have h := sub_eq_rel_sub F.pt (ShiftLattice.shift (-r) G.pt)
  have back : ShiftLattice.shift r (ShiftLattice.shift (-r) G.pt) = G.pt := by rw [shift_eq_shift, shift_sub_shift_eq]
  rw [shiftEqAdd, ← rel_shift_eq_rel r (ShiftLattice.shift (-r) G.pt), back] at h
  simp only [fn87, fn269]
  linarith

theorem eq_zero101 {r : ℝ} (hr : 0 ≤ r) : fn87 F F r = 0 := rel2 (F.chain r hr)

theorem sub_le_sub_mul {r r' : ℝ} (h : r ≤ r') : fn87 F G r - fn87 F G r' ≤ (r' - r) * rank L := by
  have h₁ := add_le_add13 F G G r' (-(r' - r))
  rw [sub_eq_add_sub, eq_zero101 G (sub_nonneg.2 h), show r' + -(r' - r) = r by ring] at h₁
  linarith

theorem continuous4 : Continuous (fn87 F G) := by
  refine (LipschitzWith.of_le_add_mul' (rank L) fun r r' => ?_).continuous
  have pos : 0 ≤ rank L * dist r r' := mul_nonneg zero_le56 dist_nonneg
  rcases le_total r r' with h | h
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
    linarith [sub_le_sub_mul F G h]
  · linarith [antitone7 F G h]

theorem shift_add_shift_le {β β' γ γ' : ℝ} (hβ : β ≤ β') (hγ : γ ≤ γ') :
    val (ShiftLattice.shift β F.pt ⊓ ShiftLattice.shift γ' G.pt) + val (ShiftLattice.shift β' F.pt ⊓ ShiftLattice.shift γ G.pt) ≤
    val (ShiftLattice.shift β' F.pt ⊓ ShiftLattice.shift γ' G.pt) + val (ShiftLattice.shift β F.pt ⊓ ShiftLattice.shift γ G.pt) := by
  have hF := F.monotone_eq_gt_shift2 hβ
  have hG := G.monotone_eq_gt_shift2 hγ
  rw [← modular, inf_inf_inf_comm, inf_eq_left.2 hF, inf_eq_right.2 hG]
  exact add_le_add_left (le79 (sup_le (inf_le_inf_right _ hF) (inf_le_inf_left _ hG))) _

theorem shift_eq_add_mul_rank_sub (β γ : ℝ) : val (ShiftLattice.shift β F.pt ⊓ ShiftLattice.shift γ G.pt) =
    F.fn269 + β * rank L - fn87 F G (γ - β) := by
  rw [fn87, ← rel_shift_eq_rel β, ← shift_add, add_sub_cancel, rel, shiftEqAdd, fn269, sub_sub_cancel]

theorem convexOn : ConvexOn ℝ univ (fn87 F G) := by
  refine convexOn_univ (continuous4 F G) fun r h pos => ?_
  have := shift_add_shift_le F G pos (le_add_of_nonneg_right pos : r ≤ r + h)
  simp only [shift_eq_add_mul_rank_sub, sub_zero, add_sub_cancel_right] at this
  linarith

theorem integrableOn_eq_gt_mul3 {φ : ℝ → ℝ} (h : IntegrableOn φ (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => φ (t * r)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff φ 0 ht).2 (by rwa [mul_zero])

theorem integrableOn_ioi_zero4 : IntegrableOn (fn87 F G) (Ioi 0) := by
  have fn230 : (0:ℝ) < 1 / 2 := one_half_pos
  refine ((integrableOn_eq_gt_mul3 F.field160 fn230).add (integrableOn_eq_gt_mul3 G.field158 fn230)).mono_nonneg
    (continuous4 F G).aestronglyMeasurable (.of_forall (zero_le61 F G)) (.of_forall fun r => ?_)
  have := add_le_add13 F o G (1 / 2 * r) (1 / 2 * r)
  rwa [← add_mul, add_halves, one_mul] at this

theorem tendsto_atTop_zero4 : Tendsto (fn87 F G) atTop (𝓝 0) :=
  tendsto_atTop_zero3 (antitone7 F G) (zero_le61 F G) (integrableOn_ioi_zero4 F G)

theorem tendsto_eq_gt_add_mul_rank_atBot : Tendsto (fun r => fn87 F G r + r * rank L) atBot (𝓝 (F.fn269 - G.fn269)) := by
  have := ((tendsto_atTop_zero4 G F).comp tendsto_neg_atBot_atTop).add_const (F.fn269 - G.fn269)
  rw [zero_add] at this
  refine this.congr fun r => ?_
  have h := sub_eq_add_sub F G (-r)
  rw [neg_neg] at h
  simp only [Function.comp, h]
  ring

theorem zero_le_sqrtMul2 : 0 ≤ sqrtMulIntegralIoiZero F G := Real.sqrt_nonneg _

theorem sqrtMul_pow_eq_integral_pow : sqrtMulIntegralIoiZero F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (fn87 F G r + fn87 G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (zero_le61 F G r) (zero_le61 G F r)))

theorem sqrtMul_pow_le_sqrtMul {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (sum : t + t' = 1) :
    sqrtMulIntegralIoiZero F H ^ 2 ≤ sqrtMulIntegralIoiZero F G ^ 2 / t + sqrtMulIntegralIoiZero G H ^ 2 / t' := by
  have int : ∀ F G : PosPath L, IntegrableOn (fun r => fn87 F G r + fn87 G F r) (Ioi 0) := fun F G =>
    (integrableOn_ioi_zero4 F G).add (integrableOn_ioi_zero4 G F)
  have scale : ∀ (F G : PosPath L) {t : ℝ}, 0 < t →
      sqrtMulIntegralIoiZero F G ^ 2 / t = 2 * ∫ r in Ioi 0, (fn87 F G (t * r) + fn87 G F (t * r)) := fun F G t ht => by
    rw [integral_comp_mul_left_Ioi (fun r => fn87 F G r + fn87 G F r) 0 ht, mul_zero, sqrtMul_pow_eq_integral_pow, smul_eq_mul]
    ring
  have i₁ := integrableOn_eq_gt_mul3 (int F G) ht
  have i₂ := integrableOn_eq_gt_mul3 (int G H) ht'
  rw [scale F G ht, scale G H ht', sqrtMul_pow_eq_integral_pow, ← mul_add, ← integral_add i₁ i₂]
  refine mul_le_mul_of_nonneg_left (integral_mono (int F H) (i₁.add i₂) fun r => ?_) zero_le_two
  have h₁ := add_le_add13 F G H (t * r) (t' * r)
  have h₂ := add_le_add13 H G F (t' * r) (t * r)
  rw [← add_mul, sum, one_mul] at h₁
  rw [← add_mul, add_comm t', sum, one_mul] at h₂
  dsimp only
  linarith

theorem sqrtMul_le_sqrtMul_add (h₁ : 0 < sqrtMulIntegralIoiZero F G) (h₂ : 0 < sqrtMulIntegralIoiZero G H) : sqrtMulIntegralIoiZero F H ≤ sqrtMulIntegralIoiZero F G + sqrtMulIntegralIoiZero G H := by
  have pos := add_pos h₁ h₂
  have := sqrtMul_pow_le_sqrtMul F G H (div_pos h₁ pos) (div_pos h₂ pos) (by rw [← add_div, div_self pos.ne'])
  refine le_of_sq_le_sq (this.trans_eq ?_) pos.le
  field_simp

end PosPath
end CoreLib
