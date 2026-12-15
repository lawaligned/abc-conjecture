module

public import Arithmetic.CoreLib.JetTheory.MeasurableSetInvRange
public import Arithmetic.CoreLib.JetTheory.ActSysActionStruct
public import Arithmetic.CoreLib.ModP.MapEndAuxMulAddSubOneZeroLe
import Arithmetic.CoreLib.JetTheory.FrobLimitZeroFbarEqZeroGe
import Arithmetic.CoreLib.RFiltration.DistAuxEqAbs

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP CoreLib.ProjLine
variable {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} (Fbar p)} {N : Struct66 M} {y : M.F}

def frobLimitZeroFbarEqZero (N : Struct66 M) (y : M.F) (s : OnePoint (Fbar p)) : M.F := frobLimit p (zeroFbarOnePoint p) (eqZeroFbar N.up y N.field98) s

variable (basisVec_zero_lawOn_eq : ∀ a, N.up.lawOn {a} = 0) (fix : frobLimitZeroFbarEqZero N y (1 : Fbar p) = y)
include basisVec_zero_lawOn_eq fix

theorem mulAdd_sub_one (j i : ℕ) :
    Struct55 (N.aux43 fun a => mulAddModP (Fbar p) (-1) (-1) i (mulPowTheorem p j a)) y y (i / (p : ℝ) ^ j) := fun β => by
  obtain ⟨G, -, fn, ge, lt⟩ := N.aux496 (Fact.out : p.Prime).ne_zero j
  have compl := fun a => FinSystem.isCompl_step_sub2 N.opposite2 (basisVec_zero_lawOn_eq a)
  have h6 : ∀ l : ℤ, G.ltLt l = N.field98.step (-(l / (p : ℝ) ^ j)) := fun l => by
    refine FinSystem.eq282 ((lt l).trans_le (iSup₂_le fun b hb => N.field98.anti (le_of_lt hb))) ?_
    linarith [FinSystem.dimOf_add_dimOf_eq (compl (l / (p : ℝ) ^ j)), FinSystem.dimOf_add_dimOf_eq (ge l ▸ G.isCompl5 l)]
  let S : NSMapEndLe.Struct47 M := ⟨N.up, N.field98, y, G, 1 / p ^ j, compl, fun l => by rw [ge, mul_one_div],
    fun l => by rw [h6, mul_one_div]⟩
  have fixed : ∀ e, S.Le4 (1, 1) ((p : ℝ≥0) ^ e) := fun e T => by
    have h := NSActOnBinary.dist_frobLimit_zeroFbar_eqZero T.x₀ T.x₁ T.x' ((p : ℝ≥0) ^ e • N.up) ((p : ℝ≥0) ^ e • y) ((p : ℝ≥0) ^ e • N.field98)
      (1 : Fbar p)
    rwa [NSActOnBinary.frobLimit_zeroFbar_eqZero_eq, NSActOnBinary.frobLimit_zeroFbar_eqZero_ge, one_pow, show frobLimit p _ _ _ = y from fix] at h
  rw [← fn, ← mul_one_div]
  exact S.mulAdd_sub_one p rfl basisVec_zero_lawOn_eq (v := (1, 1)) (by simp) fixed i β

private theorem smul9 (D : ℕ) {t : (Fbar p)ˣ} (ht : t ≠ 1) :
    Eq7 ((p : ℝ≥0) ^ D • frobLimitZeroFbarEqZero N y ((t : Fbar p) ^ p ^ D : Fbar p)) (eqMapEndOne (N.tor p D t)⁻¹ • (p : ℝ≥0) ^ D • y) 2 := by
  have hp := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, -, fn, ge, lt⟩ := N.aux496 hp D
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have step : ∀ (z : M.F) a, ((p : ℝ≥0) ^ D • z).step a = z.step (a / p ^ D) := fun z a => by
    rw [RFiltration.smul_step_step hΛ, NNReal.coe_pow, NNReal.coe_natCast]
  have anti : ∀ (z : M.F) {a a' : ℝ}, a ≤ a' → z.step (a' / p ^ D) ≤ z.step (a / p ^ D) := fun z _ _ h =>
    z.anti (div_le_div_of_nonneg_right h pos.le)
  have ceil : ∀ a : ℝ, (⌈a - 1⌉ : ℝ) ≤ a := fun a => by
    linarith [Int.ceil_lt_add_one (a - 1)]
  set b : M.F := ((p : ℝ≥0) ^ D • y).aux26 1 0 one_pos
  have h6 : ∀ a, b.step a = y.step (⌈a⌉ / p ^ D) := fun a => by simp [b, step]
  have low : ∀ n, NSMapEndLe.MapEndLeSub (fun l : ℤ => b.step l) n (G.aux43 (mulAddModP (Fbar p) (-1) (-1) n)) := fun n l => by
    simp only [h6, Int.ceil_intCast, fn]
    rw [Int.cast_sub, Int.cast_natCast, sub_div]
    exact mulAdd_sub_one basisVec_zero_lawOn_eq fix D n _
  have fib : frobLimit p (zeroFbarOnePoint p) (eqZeroFbar (NSActOnBinary.fn261 G) b (NSActOnBinary.auxOneDiv G)) (t : Fbar p) = theoremCarrierTheoremCarrierEq (N.tor p D t)⁻¹ b :=
    NSActOnBinary.frobLimit_zeroFbar_eqZero_auxOne G (fun a => by rw [h6, h6, Int.ceil_intCast]) low t.ne_zero
      (fun h => ht (Units.ext h)) (by rw [← map_inv, N.tor_one_eq_aux_eq_gt_pow, fn, Units.val_inv_eq_inv_val])
  rw [frobLimitZeroFbarEqZero, ← NSActOnBinary.frobLimit_zeroFbar_eqZero_ge]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · refine (NSActOnBinary.frobLimit_zeroFbar_eqZero_step (a' := NSActOnBinary.fn261 G) (b' := b) (c' := NSActOnBinary.auxOneDiv G) (α := 1) (β := 1) (γ := 0)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ a).trans ?_
    · rw [step, NSActOnBinary.step_eq_iSup, ge]
      exact anti _ (ceil r)
    · rw [step, h6]
      exact anti _ (ceil r)
    · rw [step, NSActOnBinary.auxOne_step_eq_ltLt, lt, sub_zero]
      refine le_iSup₂_of_le (r / p ^ D) ?_ le_rfl
      rw [← neg_div, gt_iff_lt, div_lt_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.ceil_lt_add_one r]
    · rw [fib, theoremCarrier_step_eq_step, eqMap_smul_step_eq, h6, step]
      exact LatticeSystem.Sub.mapEnd_le_mapEnd _ (anti _ (le_trans (by linarith) (Int.le_ceil _)))
  · refine le_trans ?_ ((NSActOnBinary.frobLimit_zeroFbar_eqZero_step (a := NSActOnBinary.fn261 G) (b := b) (c := NSActOnBinary.auxOneDiv G) (α := 0) (β := 0) (γ := 1)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ (a - 1)).trans (RFiltration.anti _ (by linarith)))
    · rw [fib, theoremCarrier_step_eq_step, eqMap_smul_step_eq, h6, step]
      exact LatticeSystem.Sub.mapEnd_le_mapEnd _ (anti _ (ceil a))
    · rw [step, NSActOnBinary.step_eq_iSup, ge, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, h6, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, NSActOnBinary.auxOne_step_eq_ltLt, lt]
      refine iSup₂_le fun c hc => N.field98.anti (le_trans ?_ (le_of_lt hc))
      rw [← neg_div, div_le_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.le_ceil r]

theorem frobLimit_fbar_pow_fbar (D : ℕ) (t : (Fbar p)ˣ) :
    Eq7 (frobLimitZeroFbarEqZero N y ((t : Fbar p) ^ p ^ D : Fbar p)) (eqMapEndOne (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp := (Fact.out : p.Prime).pos
  rcases eq_or_ne t 1 with rfl | ht
  · rw [map_one, inv_one, map_one, one_smul, Units.val_one, one_pow, fix]
    exact Eq7.aux37 y (by positivity)
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have up : ∀ a : ℝ, a * p ^ D / ((p : ℝ≥0) ^ D : ℝ≥0) = a := fun a => by push_cast; field_simp
  have down : ∀ a : ℝ, a - 3 / (p : ℝ) ^ D ≤ (a * p ^ D - 2) / ((p : ℝ≥0) ^ D : ℝ≥0) := fun a => by
    rw [sub_div, up]
    push_cast
    gcongr
    norm_num
  obtain ⟨h₁, h₂⟩ := smul9 basisVec_zero_lawOn_eq fix D ht
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have := h₁ (a * p ^ D)
    rw [eqMap_smul_step_eq, RFiltration.smul_step_step hΛ, RFiltration.smul_step_step hΛ, up] at this
    exact this.trans (LatticeSystem.Sub.mapEnd_le_mapEnd _ (y.anti (down a)))
  · have := h₂ (a * p ^ D)
    rw [eqMap_smul_step_eq, RFiltration.smul_step_step hΛ, RFiltration.smul_step_step hΛ, up] at this
    exact this.trans (RFiltration.anti _ (down a))

end CoreLib.JetTheory
