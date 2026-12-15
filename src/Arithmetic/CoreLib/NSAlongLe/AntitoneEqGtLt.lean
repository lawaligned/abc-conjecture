module

public import Arithmetic.CoreLib.Closed.EqMapAddPullbackBotImports
import Arithmetic.CoreLib.NSAddEqAdd.IsLUBInsertPowerOfSub

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace CoreLib.NSAlongLe
open Closed2 NSAddEqAdd2

theorem antitone_eq_gt_lt {m : ℝ} (hm : 0 ≤ m) : Antitone fun b : ℝ => if b < 0 then m else 0 := fun x y h => by
  by_cases hy : y < 0
  · simp [hy, h.trans_lt hy]
  · simp only [hy, ite_false]
    positivity

theorem integral_le_mul_sub2 {V l : ℝ → ℝ} {B φ : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B) (hφ : 0 ≤ φ)
    (anti : Antitone l) (inc : ∀ t, l t ≤ V t - V (t - φ)) {a c : ℝ} (h : a ≤ c) :
    ∫ t in a..c, l t ≤ φ * (B - V (a - φ)) := by
  have int : ∀ x y, IntervalIntegrable V volume x y := fun _ _ => mono.intervalIntegrable
  have integralIn2 : IntervalIntegrable (fun t => V (t - φ)) volume a c :=
    Monotone.intervalIntegrable fun _ _ h => mono (sub_le_sub_right h φ)
  have sum := intervalIntegral.integral_mono_on h anti.intervalIntegrable ((int a c).sub integralIn2) fun t _ => inc t
  rw [intervalIntegral.integral_sub (int a c) integralIn2, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm (int _ _) (int _ _) (int _ _),
    intervalIntegral.integral_symm (a - φ) a, intervalIntegral.integral_symm (c - φ) c] at sum
  have top := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self c hφ) (int _ _) intervalIntegrable_const
    fun t _ => le t
  have zeroOmit := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self a hφ) intervalIntegrable_const
    (int _ _) fun t ht => mono ht.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at top zeroOmit
  linarith

theorem integral_div_sub_lt {V l : ℝ → ℝ} {B φ m : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B)
    (hφ : 0 < φ) (hm : 0 ≤ m) (tail : Tendsto (fun t => V (-t) + t * m) atTop (𝓝 0)) (anti : Antitone l)
    (inc : ∀ t, l t ≤ V t - V (t - φ)) (int : Integrable fun t => l t / φ - if t < 0 then m else 0) :
    (∫ t, (l t / φ - if t < 0 then m else 0)) - m * φ ≤ B := by
  have lim := intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id
  have lim' := (tail.comp (tendsto_atTop_add_const_right _ φ tendsto_id)).const_sub (B + m * φ)
  rw [sub_zero] at lim'
  refine sub_le_iff_le_add.2 (le_of_tendsto_of_tendsto lim lim' ((eventually_ge_atTop 0).mono fun c hc => ?_))
  have hc' : -c ≤ 0 := neg_nonpos.2 hc
  have main := integral_le_mul_sub2 mono le hφ.le anti inc (hc'.trans hc)
  rw [← div_le_iff₀' hφ, ← neg_add'] at main
  simp only [id, Function.comp_apply]
  rw [intervalIntegral.integral_sub (anti.intervalIntegrable.div_const φ) (antitone_eq_gt_lt hm).intervalIntegrable,
    integral_eq hc' hc (antitone_eq_gt_lt hm), intervalIntegral.integral_div]
  linarith

variable {T : Closed2} {ι : Type} [Fintype ι] {n S : T.Sub ι}

private def powerOfSubPow (n : T.Sub ι) (t : ℝ) : ℝ := T.toSubUnitFintype.fn269 (n ⊓ T.powerOf (-t) (T.o.pow ι))

private theorem powerOf_pow_mem (hn : n ∈ T.L ι) (t : ℝ) : n ⊓ T.powerOf t (T.o.pow ι) ∈ T.L ι :=
  (T.L ι).inf_mem hn (powerOf_mem t (T.mem_unit ι))

private theorem monotone_powerOf (hn : n ∈ T.L ι) : Monotone (powerOfSubPow n) := fun _ _ h =>
  le215 (powerOf_pow_mem hn _) (powerOf_pow_mem hn _) (inf_le_inf_left n (powerOf_le_powerOf2 (neg_le_neg h) mem54))

private theorem le_powerOf_sub_powerOf (hn : n ∈ T.L ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t φ : ℝ}
    (le : T.powerOf (-t) S ≤ n) (hφ : 0 ≤ φ) : T.fn87 S φ ≤ powerOfSubPow n t - powerOfSubPow n (t - φ) := by
  have low : T.powerOf (-(t - φ)) (T.o.pow ι) ≤ T.powerOf (-t) (T.o.pow ι) := powerOf_le_powerOf2 (by linarith) mem54
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (monotone_powerOf hn (sub_le_self t hφ))) ?_
  rw [powerOfSubPow, powerOfSubPow, ← rel_eq_ofReal_sub2 (powerOf_pow_mem hn _) (powerOf_pow_mem hn _) (inf_le_inf_left n low),
    ← rel_powerOf_eq (-t) hS (powerOf_pow_mem3 φ), powerOf_pow_eq_powerOf_pow, show -t + φ = -(t - φ) by ring]
  refine (T.rel_le_rel7 (le_inf le ((powerOf_le_powerOf_iff _ hS mem54).2 ho)) _).trans_eq (T.rel_eq_rel9 ?_)
  rw [← inf_assoc, inf_right_comm n _ n, inf_idem]

private theorem tendsto_eq_gt_powerOf (hn : n ∈ T.L ι) :
    Tendsto (fun t => powerOfSubPow n (-t) + t * Fintype.card ι) atTop (𝓝 0) := by
  have lim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails n hn) (fun _ => zero_le)
      fun _ => le_add_self)
  simpa only [ENNReal.toReal_zero, neg_zero] using lim.neg.congr fun t => by
    have ht := powerOf_mem t (T.mem_unit ι)
    rw [Function.comp_apply, ← T.fintypeSubRelEqRel, inf_comm, rel_eq_ofReal_sub2 ht (powerOf_pow_mem hn t) inf_le_right,
      ENNReal.toReal_ofReal (sub_nonneg.2 (le215 ht (powerOf_pow_mem hn t) inf_le_right)), powerOf_eq_sub_mul t (T.mem_unit ι),
      SubUnitFintype.eq_zero109, powerOfSubPow, neg_neg]
    ring

theorem integral_div_sub_lt_zero_card_zero (hn : n ∈ T.L ι) {A : ℝ → T.Sub ι} (hA : ∀ b, A b ∈ T.C ι)
    (ho : ∀ b, A b ≤ T.o.pow ι) (anti : Antitone A) (le : ∀ b, T.powerOf (-b) (A b) ≤ n) {φ : ℝ} (hφ : 0 < φ)
    (int : Integrable fun b => T.fn87 (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    (∫ b, (T.fn87 (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0)) - Fintype.card ι * φ ≤
      T.toSubUnitFintype.fn269 n :=
  integral_div_sub_lt (monotone_powerOf hn) (fun _ => le215 hn (powerOf_pow_mem hn _) inf_le_left) hφ
    (Nat.cast_nonneg _) (tendsto_eq_gt_powerOf hn) (fun x _ h => le258 (ho x) (anti h) hφ.le)
    (fun b => le_powerOf_sub_powerOf hn (hA b) (ho b) (le b) hφ.le) int

end CoreLib.NSAlongLe
