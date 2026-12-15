module

public import Arithmetic.CoreLib.ModP.EqGtAbbrev
public import Arithmetic.CoreLib.ModP.ElimDivOneZModPow
public import Arithmetic.CoreLib.ModP.ElimDivZModOnePointEqZModOrElimDiv

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSContinuousGeZero

def fn162 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : ℕ := 2 * ⌊(p : ℝ≥0) ^ e * ω / 2⌋₊

theorem eq_gt_eq_gt8 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : wt p (fun _ => ω) e = fun _ => fn162 p ω e := rfl

theorem even3 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : Even (fn162 p ω e) := even_two_mul _

theorem le_pow_mul (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (fn162 p ω e : ℝ) ≤ p ^ e * ω := by
  have h : ((⌊(p : ℝ≥0) ^ e * ω / 2⌋₊ : ℝ≥0) : ℝ) ≤ ((p : ℝ≥0) ^ e * ω / 2 : ℝ≥0) :=
    NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  rw [fn162]
  push_cast at h ⊢
  linarith

theorem pow_mul_lt_add (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (p : ℝ) ^ e * ω < fn162 p ω e + 2 := by
  have h : (((p : ℝ≥0) ^ e * ω / 2 : ℝ≥0) : ℝ) < ((⌊(p : ℝ≥0) ^ e * ω / 2⌋₊ + 1 : ℝ≥0) : ℝ) :=
    NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [fn162]
  push_cast at h ⊢
  linarith

variable {p : ℕ} [Fact p.Prime]

theorem zero_lt_pow (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem tendsto_eq_gt_div_pow_atTop_zero (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))

theorem tendsto_eq_gt_div5 (ω : ℝ≥0) : Tendsto (fun e => (fn162 p ω e : ℝ) / (p : ℝ) ^ e) atTop (𝓝 ω) := by
  have h8 : Tendsto (fun e : ℕ => (ω : ℝ) - 2 / (p : ℝ) ^ e) atTop (𝓝 ω) := by
    simpa using (tendsto_eq_gt_div_pow_atTop_zero (p := p) 2).const_sub (ω : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h8 tendsto_const_nhds (fun e => ?_) fun e => ?_
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (zero_lt_pow e)]
    linarith [pow_mul_lt_add p ω e]
  · rw [div_le_iff₀ (zero_lt_pow e)]
    linarith [le_pow_mul p ω e]

variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)

theorem zMod_isCoprime_of_exists : ∃ f g : ℕ → (ZMod p)[X], ∀ e, IsCoprimeAndIsCoprime (fun _ => fn162 p ω e) N (f e) (g e) := by
  choose f g h using fun e => isCoprime_and_zero_le (fun _ => fn162 p ω e) (fun _ => even3 p ω e) N
  exact ⟨f, g, fun e => (h e).1⟩

theorem eqGt_le2 {b c : ℝ} (h : ∀ (e : ℕ) (f g : (ZMod p)[X]), IsCoprime f g →
    (defOnePointEq (fun _ => fn162 p ω e) N f g : ℝ) ≤ b * p ^ e + c) : (eqGtAbbrev N ω : ℝ) ≤ b := by
  obtain ⟨f, g, hfg⟩ := zMod_isCoprime_of_exists N ω
  have hb : Tendsto (fun e : ℕ => b + c / (p : ℝ) ^ e) atTop (𝓝 b) := by
    simpa using (tendsto_eq_gt_div_pow_atTop_zero (p := p) c).const_add b
  refine le_of_tendsto_of_tendsto' (tendsto_eq_gt_defOne_div_pow_atTop N (fun _ => ω) f g hfg).1 hb fun e => ?_
  rw [div_le_iff₀ (zero_lt_pow e), add_mul, div_mul_cancel₀ _ (zero_lt_pow e).ne']
  exact h e _ _ (hfg e).1

theorem eqGt_eq_card_mul_min_sub_and (h : 0 < N.card * min (ω : ℝ) (2 - ω) - 2) :
    (eqGtAbbrev N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 ∧ eq12 N ω = id := by
  have h6 : elimDivCoeff (1 : (ZMod p)[X]) X = id := by simpa using elimDiv_one_zMod_pow (p := p) 0
  rw [← h6]
  refine eq_and_abbrevFinset_eq N (fun _ => ω) isCoprime_one_left h ?_
  have hl := tendsto_eq_gt_div5 (p := p) ω
  refine (((hl.min (hl.const_sub 2)).const_mul (N.card : ℝ)).sub_const 2).congr fun e => ?_
  have hq := zero_lt_pow (p := p) e
  rw [eq_gt_eq_gt8, map_one, expand_X, defOne_eq_gt_one]
  push_cast
  rw [sub_div, mul_div_assoc, ← min_div_div_right hq.le, sub_div, mul_div_cancel_right₀ _ hq.ne']

theorem continuous_ge_zero_eq_gt_eqGt : Continuous fun ω : ℝ≥0 => (eqGtAbbrev N ω : ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := N.card) fun x y => ?_).continuous
  simpa [Real.dist_eq, NNReal.dist_eq] using abs_sub_abs_le_sum_mem_abs N (fun _ => x) fun _ => y

theorem eqGt_eq_card_mul_min_sub {u v : ℝ≥0} (huv : u < v)
    (h : ∀ x ∈ Set.Ioo u v, 0 < N.card * min (x : ℝ) (2 - x) - 2) (hω : ω ∈ Set.Icc u v) :
    (eqGtAbbrev N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 := by
  have h8 : IsClosed {x : ℝ≥0 | (eqGtAbbrev N x : ℝ) = N.card * min (x : ℝ) (2 - x) - 2} :=
    isClosed_eq (continuous_ge_zero_eq_gt_eqGt N) (by fun_prop)
  rw [← closure_Ioo huv.ne] at hω
  exact h8.closure_subset_iff.2 (fun x hx => (eqGt_eq_card_mul_min_sub_and N x (h x hx)).1) hω

theorem eqGt_eq_zero2 (h2 : N.card = 2) : (eqGtAbbrev N ω : ℝ) = 0 := by
  refine le_antisymm (eqGt_le2 N ω (c := 0) fun e f g h => ?_) (NNReal.coe_nonneg _)
  have := defOne_eq_gt_le_zero (fn162 p ω e) h2 h
  simpa using this

theorem eqGt_eq_card_mul (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) : (eqGtAbbrev N ω : ℝ) = N.card * ω - 2 := by
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  have hk : (2 : ℝ) ≤ N.card := h₁.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂')
  rcases hk.eq_or_lt with hk | hk
  · rw [eqGt_eq_zero2 N ω (by exact_mod_cast hk.symm)]
    rw [← hk] at h₁ ⊢
    linarith
  have h8 : (0 : ℝ) < N.card := by linarith
  have huv : (2 / N.card : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    rwa [div_lt_one h8]
  have hu : (2 / N.card : ℝ≥0) ≤ ω := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rwa [div_le_iff₀' h8]
  rw [eqGt_eq_card_mul_min_sub N ω huv (fun x hx => ?_) ⟨hu, h₂⟩, min_eq_left (by linarith)]
  have hx₁ : ((2 / N.card : ℝ≥0) : ℝ) < x := hx.1
  have hx₂ : (x : ℝ) < 1 := hx.2
  push_cast at hx₁
  rw [div_lt_iff₀' h8] at hx₁
  rw [min_eq_left (by linarith)]
  linarith

theorem eqGt_eq_sub_mul (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) : (eqGtAbbrev N ω : ℝ) = 4 - 3 * ω := by
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h₂' : 3 * (ω : ℝ) ≤ 4 := by exact_mod_cast h₂
  have huv : (1 : ℝ≥0) < 4 / 3 := by
    rw [← NNReal.coe_lt_coe]
    norm_num
  have fn94 : ω ≤ 4 / 3 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  rw [eqGt_eq_card_mul_min_sub N ω huv (fun x hx => ?_) ⟨h₁, fn94⟩, min_eq_right (by linarith), h3]
  · push_cast
    ring
  have hx₁ : (1 : ℝ) < x := hx.1
  have hx₂ : (x : ℝ) < (4 / 3 : ℝ≥0) := hx.2
  push_cast at hx₂
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith

theorem mul_pow_sub_mul (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) {e j : ℕ}
    (hj : 2 * p ^ j < 3 * fn162 p ω e) : 4 * (p : ℝ) ^ j - 3 * fn162 p ω e ≤ 6 := by
  have hq := zero_lt_pow (p := p) e
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hj' : 2 * (p : ℝ) ^ j < 3 * fn162 p ω e := by exact_mod_cast hj
  have hw := h (j - e)
  rw [zpow_sub₀ hp, zpow_natCast, zpow_natCast, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hq,
    lt_div_iff₀ hq, not_and, not_lt] at hw
  have := hw (by linarith [le_pow_mul p ω e])
  linarith [pow_mul_lt_add p ω e]

theorem eqGt_le_mul_div (h3 : N.card = 3)
    (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) : (eqGtAbbrev N ω : ℝ) ≤ 3 * ω / 5 := by
  refine eqGt_le2 N ω (c := 6) fun e f g hfg => ?_
  have hle := le_pow_mul p ω e
  rcases mul_defOne_eq_gt (fn162 p ω e) h3 hfg with hb | ⟨j, rfl, hj, -⟩
  · have : 5 * (defOnePointEq (fun _ => fn162 p ω e) N f g : ℝ) ≤ 3 * fn162 p ω e := by exact_mod_cast hb
    linarith
  · have hb := (defOne_eq_gt_mul (fn162 p ω e) h3 (pow_ne_zero j (Fact.out : p.Prime).ne_zero) hfg).trans
      (min_le_right _ _)
    have hb' : (defOnePointEq (fun _ => fn162 p ω e) N f (f * X ^ p ^ j) : ℝ) ≤ 4 * (p : ℝ) ^ j - 3 * fn162 p ω e := by
      exact_mod_cast hb
    have h0 : 0 ≤ 3 * (ω : ℝ) / 5 * p ^ e := by positivity
    linarith [mul_pow_sub_mul ω h hj]

theorem even_and_isCoprime_and (h : 0 < eqGtAbbrev N ω) : ∃ (a : ℕ) (f g : (ZMod p)[X]), Even a ∧ IsCoprime f g ∧
    0 < defOnePointEq (fun _ => a) N f g ∧ elimDivCoeff f g = eq12 N ω := by
  obtain ⟨f, g, hfg⟩ := zMod_isCoprime_of_exists N ω
  obtain ⟨hlim, h6⟩ := tendsto_eq_gt_defOne_div_pow_atTop N (fun _ => ω) f g hfg
  have hpos := hlim.eventually (lt_mem_nhds (show (0 : ℝ) < eqGtAbbrev N ω from h))
  obtain ⟨e, he₁, he₂⟩ := (hpos.and (h6 h)).exists
  refine ⟨fn162 p ω e, f e, g e, even3 p ω e, (hfg e).1, ?_, he₂⟩
  exact_mod_cast (div_pos_iff_of_pos_right (zero_lt_pow e)).1 he₁

end CoreLib.ModP.NSContinuousGeZero
