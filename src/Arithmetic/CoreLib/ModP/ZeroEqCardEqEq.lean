module

public import Arithmetic.CoreLib.ModP.Fbar

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSStructStructStruct
variable {p : ℕ} [Fact p.Prime]

def hom (f : ℝ≥0 → ℝ≥0) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := μ.toNNReal * f (γ μ / μ.toNNReal)
structure ZeroEqZeroAbsSub (k : ℝ≥0) (f : ℝ≥0 → ℝ≥0) : Prop where
  zero : f 0 = 0
  subLe : ∀ ω ω', |(f ω : ℝ) - f ω'| ≤ k * |(ω : ℝ) - ω'|

variable {k : ℝ≥0} {f : ℝ≥0 → ℝ≥0} {γ γ' : ℝ → ℝ≥0} {μ : ℝ}
theorem eq_mul_div_toNNReal (hμ : 0 ≤ μ) : (hom f γ μ : ℝ) = μ * f (γ μ / μ.toNNReal) := by
  rw [hom, NNReal.coe_mul, Real.coe_toNNReal μ hμ]
theorem div_toNNReal_ge_zero (hμ : 0 ≤ μ) (t : ℝ≥0) : ((t / μ.toNNReal : ℝ≥0) : ℝ) = t / μ := by
  rw [NNReal.coe_div, Real.coe_toNNReal μ hμ]
theorem smul_indicator_toNNReal_eq (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) (ω : ℝ≥0) (I : Set ℝ) :
    hom f (ω • I.indicator Real.toNNReal) = f ω • I.indicator Real.toNNReal := by
  funext μ
  by_cases hI : μ ∈ I
  · rcases eq_or_ne μ.toNNReal 0 with e | e
    · simp [hom, hI, e]
    · simp [hom, hI, e, mul_comm]
  · simp [hom, hI, h0]

namespace ZeroEqZeroAbsSub
variable (h : ZeroEqZeroAbsSub k f)
include h
theorem continuous5 : Continuous f :=
  (LipschitzWith.of_dist_le_mul fun ω ω' => h.subLe ω ω').continuous
theorem eq_zero37 (h0 : γ μ = 0) : hom f γ μ = 0 := by simp [hom, h0, h.zero]
theorem abs_sub_abs_le_mul_abs_sub (hμ : 0 < μ) : |(hom f γ μ : ℝ) - hom f γ' μ| ≤ k * |(γ μ : ℝ) - γ' μ| := by
  rw [eq_mul_div_toNNReal hμ.le, eq_mul_div_toNNReal hμ.le, ← mul_sub, abs_mul, abs_of_pos hμ]
  refine (mul_le_mul_of_nonneg_left (h.subLe _ _) hμ.le).trans_eq ?_
  rw [div_toNNReal_ge_zero hμ.le, div_toNNReal_ge_zero hμ.le, ← sub_div, abs_div, abs_of_pos hμ]
  field_simp
omit [Fact p.Prime] in
theorem admissibleWt (hγ : AdmissibleWt p γ) : AdmissibleWt p (hom f γ) := by
  refine ⟨measurable_real_toNNReal.mul (h.continuous5.measurable.comp (hγ.1.div measurable_real_toNNReal)), ?_⟩
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨k * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have subLe := h.abs_sub_abs_le_mul_abs_sub (γ := γ) (γ' := 0) (zero_lt_one.trans_le hμ.1)
  rw [h.eq_zero37 (γ := 0) rfl] at subLe
  simp only [NNReal.coe_zero, sub_zero, Pi.zero_apply, NNReal.abs_eq] at subLe
  exact (NNReal.coe_le_coe.1 subLe).trans (mul_le_mul_right (hC ⟨μ, hμ, rfl⟩) k)
theorem add_eq_add2 (h0 : ∀ μ, γ μ * γ' μ = 0) : hom f (γ + γ') = hom f γ + hom f γ' := by
  funext μ
  rcases mul_eq_zero.1 (h0 μ) with e | e <;> simp [hom, e, h.zero]
theorem indicator_eq_indicator (S : Set ℝ) : hom f (S.indicator γ) = S.indicator (hom f γ) := by
  funext μ
  by_cases hS : μ ∈ S <;> simp [hom, hS, h.zero]
end ZeroEqZeroAbsSub

variable (N : Finset (OnePoint (ZMod p))) (s t : OnePoint (ZMod p))
def eqEq16 (ω : ℝ≥0) : ℝ≥0 := (N.card * ω - eqGtAbbrev N ω) / 2
open Classical in
def field32 (ω : ℝ≥0) : ℝ≥0 := if eq12 N ω s = t then eqGtAbbrev N ω else 0

theorem eqGt_le_card_mul2 (ω : ℝ≥0) : eqGtAbbrev N ω ≤ N.card * ω := by simpa using le_sum_mem2 N fun _ => ω
theorem eqGt_zero_eq_zero2 : eqGtAbbrev N 0 = 0 := by simpa using eqGt_le_card_mul2 N 0
theorem abs_eqGt_sub_eqGt (ω ω' : ℝ≥0) : |(eqGtAbbrev N ω : ℝ) - eqGtAbbrev N ω'| ≤ N.card * |(ω : ℝ) - ω'| := by
  simpa using abs_sub_abs_le_sum_mem_abs N (fun _ => ω) fun _ => ω'
theorem eqEq_eq_card_mul (ω : ℝ≥0) : (eqEq16 N ω : ℝ) = (N.card * ω - eqGtAbbrev N ω) / 2 := by
  simp [eqEq16, NNReal.coe_sub (eqGt_le_card_mul2 N ω)]
theorem zeroEq_card_eqEq : ZeroEqZeroAbsSub N.card (eqEq16 N) where
  zero := by simp [eqEq16]
  subLe ω ω' := by
    have h₁ := abs_le.1 (abs_eqGt_sub_eqGt N ω ω')
    have h₂ : |N.card * ((ω : ℝ) - ω')| = N.card * |(ω : ℝ) - ω'| := by rw [abs_mul, Nat.abs_cast]
    have h₃ := abs_le.1 h₂.le
    rw [eqEq_eq_card_mul, eqEq_eq_card_mul, abs_le, NNReal.coe_natCast]
    constructor <;> linarith [h₁.1, h₁.2, h₃.1, h₃.2]
theorem eqGt_le_card_mul {ω ω' : ℝ≥0} (h : eq12 N ω s ≠ eq12 N ω' s) : (eqGtAbbrev N ω : ℝ) ≤ N.card * |(ω : ℝ) - ω'| := by
  have subLe := (abs_le.1 (abs_eqGt_sub_eqGt N ω ω')).2
  rcases min_eq_zero_or N (fun _ => ω) (fun _ => ω') (fun e => h (congrFun e s)) with e | e
  · rcases min_eq_bot.1 e with e | e
    · rw [eqGtAbbrev, e]; positivity
    · rwa [show eqGtAbbrev N ω' = 0 from e, NNReal.coe_zero, sub_zero] at subLe
  · simp only [Finset.sum_const, nsmul_eq_mul] at e
    exact (le_add_of_nonneg_right (NNReal.coe_nonneg _)).trans e
theorem zeroEq_card_field : ZeroEqZeroAbsSub N.card (field32 N s t) where
  zero := by simp [field32, eqGt_zero_eq_zero2]
  subLe ω ω' := by
    unfold field32
    split_ifs with h h' h'
    · exact abs_eqGt_sub_eqGt N ω ω'
    · simpa using eqGt_le_card_mul N s fun e => h' (e ▸ h)
    · simpa [abs_sub_comm] using eqGt_le_card_mul N s fun e => h (e ▸ h')
    · simp only [sub_self, abs_zero]; positivity
theorem ne_zero_and_div_toNNReal_eq (h : hom (field32 N s t) γ μ ≠ 0) : γ μ ≠ 0 ∧ eq12 N (γ μ / μ.toNNReal) s = t :=
  ⟨fun e => h ((zeroEq_card_field N s t).eq_zero37 e), by_contra fun e => h (by simp [hom, field32, e])⟩
theorem field_eq_zero_of_field_eq {ω : ℝ≥0} (h : 0 < eqGtAbbrev N ω → eq12 N ω s = t) :
    field32 N s t ω = eqGtAbbrev N ω ∧ ∀ u, u ≠ t → field32 N s u ω = 0 := by
  rcases eq_zero_or_pos (eqGtAbbrev N ω) with e | e
  · simp [field32, e]
  · exact ⟨by simp [field32, h e], fun u hu => by simp [field32, h e, hu.symm]⟩

theorem eqEq_eq_abs_ne (hμ : 1 ≤ μ) (h : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (eqEq16 N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧ (∀ u, u ≠ s → hom (field32 N s u) γ μ = 0) ∧
      hom (eqEq16 N) γ μ + hom (field32 N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  have pos : 0 < μ := zero_lt_one.trans_le hμ
  rcases h with h | h
  · simp [(zeroEq_card_eqEq N).eq_zero37 h, (zeroEq_card_field N s _).eq_zero37 h, h]
  have ne : γ μ ≠ 0 := fun e => by simp only [e, NNReal.coe_zero, mul_zero] at h; linarith [h.1]
  have r := eqGt_eq_card_mul_sub_and_zero N (γ μ / μ.toNNReal) (by rw [div_toNNReal_ge_zero pos.le, ← mul_div_assoc, le_div_iff₀ pos]; exact h.1)
    (by rw [← NNReal.coe_le_coe, div_toNNReal_ge_zero pos.le, NNReal.coe_one, div_le_one pos]; exact h.2)
  have g := field_eq_zero_of_field_eq N s s fun e => congrFun (r.2 e) s
  have b : hom (eqEq16 N) γ μ = μ.toNNReal := by
    have : eqEq16 N (γ μ / μ.toNNReal) = 1 := NNReal.coe_injective (by rw [eqEq_eq_card_mul, r.1]; simp)
    rw [hom, this, mul_one]
  refine ⟨by simp [b, ne], fun u hu => by simp [hom, g.2 u hu], ?_⟩
  refine eq_tsub_of_add_eq (NNReal.coe_injective ?_)
  rw [b, NNReal.coe_add, NNReal.coe_add, eq_mul_div_toNNReal pos.le, g.1, r.1, div_toNNReal_ge_zero pos.le, Real.coe_toNNReal μ pos.le]
  push_cast
  field_simp
  ring

section Three
variable (hp : 7 ≤ p)
include hp
theorem zMod_ne {a b : ℕ} (h : a ≠ b) (ha : a < 7) (hb : b < 7) : (a : ZMod p) ≠ b := fun e =>
  h (((ZMod.natCast_eq_natCast_iff a b p).1 e).eq_of_lt_of_lt (ha.trans_le hp) (hb.trans_le hp))
theorem zeroFinset_card_eq : (zeroFinsetZMod p).card = 3 := by
  rw [zeroFinsetZMod, Finset.card_map]
  exact Finset.card_eq_three.2 ⟨0, 2, 3,
    by exact_mod_cast zMod_ne hp (a := 0) (b := 2) (by simp) (by simp) (by simp),
    by exact_mod_cast zMod_ne hp (a := 0) (b := 3) (by simp) (by simp) (by simp),
    by exact_mod_cast zMod_ne hp (a := 2) (b := 3) (by simp) (by simp) (by simp), by congr⟩
theorem zMod_onePoint_zMod_ne : ((6 : ZMod p) : OnePoint (ZMod p)) ≠ (2 : ZMod p) := fun e =>
  zMod_ne hp (a := 6) (b := 2) (by simp) (by simp) (by simp) (by exact_mod_cast OnePoint.coe_injective e)
theorem field_zeroFinset_zMod_eq (ω : ℝ≥0) :
    field32 (zeroFinsetZMod p) (6 : ZMod p) (6 : ZMod p) ω + field32 (zeroFinsetZMod p) (6 : ZMod p) (2 : ZMod p) ω = eqGtAbbrev (zeroFinsetZMod p) ω ∧
      ∀ u : OnePoint (ZMod p), u ≠ (6 : ZMod p) → u ≠ (2 : ZMod p) → field32 (zeroFinsetZMod p) (6 : ZMod p) u ω = 0 := by
  rcases eq_zero_or_pos (eqGtAbbrev (zeroFinsetZMod p) ω) with e | e
  · simp [field32, e]
  rcases zeroFinset_zMod_onePoint_eq ω hp e with h | h
  · have g := field_eq_zero_of_field_eq _ _ _ fun _ => h
    exact ⟨by rw [g.1, g.2 _ (zMod_onePoint_zMod_ne hp).symm, add_zero], fun u hu _ => g.2 u hu⟩
  · have g := field_eq_zero_of_field_eq _ _ _ fun _ => h
    exact ⟨by rw [g.1, g.2 _ (zMod_onePoint_zMod_ne hp), zero_add], fun u _ hu => g.2 u hu⟩
theorem field147 {ω : ℝ≥0} (h₁ : 2 < 3 * (ω : ℝ)) (h₂ : 3 * (ω : ℝ) < 4) (s : OnePoint (ZMod p)) :
    (eqGtAbbrev (zeroFinsetZMod p) ω : ℝ) = min (3 * ω - 2 : ℝ) (4 - 3 * ω) ∧ eq12 (zeroFinsetZMod p) ω s = s := by
  have card := zeroFinset_card_eq hp
  rcases le_total ω 1 with h | h
  · have r := eqGt_eq_card_mul_sub_and_zero (zeroFinsetZMod p) ω (by rw [card]; exact_mod_cast h₁.le) h
    have h' : (ω : ℝ) ≤ 1 := h
    rw [card, Nat.cast_ofNat] at r
    exact ⟨by rw [r.1, min_eq_left (by linarith)], congrFun (r.2 (by rw [← NNReal.coe_pos, r.1]; linarith)) s⟩
  · have r := eqGt_eq_sub_mul_and_zero_lt (zeroFinsetZMod p) ω card h (by exact_mod_cast h₂.le)
    have h' : (1 : ℝ) ≤ ω := h
    exact ⟨by rw [r.1, min_eq_right (by linarith)], congrFun (r.2 (by rw [← NNReal.coe_pos, r.1]; linarith)) s⟩
theorem mul_eqGt_zeroFinset_le {ω : ℝ≥0} (lo : 2 < p * (ω : ℝ)) (hi : 2 * (ω : ℝ) ≤ p) (h : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) :
    5 * (eqGtAbbrev (zeroFinsetZMod p) ω : ℝ) ≤ 3 * ω := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  refine mod_cast mul_eqGt_le_mul (zeroFinsetZMod p) ω (zeroFinset_card_eq hp) fun i hi' => ?_
  rcases lt_trichotomy i 0 with neg | rfl | pos
  · have : (p : ℝ) ^ (i + 1) ≤ 1 := zpow_le_one_of_nonpos₀ hp1 (by omega)
    rw [zpow_add_one₀ (by positivity)] at this
    nlinarith [hi'.2]
  · simp only [zpow_zero, mul_one] at hi'
    exact h hi'
  · have : (p : ℝ) ^ (1 : ℤ) ≤ p ^ i := zpow_le_zpow_right₀ hp1 pos
    rw [zpow_one] at this
    linarith [hi'.1]
end Three

end CoreLib.ModP.NSStructStructStruct
