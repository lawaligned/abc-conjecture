module

public import Arithmetic.CoreLib.Counting.FintypeZeroIsValidImp

@[expose] public section

namespace CoreLib.Counting.NSAux.NSEqZeroOr
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D arg74 : Type} [Fintype D] [Fintype arg74]

def fn245 (b : Bool) (p : Fin 5) (g : abbrevDivNotEq D arg74) : abbrevDivNotEq D arg74 :=
  let x := (g.1, g.2.2.1, g.2.1, g.2.2.2)
  let y := (g.2.2.1, g.2.1, g.1, g.2.2.2)
  cond b (![y, g, y, y, x] p) g
lemma involutive_eq (b p) : Function.Involutive (fn245 (D := D) (arg74 := arg74) b p) := fun g => by
  cases b <;> fin_cases p <;> rfl
def sd (b : Bool) : Fin 5 → Bool × Bool := ![(false, false), (true, !b), (false, true), (false, true), (true, false)]
abbrev boolImpDef := (ℕ × ℕ) × (Bool → ℕ)
def field31 (s : ℕ × ℕ) := min s.1 s.2 / 4
def mul10 (b : Bool) (s : boolImpDef) : Fin 5 → ℕ := ![field31 s.1 * 4, field31 s.1 * 4, s.2 (!b), s.1.1 - field31 s.1 * 4, s.1.2 - field31 s.1 * 4]
def eq29 (μ : abbrevDivNotEq D arg74 → boolImpDef) (b : Bool) (g : abbrevDivNotEq D arg74) : ℝ :=
  ∑ p, ((if (sd b p).1 = (sd b p).2 then 0 else mul10 b (μ (fn245 b p g)) p : ℕ) : ℝ)
def fn224 (μ : abbrevDivNotEq D arg74 → boolImpDef) (b : Bool) : ℝ := ∑ g, eq29 μ b g ^ 2
def opt (μ : abbrevDivNotEq D arg74 → boolImpDef) : Bool := decide (fn224 μ true < fn224 μ false)
lemma field_mul_le_min (s : ℕ × ℕ) : field31 s * 4 ≤ min s.1 s.2 := Nat.div_mul_le_self ..
lemma opt_le (μ : abbrevDivNotEq D arg74 → boolImpDef) (b : Bool) : fn224 μ (opt μ) ≤ fn224 μ b := by
  by_cases h : fn224 μ true < fn224 μ false <;> cases b <;> simp only [opt, h, decide_true, decide_false] <;> linarith

lemma mul_sub_add_pow {c J w s : ℝ} (tendstoAtTop : 0 ≤ J) (hc : J ≤ c) (hw : 0 ≤ w) (hs : 0 ≤ s) (h : s ≤ 4 ∨ w ≤ 4) :
    316 * (8 * c - J + w + s) ^ 2 + 17 / 2 * ((4 * c) ^ 2 + (3 * c + 5 * J) ^ 2 + 16 * (w ^ 2 + s ^ 2)) ≤
      1279 / 2 * ((4 * c + w) ^ 2 + (4 * c + s) ^ 2) + 10240 := by
  have h0 : 0 ≤ c := by linarith
  have a1 : (8 * c - J + w + s) ^ 2 ≤ (8 * c + w + s) ^ 2 - 12 * c * J := by
    nlinarith [mul_nonneg tendstoAtTop (by linarith : 0 ≤ 4 * c + 2 * (w + s) - J)]
  have a2 : (3 * c + 5 * J) ^ 2 ≤ 12 * c ^ 2 + 64 * c * J := by
    nlinarith [mul_nonneg tendstoAtTop (sub_nonneg.2 hc), mul_nonneg tendstoAtTop h0]
  have a3 : 2 * (w * s) ≤ (w ^ 2 + s ^ 2) / 2 + 32 := by
    rcases h with h | h <;> nlinarith [sq_nonneg (w - 2 * s), sq_nonneg (s - 2 * w)]
  nlinarith [mul_nonneg h0 tendstoAtTop, mul_nonneg h0 hw, mul_nonneg h0 hs, sq_nonneg w, sq_nonneg s, sq_nonneg c]

lemma mul_true_le_sum (μ : abbrevDivNotEq D arg74 → boolImpDef) : 4 * fn224 μ true ≤ ∑ g, 17 / 2 * ((mul10 true (μ g) 1 : ℝ) ^ 2 +
    ((mul10 true (μ g) 2 : ℝ) ^ 2 + 16 * (mul10 true (μ g) 3 : ℝ) ^ 2) + 16 * (mul10 true (μ g) 4 : ℝ) ^ 2) := by
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← (involutive_eq true 2).bijective.sum_comp (fun g => _ + _),
    ← (involutive_eq true 4).bijective.sum_comp (fun g => _ * _)]
  simp only [← sum_add_distrib, mul_sum, fn224, eq29]
  refine sum_le_sum fun g _ => ?_
  simp [Fin.sum_univ_five, sd, fn245]
  generalize (mul10 _ _ 1 : ℝ) = x, (mul10 _ _ 2 : ℝ) = y, (mul10 _ _ 3 : ℝ) = u, (mul10 _ _ 4 : ℝ) = v
  nlinarith [sq_nonneg (x - y), sq_nonneg (u - v),
    sq_nonneg (x - 16 * u), sq_nonneg (x - 16 * v), sq_nonneg (y - 16 * u), sq_nonneg (y - 16 * v)]

lemma aux137 (μ : abbrevDivNotEq D arg74 → boolImpDef) (h : ∀ g, ∃ J : ℕ, J ≤ field31 (μ g).1 ∧ (μ g).2 true + J = 8 * field31 (μ g).1 ∧
    (μ g).2 false = 3 * field31 (μ g).1 + 5 * J) : fn224 μ (opt μ) / 1279 ≤
      (∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (abbrevDivNotEq D arg74) := by
  have h2 : 316 * fn224 μ false + 4 * fn224 μ true ≤
      ∑ g, (1279 / 2 * (((μ g).1.1 : ℝ) ^ 2 + ((μ g).1.2 : ℝ) ^ 2) + 10240) := by
    refine (add_le_add_right (mul_true_le_sum μ) _).trans ?_
    rw [fn224, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    obtain ⟨J, x2, h6, h8⟩ := h g
    have h9 : ((μ g).2 true : ℝ) = 8 * field31 (μ g).1 - J := by rw [eq_sub_iff_add_eq]; exact_mod_cast h6
    have x3 := field_mul_le_min (μ g).1
    have h10 : min _ _ < field31 (μ g).1 * 4 + 4 := Nat.lt_div_mul_add (by omega)
    simp [eq29, Fin.sum_univ_five, sd, fn245, mul10, h9, h8]
    generalize field31 (μ g).1 = c, (μ g).1.1 = a, (μ g).1.2 = b at *
    obtain ⟨w, rfl⟩ : ∃ w, a = c * 4 + w := ⟨a - c * 4, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ w, b = c * 4 + w := ⟨b - c * 4, by omega⟩
    simp only [Nat.add_sub_cancel_left]; push_cast
    linarith [mul_sub_add_pow J.cast_nonneg (Nat.cast_le.2 x2) w.cast_nonneg s.cast_nonneg (by norm_cast; omega)]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h2
  have : (0 : ℝ) ≤ card (abbrevDivNotEq D arg74) := by positivity
  linarith [opt_le μ false, opt_le μ true]

def fn260 (s : boolImpDef) (f : ℕ) : boolImpDef := (s.1, fun row => cond row (s.2 true) (s.2 false - 5 * f))

lemma le_eq_gt_add_mul (μ : abbrevDivNotEq D arg74 → boolImpDef) (f : abbrevDivNotEq D arg74 → ℕ) (b g) :
    eq29 μ b g ≤ eq29 (fun g => fn260 (μ g) (f g)) b g + 5 * f (fn245 b 2 g) := by
  unfold eq29
  norm_cast
  cases b <;> simp [Fin.sum_univ_five, sd, mul10, fn260] <;> omega
lemma add_pow_le_one_add_mul_pow {δ a b : ℝ} (hδ : 0 < δ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  have := mul_nonneg (inv_pos.2 hδ).le (sq_nonneg (δ * a - b))
  have e : δ⁻¹ * (δ * a - b) ^ 2 = δ * a ^ 2 - 2 * a * b + δ⁻¹ * b ^ 2 := by field_simp; ring
  linarith
lemma opt_div_le_one {δ : ℝ} (hδ : 0 < δ) (μ : abbrevDivNotEq D arg74 → boolImpDef) (f : abbrevDivNotEq D arg74 → ℕ)
    (h : ∀ g, ∃ J : ℕ, J ≤ field31 (μ g).1 ∧ (μ g).2 true + J = 8 * field31 (μ g).1 ∧
      (μ g).2 false = 3 * field31 (μ g).1 + 5 * J + 5 * f g) : fn224 μ (opt μ) / 1279 ≤
      (1 + δ) * ((∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (abbrevDivNotEq D arg74)) +
        (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by
  obtain ⟨μ', hμ'⟩ : ∃ μ' : abbrevDivNotEq D arg74 → boolImpDef, μ' = fun g => fn260 (μ g) (f g) := ⟨_, rfl⟩
  have h1 := aux137 μ' fun g => by
    obtain ⟨J, x2, h6, h8⟩ := h g
    exact ⟨J, by simpa [hμ', fn260] using x2, by simpa [hμ', fn260] using h6, by simp [hμ', fn260, h8]⟩
  have h2 : fn224 μ (opt μ') ≤ (1 + δ) * fn224 μ' (opt μ') + (1 + δ⁻¹) * (25 * ∑ g, (f g : ℝ) ^ 2) := by
    rw [← (involutive_eq (opt μ') 2).bijective.sum_comp fun g => (f g : ℝ) ^ 2]
    simp only [fn224, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => le_trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (hμ' ▸ le_eq_gt_add_mul μ f _ g) 2) ((add_pow_le_one_add_mul_pow hδ).trans (le_of_eq (by ring)))
  have h3 : 0 ≤ (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + δ)
  simp only [show ∀ g, (μ' g).1 = (μ g).1 from fun g => by rw [hμ']; rfl] at h4
  linarith [opt_le μ (opt μ')]

end
end CoreLib.Counting.NSAux.NSEqZeroOr
