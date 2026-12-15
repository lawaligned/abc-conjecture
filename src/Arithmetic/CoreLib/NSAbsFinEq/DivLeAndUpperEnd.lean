module

public import Arithmetic.CoreLib.ModP.WindowInd

@[expose] public section

open scoped BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSEq21

theorem sum_mem_range_mul_pow_mul_log {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (K : ℕ) :
    ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ ≤ a * ρ ^ K - a ∧
      a * ρ ^ K - a ≤ ρ * ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ := by
  have low : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos hρ
  have high : ρ - 1 ≤ ρ * Real.log ρ := by
    have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hρ) hρ.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ hρ.ne'] at this
  induction K with
  | zero => simp
  | succ K ih =>
    have pos : 0 ≤ a * ρ ^ K := by positivity
    rw [Finset.sum_range_succ, pow_succ]
    constructor
    · linarith [ih.1, mul_le_mul_of_nonneg_left low pos]
    · linarith [ih.2, mul_le_mul_of_nonneg_left high pos]

def div2 (η : ℝ) : ℝ := (1 + η / 2) / (1 - η / 4)
def count2 (θ η : ℝ) : ℕ := ⌊Real.log θ⁻¹ / ModP.logRatio η⌋₊
def mul9 (θ η L : ℝ) (k : ℕ) : ℝ := θ * L * div2 η ^ k / (1 - η / 4)
def field24 (θ η L : ℝ) : Finset ℝ := (Finset.range (count2 θ η)).image (mul9 θ η L)

variable {θ η L : ℝ}

theorem one_lt_div_and (hη : 0 < η) (h6 : η < 1 / 4) : 1 < div2 η ∧ div2 η ≤ 1 + η ∧ η / 2 ≤ ModP.logRatio η := by
  have pos : 0 < 1 - η / 4 := by linarith
  refine ⟨(one_lt_div pos).2 (by linarith), (div_le_iff₀ pos).2 (by nlinarith), ?_⟩
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith

theorem mul_eq_mul_div_pow (h6 : η < 1 / 4) (k : ℕ) : ModP.lo η (mul9 θ η L k) = θ * L * div2 η ^ k :=
  div_mul_cancel₀ _ (by linarith)

theorem upperEnd_mul_eq_mul (k : ℕ) : ModP.upperEnd η (mul9 θ η L k) = θ * L * div2 η ^ (k + 1) := by
  rw [ModP.upperEnd, mul9, pow_succ, ← mul_assoc, div2]
  ring

theorem strictMono_mul (h0 : 1 / 2 ≤ θ) (hη : 0 < η) (h6 : η < 1 / 4) (hL : 0 < L) :
    StrictMono (mul9 θ η L) := fun _ _ h =>
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (one_lt_div_and hη h6).1 h)
    (mul_pos (by linarith) hL)) (by linarith)

theorem mul_div_pow_count2 (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (h6 : η < 1 / 4) :
    θ * div2 η ^ count2 θ η ≤ 1 ∧ 1 - η ≤ θ * div2 η ^ count2 θ η ∧ (count2 θ η : ℝ) ≤ 2 / η := by
  obtain ⟨r₁, r₂, w⟩ := one_lt_div_and hη h6
  have hθ : 0 < θ := by linarith
  have hw : 0 < ModP.logRatio η := by linarith
  have h9 : 0 ≤ Real.log θ⁻¹ := Real.log_nonneg ((one_le_inv₀ hθ).2 h1.le)
  have h10 : Real.log θ⁻¹ ≤ 1 := by
    have : θ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hθ two_pos]; linarith
    linarith [Real.log_le_sub_one_of_pos (inv_pos.2 hθ)]
  have below : (count2 θ η : ℝ) ≤ Real.log θ⁻¹ / ModP.logRatio η := Nat.floor_le (div_nonneg h9 hw.le)
  have above : Real.log θ⁻¹ / ModP.logRatio η < (count2 θ η + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one _
  have power : ∀ k : ℕ, Real.log (div2 η ^ k) = k * ModP.logRatio η := fun k => Real.log_pow _ _
  rw [le_div_iff₀ hw] at below
  rw [div_lt_iff₀ hw, ← power, Real.log_lt_log_iff (inv_pos.2 hθ) (by positivity), inv_lt_iff_one_lt_mul₀' hθ,
    pow_succ, ← mul_assoc] at above
  have last : θ * div2 η ^ count2 θ η ≤ 1 := by
    rwa [← power, Real.log_le_log_iff (by positivity) (inv_pos.2 hθ), le_inv_comm₀ (by positivity) hθ,
      ← one_div, le_div_iff₀ (by positivity)] at below
  refine ⟨last, ?_, ?_⟩
  · have pos : 0 < θ * div2 η ^ count2 θ η := by positivity
    nlinarith [mul_le_mul_of_nonneg_left r₂ pos.le]
  · rw [le_div_iff₀ hη]
    linarith [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) (count2 θ η))]

variable (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (h6 : η < 1 / 4) (hL : 0 < L)
include h0 h1 hη h6 hL

theorem div_le_and_upperEnd : ∀ l ∈ field24 θ η L, L / 2 ≤ l ∧ ModP.upperEnd η l ≤ L := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
  have r₁ := (one_lt_div_and hη h6).1.le
  have pos : 0 < θ * L := mul_pos (by linarith) hL
  constructor
  · rw [mul9, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ r₁ (n := k)) pos.le]
  · rw [upperEnd_mul_eq_mul]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r₁ (show k + 1 ≤ _ from Finset.mem_range.1 hk)) pos.le
    linarith [mul_le_mul_of_nonneg_right (mul_div_pow_count2 h0 h1 hη h6).1 hL.le]

omit h1 in
theorem upperEnd_le : ∀ l ∈ field24 θ η L, ∀ l' ∈ field24 θ η L, l < l' → ModP.upperEnd η l ≤ ModP.lo η l' := by
  intro l hl l' hl' h
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hl'
  rw [upperEnd_mul_eq_mul, mul_eq_mul_div_pow h6]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_lt_div_and hη h6).1.le
    ((strictMono_mul h0 hη h6 hL).lt_iff_lt.1 h)) (mul_pos (by linarith) hL).le

omit hL in
theorem field_card_le_div : ((field24 θ η L).card : ℝ) ≤ 2 / η := by
  refine le_trans ?_ (mul_div_pow_count2 h0 h1 hη h6).2.2
  exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range _)

omit h1 in
theorem sum_mem_field_eq (f : ℝ → ℝ) :
    ∑ l ∈ field24 θ η L, f (ModP.lo η l) = ∑ k ∈ Finset.range (count2 θ η), f (θ * L * div2 η ^ k) := by
  rw [field24, Finset.sum_image (strictMono_mul h0 hη h6 hL).injective.injOn]
  simp only [mul_eq_mul_div_pow h6]

theorem abs_sum_mem_field : |∑ l ∈ field24 θ η L, ModP.lo η l * ModP.logRatio η - (1 - θ) * L| ≤ 3 * η * L := by
  obtain ⟨r₁, r₂, w⟩ := one_lt_div_and hη h6
  obtain ⟨c₁, c₂, -⟩ := mul_div_pow_count2 h0 h1 hη h6
  obtain ⟨s₁, s₂⟩ := sum_mem_range_mul_pow_mul_log (mul_pos (by linarith : 0 < θ) hL).le (one_pos.trans r₁) (count2 θ η)
  rw [sum_mem_field_eq h0 hη h6 hL (· * ModP.logRatio η)]
  change |∑ k ∈ _, _ * Real.log (div2 η) - _| ≤ _
  set S := ∑ k ∈ Finset.range (count2 θ η), θ * L * div2 η ^ k * Real.log (div2 η)
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (Real.log_nonneg r₁.le)
  have d₁ := mul_le_mul_of_nonneg_right c₁ hL.le
  have d₂ := mul_le_mul_of_nonneg_right c₂ hL.le
  have d₃ := mul_le_mul_of_nonneg_right r₂ S₀
  have h8 : η * S ≤ η * L := mul_le_mul_of_nonneg_left (by nlinarith) hη.le
  rw [abs_le]
  constructor <;> nlinarith

theorem aux362 :
    |∑ l ∈ field24 θ η L, ModP.lo η l ^ 2 * ModP.logRatio η - (1 - θ ^ 2) / 2 * L ^ 2| ≤ 3 * η * L ^ 2 := by
  obtain ⟨r₁, r₂, w⟩ := one_lt_div_and hη h6
  obtain ⟨c₁, c₂, -⟩ := mul_div_pow_count2 h0 h1 hη h6
  obtain ⟨s₁, s₂⟩ := sum_mem_range_mul_pow_mul_log (sq_nonneg (θ * L)) (pow_pos (one_pos.trans r₁) 2) (count2 θ η)
  rw [sum_mem_field_eq h0 hη h6 hL (· ^ 2 * ModP.logRatio η)]
  set S := ∑ k ∈ Finset.range (count2 θ η), (θ * L * div2 η ^ k) ^ 2 * ModP.logRatio η
  have h9 : ∑ k ∈ Finset.range (count2 θ η), (θ * L) ^ 2 * (div2 η ^ 2) ^ k * Real.log (div2 η ^ 2) = 2 * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_pow, pow_right_comm]
    change _ = 2 * (_ * Real.log (div2 η))
    push_cast
    ring
  have last : (θ * L) ^ 2 * (div2 η ^ 2) ^ count2 θ η = (θ * div2 η ^ count2 θ η) ^ 2 * L ^ 2 := by
    rw [pow_right_comm]
    ring
  rw [h9, last] at s₁ s₂
  set u := θ * div2 η ^ count2 θ η
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (by linarith)
  have d₁ : u ^ 2 * L ^ 2 ≤ 1 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have d₂ : (1 - 2 * η) * L ^ 2 ≤ u ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have d₃ : div2 η ^ 2 * (2 * S) ≤ (1 + 3 * η) * (2 * S) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have h8 : η * (2 * S) ≤ η * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (θ * L)]) hη.le
  have h10 : 0 ≤ η * L ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

end CoreLib.NSAbsFinEq.NSEq21
