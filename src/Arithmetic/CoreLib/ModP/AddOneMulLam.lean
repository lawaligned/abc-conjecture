module

public import Arithmetic.CoreLib.ModP.OneLeExpDivAnd

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSImpImp2
open MetricCone

theorem one_sub_mul_le {P : ℕ → ℝ → ℝ → Prop} {Δ Z h : ℝ} {N : ℕ} (hΔ : 0 ≤ Δ) (hh : 0 ≤ h)
    (base : ∀ r z, 10 * Δ ≤ z → z ≤ 30 * Δ → P r 1 z)
    (step : ∀ r < N, ∀ α z, 30 * Δ ≤ z → z ≤ Z → 1 - r * h ≤ α → α ≤ 1 → P r α (z / 2 + Δ) → P (r + 1) (α - h) z) :
    ∀ r ≤ N, ∀ z, 10 * Δ ≤ z → z ≤ Z → z ≤ 30 * Δ * (5 / 3) ^ r → ∃ α, 1 - r * h ≤ α ∧ α ≤ 1 ∧ P r α z := by
  intro r
  induction r with
  | zero => exact fun _ z h₁ _ h₂ => ⟨1, by simp, le_rfl, base 0 z h₁ (by simpa using h₂)⟩
  | succ r ih =>
    intro hr z h₁ h₂ h₃
    rcases le_total z (30 * Δ) with hz | hz
    · exact ⟨1, sub_le_self _ (by positivity), le_rfl, base _ z h₁ hz⟩
    · rw [pow_succ] at h₃
      obtain ⟨α, a₁, a₂, hP⟩ := ih (by omega) (z / 2 + Δ) (by linarith) (by linarith) (by linarith)
      exact ⟨α - h, by push_cast; linarith, by linarith, step r hr α z hz h₂ a₁ a₂ hP⟩

theorem mul_le_div_pow (C₁ : ℝ) : ∀ᶠ s : Sc in abs5, C₁ * s.J ≤ (5 / 3) ^ ⌊5 * s.t⌋₊ := by
  filter_upwards [le269 C₁, le269 1, le254 1] with s hC tendstoAtTop ht
  have hN : 4 * s.t ≤ ⌊5 * s.t⌋₊ := by linarith [Nat.lt_floor_add_one (5 * s.t)]
  have fn230 : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  calc C₁ * s.J ≤ s.J * s.J := by gcongr
    _ = Real.exp (s.t + s.t) := by rw [Real.exp_add, Sc.t, Real.exp_log (by linarith)]
    _ ≤ Real.exp (⌊5 * s.t⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ _ := by rw [Real.exp_nat_mul]; gcongr

theorem le_pow_and_pow {κ : ℕ} (hκ : 1 ≤ κ) : ∀ᶠ s : Sc in abs5, 5 ≤ ⌈s.t ^ κ⌉₊ ∧ s.t ^ κ ≤ ⌈s.t ^ κ⌉₊ ∧
    (⌈s.t ^ κ⌉₊ : ℝ) ≤ 2 * s.t ^ κ := by
  filter_upwards [le254 5] with s ht
  have h : 5 ≤ s.t ^ κ := ht.trans (le_self_pow₀ (by linarith) (by omega))
  exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _), Nat.le_ceil _,
    by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.t ^ κ by linarith)]⟩

def mulMul (s : Sc) (κ : ℕ) (k r : ℝ) : ℝ :=
  s.invPowDefDef (κ + 5) + r * (s.invPowDefDef (κ + 6) + 2 * s.invPow * √(logRatio s.invPow) / k + s.invPowDefDef (κ + 5))

theorem mul_mulMul_add_invPow {n : ℕ} (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in abs5, ∀ k r : ℝ, 0 < k → k ≤ 2 * s.t ^ κ →
    r ≤ 5 * s.t → k * (mulMul s κ k r + s.invPowDefDef (κ + 6)) ≤ √(logRatio s.invPow) / (16 * √n * √s.t) := by
  filter_upwards [inv_div_le_sqrt, le254 ((928 * √n) ^ 2), le254 1, zero_lt_invPow_and_antitone_invPow_and]
    with s ⟨hw, _⟩ hn' ht ⟨pos, anti, _⟩ k r hk x2 hr
  have ht₀ : 0 < s.t := by linarith
  have hn₀ : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hu : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have h₅ : k * s.invPowDefDef (κ + 5) ≤ 2 * s.t⁻¹ ^ 5 :=
    calc k * s.invPowDefDef (κ + 5) ≤ 2 * s.t ^ κ * s.invPowDefDef (κ + 5) := by gcongr; exact (pos _).le
      _ = 2 * (s.t * s.t⁻¹) ^ κ * s.t⁻¹ ^ 5 := by rw [Sc.invPowDefDef];      ring
      _ = 2 * s.t⁻¹ ^ 5 := by rw [mul_inv_cancel₀ ht₀.ne', one_pow,     mul_one]
  have h₆ : k * s.invPowDefDef (κ + 6) ≤ 2 * s.t⁻¹ ^ 5 := le_trans (by gcongr; exact anti (by omega)) h₅
  have h₀ : 0 ≤ k * s.invPowDefDef (κ + 6) + 2 * s.t⁻¹ ^ 2 * √(logRatio s.invPow) + k * s.invPowDefDef (κ + 5) := by
    have := pos (κ + 5)
    have := pos (κ + 6)
    positivity
  have hp : s.t⁻¹ ^ 4 ≤ s.t⁻¹ * (2 * √(logRatio s.invPow)) :=
    calc s.t⁻¹ ^ 4 ≤ s.t⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
      _ ≤ _ := by rw [sq]; gcongr; linarith
  have hp' : s.t⁻¹ ^ 5 ≤ s.t⁻¹ ^ 4 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
  calc k * (mulMul s κ k r + s.invPowDefDef (κ + 6)) = k * s.invPowDefDef (κ + 5) + k * s.invPowDefDef (κ + 6) +
        r * (k * s.invPowDefDef (κ + 6) + 2 * s.t⁻¹ ^ 2 * √(logRatio s.invPow) + k * s.invPowDefDef (κ + 5)) := by
        rw [mulMul, show s.invPow = s.t⁻¹ ^ 2 from rfl]
        generalize s.t⁻¹ = u
        field_simp
        ring
    _ ≤ 2 * s.t⁻¹ ^ 5 + 2 * s.t⁻¹ ^ 5 + 5 * s.t * (2 * s.t⁻¹ ^ 5 + 2 * s.t⁻¹ ^ 2 * √(logRatio s.invPow) + 2 * s.t⁻¹ ^ 5) := by
        gcongr
    _ = 4 * s.t⁻¹ ^ 5 + 20 * s.t⁻¹ ^ 4 + 10 * (s.t⁻¹ * √(logRatio s.invPow)) := by field_simp; ring
    _ ≤ 58 * (s.t⁻¹ * √(logRatio s.invPow)) := by linarith
    _ = √(logRatio s.invPow) / (16 * √n * √s.t) * (928 * √n / √s.t) := by
        rw [div_mul_div_comm, mul_assoc _ √s.t, Real.mul_self_sqrt ht₀.le]
        field_simp
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le hn'))

theorem mul_one_div_le (a : ℕ) : ∀ᶠ s : Sc in abs5, ∀ k r : ℝ, s.t ^ (a + 3) ≤ k → 0 ≤ r → r ≤ 5 * s.t →
    r * (1 / k) ≤ 1 / 2 ∧ mulMul s (a + 3) k r + r * (1 / k) * √(logRatio s.invPow) ≤ s.invPowDefDef a := by
  filter_upwards [inv_div_le_sqrt, le254 4, zero_lt_invPow_and_antitone_invPow_and, mul_pow_mul_invPow_add_one_le 26 0 (a + 2)]
    with s ⟨_, hw⟩ ht ⟨pos, anti, _⟩ h6 k r hk hr₀ hr
  have ht₀ : 0 < s.t := by linarith
  have hu : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hk' : 1 / k ≤ s.invPowDefDef (a + 3) := by rw [Sc.invPowDefDef, inv_pow, one_div]; gcongr
  have hk₀ : 0 ≤ 1 / k := one_div_nonneg.2 (le_trans (by positivity) hk)
  have fn94 := (pos (a + 3)).le
  constructor
  · calc r * (1 / k) ≤ 5 * s.t * s.invPowDefDef 3 := by gcongr; exact hk'.trans (anti (by omega))
      _ = 5 / s.t ^ 2 := by rw [Sc.invPowDefDef]; field_simp
      _ ≤ 5 / 4 ^ 2 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  · have next : ∀ b, a + 4 ≤ b → s.invPowDefDef b ≤ s.t⁻¹ * s.invPowDefDef (a + 3) := fun b hb => (anti hb).trans_eq (pow_succ' _ _)
    have hη : s.invPow ≤ 1 := pow_le_one₀ (show 0 ≤ s.t⁻¹ by positivity) hu
    have h₁ : 2 * s.invPow * √(logRatio s.invPow) / k ≤ 2 * 1 * s.t⁻¹ * s.invPowDefDef (a + 3) := by
      rw [div_eq_mul_one_div]
      gcongr
    rw [pow_zero, mul_one] at h6
    calc mulMul s (a + 3) k r + r * (1 / k) * √(logRatio s.invPow) ≤ s.invPowDefDef (a + 3) + 5 * s.t * (s.t⁻¹ * s.invPowDefDef (a + 3) +
          2 * 1 * s.t⁻¹ * s.invPowDefDef (a + 3) + s.t⁻¹ * s.invPowDefDef (a + 3)) + 5 * s.t * s.invPowDefDef (a + 3) * s.t⁻¹ := by
          have := mul_le_mul_of_nonneg_left (add_le_add_three (next (a + 3 + 6) (by omega)) h₁
            (next (a + 3 + 5) (by omega))) hr₀
          unfold mulMul
          refine add_le_add (add_le_add (anti (by omega)) (this.trans ?_)) ?_ <;> gcongr
      _ = 26 * s.invPowDefDef (a + 3) := by field_simp; ring
      _ ≤ s.invPowDefDef a := h6.trans (anti (by omega))

theorem add_one_mul_div {j n z Δ q : ℝ} (h6 : 0 ≤ j) (hj : j + 1 ≤ n) (hΔ : 0 ≤ Δ) (h₁ : z / 2 - 1 ≤ q) (h₂ : q ≤ z / 2) :
    (j + 1) * (z / 2 + Δ) + j * (z - q) + q ≤ (j + 1) * z + n * (Δ + 1) := by
  nlinarith [mul_le_mul_of_nonneg_left h₁ h6, mul_le_mul_of_nonneg_right hj hΔ]

theorem add_one_mul_lam (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (C₁ : ℝ) (c c' : ℕ) : ∃ M : ℕ, ∀ᶠ s : Sc in abs5,
    s.lam ^ c + s.lam ^ c' + s.fn75 * (n * (s.logDefFilter n C₀ + 1)) ≤ s.lam ^ M ∧
    ∀ j z r : ℝ, j ≤ n → 0 ≤ z → z ≤ C₁ * s.J → r ≤ 5 * s.t →
      (r + 1) * s.lam ^ M ≤ s.lam ^ (M + 1) ∧ s.fn75 * j * z + (r + 1) * s.lam ^ M ≤ s.J ^ 2 / 2 := by
  refine ⟨c + c' + 1 + 2 + 1, ?_⟩
  filter_upwards [zero_le_one_add_div_sqrt_mul, le_logDef_and_logDef_le_add_mul n (C₀ := C₀) (by omega), mul_pow_le_lam (n * ((n + 4) * C₀ + 22)) 1, mul_pow_le_lam 6 1,
    mul_lam_pow_le (4 * n * C₁) 1, mul_lam_pow_le 1 (c + c' + 1 + 2 + 1 + 1), aux494, le269 4]
    with s ⟨σ₀, σ⟩ ⟨x2, hΔ, _⟩ hn h6 hC hM ⟨ht, x3, _⟩ tendstoAtTop
  have hl : 2 ≤ s.lam := ht.trans x3
  rw [pow_one] at hn h6 hC
  refine ⟨?_, fun j z r hj hz hzJ hr => ?_⟩
  · have h₁ : n * (s.logDefFilter n C₀ + 1) ≤ s.lam := le_trans (by rw [mul_assoc]; gcongr; linarith) hn
    have h₂ : s.fn75 * (n * (s.logDefFilter n C₀ + 1)) ≤ s.lam * s.lam :=
      mul_le_mul σ h₁ (mul_nonneg n.cast_nonneg (by linarith)) (by linarith)
    linarith [pow_add_pow_le_pow_add hl c c', pow_add_pow_le_pow_add hl (c + c' + 1) 2]
  · have h₁ : (r + 1) * s.lam ^ (c + c' + 1 + 2 + 1) ≤ s.lam ^ (c + c' + 1 + 2 + 1 + 1) := by
      rw [pow_succ' _ (c + c' + 1 + 2 + 1)]
      gcongr
      linarith
    have h₂ : s.fn75 * j * z ≤ s.lam * n * (C₁ * s.J) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj σ₀) hz).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right σ n.cast_nonneg) hzJ hz (mul_nonneg (by linarith) n.cast_nonneg))
    have h₃ : 4 * n * C₁ * s.lam * s.J ≤ s.J * s.J := by gcongr
    exact ⟨h₁, by nlinarith⟩

end CoreLib.ModP.NSImpImp2
