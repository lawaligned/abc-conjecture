import Arithmetic.E.Lifting.Lifts
import Arithmetic.CoreLib.ModP.AddOneMulLam

noncomputable section
namespace Arithmetic2.E.Lifting
open CoreLib CoreLib.ModP MetricCone
open Arithmetic2.NSDef (Def2 fn284 invPowDefDef fn75)

private theorem le62 {R x u e r : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u) (he : e ≤ u) (hr : r ≤ R - 1) : e + r * ((5 * x - 4) * u + 4 * u) ≤ (5 * (R * x) - 4) * u := by
  have h₁ : r * (5 * x * u) ≤ (R - 1) * (5 * x * u) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hu)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hu]

private theorem mul_one_mul_le {R x L r : ℝ} (hx : 1 ≤ x) (hL : 0 ≤ L) (hr : r ≤ R - 1) :
    L + r * ((2 * x - 1) * L + L) ≤ (2 * (R * x) - 1) * L := by
  have h₁ : r * (2 * x * L) ≤ (R - 1) * (2 * x * L) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hL)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hL]

private theorem mul_le_mul_div {J Δ : ℝ} (tendstoAtTop : 1 ≤ J) (hΔ : 1 ≤ 30 * Δ) :
    2 * J ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by
  have h8 : 0 ≤ Real.log J := Real.log_nonneg tendstoAtTop
  have hN : 2 * Real.log J + 2 ≤ ⌊2 * Real.log J + 3⌋₊ := by
    linarith [Nat.lt_floor_add_one (2 * Real.log J + 3)]
  have fn230 : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have h6 : (1 : ℝ) ≤ (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := one_le_pow₀ (by norm_num)
  calc 2 * J ≤ Real.exp 1 * J := by gcongr; linarith [Real.exp_one_gt_d9]
    _ = Real.exp (Real.log J + 1) := by rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    _ ≤ Real.exp (⌊2 * Real.log J + 3⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by rw [Real.exp_nat_mul]; gcongr
    _ ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := le_mul_of_one_le_left (by positivity) hΔ

private theorem le_and [K : Def2] {n : ℕ} [Arithmetic2.NSDef.Pred12 (n : ℝ)] [Arithmetic2.NSDef.Pred12 ((10 : ℕ) : ℝ)]
    {s : Sc} (hs : Def2.IsValid s) : 16 ≤ fn284 s ∧ fn284 s ≤ s.lam ∧ 20 ≤ s.logDefFilter n 10 ∧ 0 ≤ fn75 s ∧
      fn75 s ≤ s.lam ∧ s.lam ^ 219 + fn75 s * (n * (s.logDefFilter n 10 + 1)) ≤ s.lam ^ 256 ∧ (n : ℝ) ≤ s.lam ∧
      s.lam ^ 530 ≤ s.J := by
  have ht := Arithmetic2.NSDef.of_abs_iff.1 (Arithmetic2.NSDef.le254 16 (Arithmetic2.NSDef.le204 (by norm_num))) s hs
  obtain ⟨x3, x2, -⟩ := Arithmetic2.NSDef.of_abs_iff.1 Arithmetic2.NSDef.aux494 s hs
  obtain ⟨hΔ, h8, -⟩ := Arithmetic2.NSDef.of_abs_iff.1 (Arithmetic2.NSDef.le_logDef_and_logDef_le_add_mul n (C₀ := 10) (by norm_num)) s hs
  obtain ⟨σ₀, σ⟩ := Arithmetic2.NSDef.of_abs_iff.1 Arithmetic2.NSDef.zero_le_one_add_div_sqrt_mul s hs
  change 0 ≤ fn75 s at σ₀
  change fn75 s ≤ s.lam at σ
  have hn := Arithmetic2.NSDef.of_abs_iff.1 (Arithmetic2.NSDef.mul_pow_le_lam _ 1 (Arithmetic2.NSDef.mul_add_mul_add_le n 10)
    (Arithmetic2.NSDef.fn261 (by intro _ _; omega))) s hs
  have hT := Arithmetic2.NSDef.add_one_le n
  have hl : 2 ≤ s.lam := by linarith
  have h9 : (n : ℝ) * (s.logDefFilter n 10 + 1) ≤ s.lam := by
    refine le_trans ?_ hn
    push_cast at h8 ⊢
    rw [pow_one]
    have h₀ : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_left h8 h₀]
  have h₂ : s.lam ^ 2 ≤ s.lam ^ 219 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₃ : 2 * s.lam ^ 219 ≤ s.lam ^ 256 := by
    calc 2 * s.lam ^ 219 ≤ s.lam * s.lam ^ 219 := by gcongr
      _ = s.lam ^ 220 := by ring
      _ ≤ s.lam ^ 256 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨ht, x2, hΔ, σ₀, σ, ?_, by linarith [hs.1], hs.lam_pow_le K.le5⟩
  have := mul_le_mul σ h9 (by positivity) (by linarith)
  nlinarith [sq s.lam]

private theorem mul_add_le_pow {J lam σ n i w h : ℝ} (hl : 2 ≤ lam) (tendstoAtTop : lam ^ 530 ≤ J)
    (hσ : σ ≤ lam) (hn : n ≤ lam) (hi₀ : 0 ≤ i) (hi : i ≤ n) (hw₀ : 0 ≤ w) (hw : w ≤ 2 * J)
    (hh : h ≤ lam ^ 257) : σ * i * w + h ≤ J ^ 2 / 2 := by
  have isHomogeneousSubOne2 : 4 * lam ^ 258 ≤ J := by
    calc 4 * lam ^ 258 ≤ lam ^ 272 * lam ^ 258 := by
          gcongr
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ lam ^ 2 := by gcongr
            _ ≤ lam ^ 272 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = lam ^ 530 := by ring
      _ ≤ J := tendstoAtTop
  have h₁ : σ * i * w ≤ lam * lam * (2 * J) := by
    gcongr
    linarith
  have h₂ : 2 * lam ^ 2 ≤ lam ^ 258 := by
    calc 2 * lam ^ 2 ≤ lam ^ 256 * lam ^ 2 := by
          gcongr
          exact (show (2 : ℝ) ≤ lam ^ 1 by simpa using hl).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      _ = lam ^ 258 := by ring
  have h₃ : lam ^ 257 ≤ lam ^ 258 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₄ : 0 ≤ lam ^ 258 := by positivity
  have hJ1 : 1 ≤ J := le_trans (by nlinarith) isHomogeneousSubOne2
  nlinarith [mul_le_mul_of_nonneg_left isHomogeneousSubOne2 (show 0 ≤ J by linarith)]

theorem defGlobal4 : DefGlobalImpDefGlobal := by
  intro least eqEq7 K A d C n s _ _ _ 𝒮 hA adm hF hR
  have hs := adm.ok
  obtain ⟨ht, x2, hΔ, σ₀, σ, hσ, hnl, x3⟩ := le_and (n := n) hs
  have wide : OrderOneLe n s := ⟨adm.order, by have := adm.exponent; omega, hs⟩
  have hl : 2 ≤ s.lam := by linarith
  have tendstoAtTop : 1 ≤ s.J := le_trans (one_le_pow₀ (by linarith)) x3
  set L := s.lam ^ 256 with hL
  have h8 : 0 ≤ L := by positivity
  set R := 2 * Real.log s.J + 4
  have hR1 : 1 ≤ R := by linarith [Real.log_nonneg tendstoAtTop]
  set N := ⌊2 * Real.log s.J + 3⌋₊
  have h9 : (N : ℝ) ≤ R - 1 := by
    have := Nat.floor_le (show 0 ≤ 2 * Real.log s.J + 3 by linarith [Real.log_nonneg tendstoAtTop])
    linarith
  set u := invPowDiv (fn284 s) with hu
  set v := √(fn284 s) with fn94
  have h10 : 4 ≤ v := Real.le_sqrt_of_sq_le (by linarith)
  have h11 : v * v = fn284 s := Real.mul_self_sqrt (by linarith)
  have h14 : 0 < v := by linarith
  have h15 : 0 ≤ u := by
    rw [hu, invPowDiv, ← fn94]
    exact div_nonneg (pow_nonneg (inv_nonneg.2 (by linarith)) _) h14.le
  have h16 : invPowDefDef s 5 = v * u := by
    rw [hu, invPowDiv, invPowDefDef, ← fn94]
    field_simp
  have h17 : 2 * invPowDefDef s 6 ≤ u := by
    have h18 : invPowDefDef s 6 = invPowDefDef s 5 * (v⁻¹ * v⁻¹) := by
      rw [invPowDefDef, invPowDefDef, ← h11]
      ring
    have h5 : u = invPowDefDef s 5 * v⁻¹ := by rw [h16]; field_simp
    have hb : v⁻¹ ≤ 1 / 4 := by rw [← one_div]; gcongr
    have hb₀ : 0 ≤ v⁻¹ := by positivity
    have he₀ : 0 ≤ invPowDefDef s 5 := by rw [invPowDefDef]; positivity
    rw [h18, h5]
    nlinarith [mul_nonneg (mul_nonneg he₀ hb₀) (show 0 ≤ 1 - 2 * v⁻¹ by linarith)]
  have h19 : 0 ≤ invPowDefDef s 6 := by rw [invPowDefDef]; positivity
  have h6 : ∀ i ≤ n, 5 * R ^ i * u ≤ invPowDefDef s 5 := fun i hi => by
    rw [h16]
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₂ : 5 * R ^ n ≤ v := hR
    nlinarith [mul_le_mul_of_nonneg_right h₁ h15]
  have h20 : ∀ i ≤ n, 2 * R ^ i * L ≤ s.lam ^ 257 := fun i hi => by
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₂ : 5 * R ^ n ≤ v := hR
    have h₃ : v ≤ fn284 s := by nlinarith
    have : 2 * R ^ i ≤ s.lam := by linarith
    calc 2 * R ^ i * L ≤ s.lam * L := by gcongr
      _ = s.lam ^ 257 := by rw [hL]; ring
  have fn230 : ∀ (i w h : ℝ), 0 ≤ i → i ≤ n → 0 ≤ w → w ≤ 2 * s.J → h ≤ s.lam ^ 257 →
      fn75 s * i * w + h ≤ s.J ^ 2 / 2 := fun i w h hi₀ hi hw₀ hw hh =>
    mul_add_le_pow hl x3 σ hnl hi₀ hi hw₀ hw hh
  have main : ∀ j ≤ n, ∀ z : ℝ, 10 * s.logDefFilter n 10 ≤ z → z ≤ 2 * s.J →
      Arithmetic2.NSDef.PredImpExistsIsRatAdd d 𝒮 (fun p => (𝒮 p).T.G j) z ((5 * R ^ j - 4) * u) (fn75 s * j * z + (2 * R ^ j - 1) * L) := by
    intro j
    induction j with
    | zero =>
      intro _ z hz₁ hz₂
      have h0 := Arithmetic2.NSDef.of_abs_iff.1 (Arithmetic2.NSDef.mulLog_zero (n := n) hA le_rfl 2 6) s hs 𝒮 z hz₁ hz₂
      refine Arithmetic2.NSDef.predImp17 h0 (by simp; linarith) ?_
      simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add]
      linarith [one_le_pow₀ (M₀ := ℝ) (n := 256) (by linarith : (1 : ℝ) ≤ s.lam)]
    | succ j ih =>
      intro hj z hz₁ hz₂
      have hx : 1 ≤ R ^ j := one_le_pow₀ hR1
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      let P : ℕ → ℝ → ℝ → Prop := fun r _ w => Arithmetic2.NSDef.PredImpExistsIsRatAdd d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) w
        (2 * invPowDefDef s 6 + r * ((5 * R ^ j - 4) * u + 4 * u))
        (fn75 s * ((j : ℝ) + 1) * w + L + r * ((2 * R ^ j - 1) * L + L))
      have hE : ∀ r : ℕ, r ≤ N → 2 * invPowDefDef s 6 + r * ((5 * R ^ j - 4) * u + 4 * u) ≤ (5 * R ^ (j + 1) - 4) * u :=
        fun r hr => by
          rw [pow_succ, mul_comm _ R]
          exact le62 hx h15 (by linarith) ((Nat.cast_le.2 hr).trans h9)
      have hH : ∀ r : ℕ, r ≤ N → L + r * ((2 * R ^ j - 1) * L + L) ≤ (2 * R ^ (j + 1) - 1) * L :=
        fun r hr => by
          rw [pow_succ, mul_comm _ R]
          exact mul_one_mul_le hx h8 ((Nat.cast_le.2 hr).trans h9)
      have base : ∀ (r : ℕ) (w : ℝ), 10 * s.logDefFilter n 10 ≤ w → w ≤ 30 * s.logDefFilter n 10 → P r 1 w := fun r w h₁ h₂ => by
        refine Arithmetic2.NSDef.predImp17 (least 𝒮 hA adm hF (j + 1) hj w (by linarith) h₂) ?_ ?_
        · have : 0 ≤ (r : ℝ) * ((5 * R ^ j - 4) * u + 4 * u) :=
            mul_nonneg r.cast_nonneg (by nlinarith)
          linarith
        · have : 0 ≤ (r : ℝ) * ((2 * R ^ j - 1) * L + L) := mul_nonneg r.cast_nonneg (by nlinarith)
          have : 0 ≤ fn75 s * ((j : ℝ) + 1) * w := mul_nonneg (by positivity) (by linarith)
          linarith
      have step : ∀ r < N, ∀ (α w : ℝ), 30 * s.logDefFilter n 10 ≤ w → w ≤ 2 * s.J → 1 - r * 0 ≤ α → α ≤ 1 →
          P r α (w / 2 + s.logDefFilter n 10) → P (r + 1) (α - 0) w := fun r hr α w h₁ h₂ _ _ H => by
        obtain ⟨-, q₁, q₂⟩ := NSImpImp2.one_le_expDiv_and (show 0 ≤ w by linarith)
        have hr' : (r : ℝ) ≤ R - 1 := (Nat.cast_le.2 hr.le).trans h9
        have H₂ := ih (by omega) (w - Real.log (expDivTheorem w)) (by linarith) (by linarith)
        have e₁ := hE r hr.le
        have d₁ := hH r hr.le
        have p₁ := h6 (j + 1) hj
        have p₀ := h6 j (by omega)
        have g₁ := h20 (j + 1) hj
        have g₀ := h20 j (by omega)
        have i₀ : (5 * R ^ j - 4) * u = 5 * R ^ j * u - 4 * u := by ring
        have i₁ : (5 * R ^ (j + 1) - 4) * u = 5 * R ^ (j + 1) * u - 4 * u := by ring
        have i₂ : (2 * R ^ j - 1) * L = 2 * R ^ j * L - L := by ring
        have i₃ : (2 * R ^ (j + 1) - 1) * L = 2 * R ^ (j + 1) * L - L := by ring
        have hε₂ : (5 * R ^ j - 4) * u ≤ invPowDefDef s 5 := by linarith
        have h22 : fn75 s * ((j : ℝ) + 1) * (w / 2 + s.logDefFilter n 10) + L + r * ((2 * R ^ j - 1) * L + L) ≤
            s.J ^ 2 / 2 := by
          have := fn230 ((j : ℝ) + 1) (w / 2 + s.logDefFilter n 10) (L + r * ((2 * R ^ j - 1) * L + L)) (by positivity) hj'
            (by linarith) (by linarith) (by linarith)
          linarith
        have x4 := fn230 j (w - Real.log (expDivTheorem w)) ((2 * R ^ j - 1) * L) j.cast_nonneg (by linarith) (by linarith)
          (by linarith) (by linarith)
        have D := eqEq7 (j := j) 𝒮 w (2 * invPowDefDef s 6 + r * ((5 * R ^ j - 4) * u + 4 * u)) ((5 * R ^ j - 4) * u)
          (fn75 s * ((j : ℝ) + 1) * (w / 2 + s.logDefFilter n 10) + L + r * ((2 * R ^ j - 1) * L + L))
          (fn75 s * j * (w - Real.log (expDivTheorem w)) + (2 * R ^ j - 1) * L) hA wide hF (by omega) h₁ h₂
          (by linarith) hε₂ h22 x4 H H₂
        refine Arithmetic2.NSDef.predImp17 D (le_of_eq (by push_cast; ring)) ?_
        have x5 := mul_le_mul_of_nonneg_left (NSImpImp2.add_one_mul_div (Δ := s.logDefFilter n 10) j.cast_nonneg hj'
          (by linarith) q₁ q₂) σ₀
        push_cast
        linear_combination x5 + hσ
      obtain ⟨α, -, -, HP⟩ := NSImpImp2.one_sub_mul_le (P := P) (Z := 2 * s.J) (h := 0) (N := N) (by linarith) le_rfl
        base step N le_rfl z hz₁ hz₂ (hz₂.trans (mul_le_mul_div tendstoAtTop (by linarith)))
      refine Arithmetic2.NSDef.predImp17 HP (hE N le_rfl) ?_
      push_cast
      linarith [hH N le_rfl]
  exact main

end Arithmetic2.E.Lifting
