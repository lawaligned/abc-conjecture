import Arithmetic.E.NSIsUniformP.MulPowMulToNNRealDef

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP
open Arithmetic2.NSDef (Def2 fn284 invPow invPowDefDef)

private theorem logRatio_sub_logRatio_le {η η' : ℝ} (h0 : 0 ≤ η) (hle : η ≤ η') (h1 : η' ≤ 1) :
    logRatio η' - logRatio η ≤ η' - η := by
  have hA : 0 < 1 + η / 2 := by linarith
  have hB : 0 < 1 - η / 4 := by linarith
  have hA' : 0 < 1 + η' / 2 := by linarith
  have hB' : 0 < 1 - η' / 4 := by linarith
  unfold logRatio
  rw [← Real.log_div (div_pos hA' hB').ne' (div_pos hA hB).ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (div_pos hA' hB') (div_pos hA hB))).trans ?_
  rw [div_div_div_eq, sub_le_iff_le_add, div_le_iff₀ (mul_pos hB' hA)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hle) h0) (by linarith : (0 : ℝ) ≤ 4 - η'),
    mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 h1)]

private theorem logRatio_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : logRatio η ≤ η := by
  have h := logRatio_sub_logRatio_le le_rfl h0 h1
  simpa [logRatio] using h

section Bounds
variable [K : Def2] {n a : ℕ} {s : Sc}

private theorem pow_mul_add_one_pow_le [hn : NSDef.Pred12 (n : ℝ)] (h : Pred6 n a s) : 10 ^ 6 * ((n : ℝ) + 1) ^ 3 ≤ fn284 s := by
  refine le_trans ?_ h.ok.1
  have := hn.le
  unfold Def2.T
  gcongr

private theorem pow_mul_add_one_le [NSDef.Pred12 (n : ℝ)] (h : Pred6 n a s) : 10 ^ 6 * ((n : ℝ) + 1) ≤ fn284 s := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith [pow_mul_add_one_pow_le h]

private theorem le171 [NSDef.Pred12 (n : ℝ)] (h : Pred6 n a s) : fn284 s ≤ s.J := by
  have ht : 1 ≤ fn284 s := by linarith [pow_mul_add_one_le h, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have h6 : K.al ≠ 0 := by have := h.exponent; omega
  have hl : fn284 s ≤ s.lam := (le_self_pow₀ ht h6).trans h.ok.2.1
  have hbe : K.be ≠ 0 := by have := K.le5; omega
  exact hl.trans ((le_self_pow₀ (ht.trans hl) hbe).trans h.ok.2.2.1)

private theorem mulPow_eq_mul_pow (h : 0 ≤ fn284 s) : (mulPowMulToNNRealDef n a s : ℝ) = 8 * n * fn284 s ^ (2 * a) :=
  Real.coe_toNNReal _ (by positivity)

omit K in
private theorem mul_pow_le_add_one (tendstoAtTop : 6 ≤ s.J) (k : ℕ) : 2 * (s.fn65 n 10 k : ℝ) * s.J ^ 45 ≤ s.fn65 n 10 (k + 1) := by
  simp only [Sc.fn65]
  push_cast
  have hJ1 : 1 ≤ s.J := by linarith
  have hB : s.J ^ 60 ≤ (s.eqEq16 n 10 : ℝ) := by
    refine (pow_le_pow_right₀ hJ1 (show 60 ≤ (n + 4) * 10 + 20 by omega)).trans ?_
    simp only [Sc.eqEq16]
    exact Nat.le_ceil _
  have hX : 1 ≤ (s.eqEq16 n 10 : ℝ) ^ k := one_le_pow₀ ((one_le_pow₀ hJ1).trans hB)
  have hY : 0 ≤ s.J ^ 45 := by positivity
  have h6 : 6 ≤ s.J ^ 15 := tendstoAtTop.trans (le_self_pow₀ hJ1 (by norm_num))
  have h1 : 6 * ((s.eqEq16 n 10 : ℝ) ^ k * s.J ^ 45) ≤ (s.eqEq16 n 10 : ℝ) ^ k * s.eqEq16 n 10 := by
    have : s.J ^ 60 = s.J ^ 45 * s.J ^ 15 := by rw [← pow_add]
    nlinarith [mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ (s.eqEq16 n 10 : ℝ) ^ k),
      mul_le_mul_of_nonneg_left h6 (mul_nonneg (by linarith : (0 : ℝ) ≤ (s.eqEq16 n 10 : ℝ) ^ k) hY)]
  have h2 : s.J ^ 45 ≤ (s.eqEq16 n 10 : ℝ) ^ k * s.J ^ 45 := by nlinarith
  calc 2 * ((s.eqEq16 n 10 : ℝ) ^ k + 2) * s.J ^ 45 = 2 * ((s.eqEq16 n 10 : ℝ) ^ k * s.J ^ 45) + 4 * s.J ^ 45 := by ring
    _ ≤ (s.eqEq16 n 10 : ℝ) ^ k * s.eqEq16 n 10 := by linarith
    _ ≤ (s.eqEq16 n 10 : ℝ) ^ (k + 1) + 2 := by rw [pow_succ]; linarith

omit K in
private theorem mul_pow_add_pow_add_pow (tendstoAtTop : 3 ≤ s.J) :
    (size n s 0 : ℝ) ≤ s.J ^ ((10 * n + 61) * (3 * n + 51) + 1) := by
  have hJ1 : 1 ≤ s.J := by linarith
  simp only [size, Sc.fn65, Nat.sub_zero]
  push_cast
  have hb : (s.eqEq16 n 10 : ℝ) ≤ s.J ^ (10 * n + 61) := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20))
    have h2 : (1 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20) := one_le_pow₀ hJ1
    have h3 : s.J ^ (10 * n + 61) = s.J ^ ((n + 4) * 10 + 20) * s.J := by
      rw [← pow_succ]; ring_nf
    simp only [Sc.eqEq16] at *
    nlinarith
  have h6 : (0 : ℝ) ≤ s.eqEq16 n 10 := Nat.cast_nonneg _
  have hp : (s.eqEq16 n 10 : ℝ) ^ (3 * n + 51) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := pow_le_pow_left₀ h6 hb _
  have hq : (1 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := one_le_pow₀ (one_le_pow₀ hJ1)
  rw [pow_succ s.J, pow_mul]
  nlinarith [mul_le_mul_of_nonneg_left tendstoAtTop (by linarith : (0 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51))]

end Bounds

theorem defPred2 : DefPredImp := by
  intro K n a s hn _ h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have x2 := pow_mul_add_one_le h
  have h6 : 1 ≤ fn284 s := by linarith
  have h8 : 0 < fn284 s := by linarith
  have tendstoAtTop := le171 h
  have h9 := mulPow_eq_mul_pow (n := n) (a := a) (s := s) h8.le
  have hpa : 1 ≤ fn284 s ^ (2 * a) := one_le_pow₀ h6
  have h10 : fn284 s ≤ fn284 s ^ 2 := le_self_pow₀ h6 (by norm_num)
  have h11 : 0 ≤ invPow s := by unfold Arithmetic2.NSDef.invPow; positivity
  have hinv : (fn284 s)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ h8 (by norm_num)]; linarith
  have h14 : invPow s ≤ 1 / 4 := by
    unfold Arithmetic2.NSDef.invPow
    calc (fn284 s)⁻¹ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 h8.le) hinv 2
      _ = 1 / 4 := by norm_num
  have h15 : n * (addDivMulPow n a s - invPow s) = invPowDefDef s a ^ 2 / 4 := by
    rw [addDivMulPow, h9]; unfold Arithmetic2.NSDef.invPowDefDef; simp only [inv_pow]; field_simp; ring
  have hga : 0 ≤ addDivMulPow n a s - invPow s := by
    rw [addDivMulPow, h9]; simp only [add_sub_cancel_left]; positivity
  have h16 : invPowDefDef s a ^ 2 ≤ 1 := by
    unfold Arithmetic2.NSDef.invPowDefDef
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  have h17 : addDivMulPow n a s - invPow s ≤ 1 / 4 := by
    have : n * (addDivMulPow n a s - invPow s) ≤ 1 / 4 := by rw [h15]; linarith
    nlinarith
  have h18 : (n : ℝ) * invPow s ≤ 1 / 2 := by
    unfold Arithmetic2.NSDef.invPow
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hP : (4 * a + 4) * (n + 1) + 1 = 2 * ((2 * a + 2) * (n + 1)) + 1 := by ring
  have h19 : fn284 s * mulAddMul2 n a s = ((fn284 s)⁻¹ ^ ((2 * a + 2) * (n + 1))) ^ 2 := by
    rw [mulAddMul2]; unfold Arithmetic2.NSDef.invPowDefDef; rw [hP]; simp only [inv_pow]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k => mul_pow_le_add_one (by linarith) k, ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_one, h9]; nlinarith
  · rw [h9, mul2, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right (show 1616 * (n : ℝ) ≤ fn284 s ^ 2 by linarith)
      (show (0 : ℝ) ≤ fn284 s ^ (2 * a) by positivity)]
  · have hl : fn284 s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
      (pow_le_pow_right₀ h6 h.exponent).trans h.ok.2.1
    have he : fn284 s ^ 6 = mulAddMul2 n a s ^ 3 * fn284 s ^ ((12 * a + 12) * (n + 1) + 9) := by
      rw [mulAddMul2]; unfold Arithmetic2.NSDef.invPowDefDef; simp only [inv_pow]; field_simp; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hl (by rw [mulAddMul2]; unfold Arithmetic2.NSDef.invPowDefDef; positivity)
  · rw [h19, Real.sqrt_sq (by positivity), mul2, ← pow_mul, ← mul_pow, mul_inv_cancel₀ h8.ne', one_pow]
  · rw [← h15]
    exact mul_le_mul_of_nonneg_left (logRatio_sub_logRatio_le h11 (by linarith) (by linarith)) (by linarith)
  · have h1 := logRatio_le (η := addDivMulPow n a s) (by linarith) (by linarith)
    nlinarith
  · have hs := mul_pow_add_pow_add_pow (n := n) (s := s) (by linarith)
    have hpos : (0 : ℝ) < size n s 0 := by
      have := Sc.le187 s n 10 (3 * n + 51 - 0); simp only [size]; positivity
    have h20 := (Real.log_le_log hpos hs).trans_eq (Real.log_pow _ _)
    have hM : (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * Real.log s.J ≤
        (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * fn284 s :=
      mul_le_mul_of_nonneg_left h.ok.2.2.2 (Nat.cast_nonneg _)
    push_cast at hM h20
    have h22 : 400 * (n : ℝ) * ((10 * n + 61) * (3 * n + 51) + 1) ≤ fn284 s := by
      have := pow_mul_add_one_pow_le h
      nlinarith [mul_nonneg (mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg) n.cast_nonneg,
        mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg]
    calc 400 * (n : ℝ) * Real.log (size n s 0 : ℝ)
        ≤ 400 * n * (((10 * n + 61) * (3 * n + 51) + 1) * fn284 s) := by
          gcongr; linarith
      _ = 400 * n * ((10 * n + 61) * (3 * n + 51) + 1) * fn284 s := by ring
      _ ≤ fn284 s * fn284 s := by gcongr
      _ = fn284 s ^ 2 := by ring

end Arithmetic2.E.NSIsUniformP
