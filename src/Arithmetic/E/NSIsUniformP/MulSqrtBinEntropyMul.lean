import Arithmetic.E.NSIsUniformP.MulPowMulToNNRealDef
import Arithmetic.CoreLib.ModP.EqZModInvFun

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP
open Arithmetic2.NSDef (Def2 fn284 invPow)

private theorem struct61 {s : Sc} {p : ℕ} {η : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 2 ≤ s.lam)
    (tendstoAtTop : 768 * s.lam ^ 2 ≤ s.J) (hp : s.J ^ 10 ≤ p) : Struct39 p η s.lam := by
  have hJ1 : 1 ≤ s.J := by nlinarith
  have h6 : s.J ≤ p := (le_self_pow₀ hJ1 (by norm_num)).trans hp
  refine ⟨?_, h0, h4, hl, by nlinarith⟩
  exact_mod_cast (show (7 : ℝ) ≤ p by nlinarith)

private theorem mul_sqrt_binEntropy_mul {s : Sc} (hl : 2 ≤ s.lam) (tendstoAtTop : 768 * s.lam ^ 2 ≤ s.J) :
    16 * (s.eq24 : ℝ) * √(Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J) ≤ 1 := by
  have h6 : 0 < s.J := by nlinarith
  have hx0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 h6.le
  have hx : 2 * s.J⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h6]; nlinarith
  have hH := NSAbsPrOf.binEntropy_le_mul_sqrt2 (q := 2 * s.J⁻¹ ^ 3) (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])
  have hsq : √(2 * s.J⁻¹ ^ 3) ≤ s.J⁻¹ := Real.sqrt_le_iff.2 ⟨hx0, by nlinarith [pow_two_nonneg s.J⁻¹]⟩
  have hxJ : s.J⁻¹ * s.J = 1 := inv_mul_cancel₀ h6.ne'
  have hy : Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J ≤ 3 * s.J⁻¹ := by
    have : 2 * s.J⁻¹ ^ 3 * s.J = 2 * s.J⁻¹ ^ 2 := by rw [pow_succ, mul_assoc, mul_assoc, hxJ, mul_one]
    nlinarith
  have hy0 : 0 ≤ Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J :=
    add_nonneg (Real.binEntropy_nonneg (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])) (by positivity)
  have h8 : 768 * s.lam ^ 2 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h6]; exact tendstoAtTop
  rw [Sc.eq24, Real.coe_toNNReal _ (by linarith)]
  refine (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hy0]
  nlinarith

section Bounds
variable [K : Def2] {n a : ℕ} {s : Sc}

private theorem mul_add_le_and [hn : NSDef.Pred12 (n : ℝ)] (h : Pred6 n a s) :
    11 * (n : ℝ) + 4 ≤ fn284 s ∧ fn284 s ^ 2 ≤ s.lam ∧ 768 * s.lam ^ 2 ≤ s.J ∧
      (2 * s.J ^ 10) ^ (n + 3) * s.J ^ 20 ≤ s.eqEq16 n 10 := by
  have ev {q : Sc → Prop} (hq : ∀ᶠ s' in NSDef.abs5, q s') : q s := NSDef.of_abs_iff.1 hq s h.ok
  refine ⟨ev (NSDef.le254 _ (NSDef.le195 (by linarith [hn.le, K.m.cast_nonneg (α := ℝ)]))), ?_,
    ev (NSDef.mul_lam_pow_le 768 2 (NSDef.le204 (by norm_num)) (NSDef.fn261 (by intro _ _; omega))),
    (ev (NSDef.le_logDef_and_logDef_le_add_mul n (C₀ := 10) (by norm_num))).2.2⟩
  simpa using ev (NSDef.mul_pow_le_lam 1 2 (NSDef.le204 (by norm_num)) (NSDef.fn261 (by intro _ _; omega)))

private theorem zero_lt_addDiv_and (h : Pred6 n a s) (ht : 4 ≤ fn284 s) :
    0 < addDivMulPow n a s ∧ addDivMulPow n a s < 1 / 4 := by
  have h6 : 1 ≤ fn284 s := by linarith
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have h8 : fn284 s ^ 2 ≤ fn284 s ^ (2 * a) := pow_le_pow_right₀ h6 (by linarith [h.accuracy])
  have h9 : (mulPowMulToNNRealDef n a s : ℝ) = 8 * n * fn284 s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
  have h10 : 16 ≤ fn284 s ^ 2 := by nlinarith
  have hA : 8 * fn284 s ^ 2 ≤ (mulPowMulToNNRealDef n a s : ℝ) := by rw [h9]; nlinarith
  have hq : 2 / (mulPowMulToNNRealDef n a s : ℝ) ≤ 1 / 64 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have he : invPow s = (fn284 s ^ 2)⁻¹ := by rw [NSDef.invPow, inv_pow]
  have h11 : invPow s ≤ 1 / 16 := by rw [he]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  refine ⟨add_pos (by rw [he]; positivity) (div_pos two_pos (by linarith)), ?_⟩
  rw [addDivMulPow]; linarith

end Bounds

theorem defPred : DefPredImpPrimeWindowLeSum := by
  intro _ n a s _ _ h p
  obtain ⟨ht, x2, tendstoAtTop, hbase⟩ := mul_add_le_and h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have h6 : 4 ≤ fn284 s := by linarith
  have hl : 2 ≤ s.lam := by nlinarith
  have hJ1 : 1 ≤ s.J := by nlinarith
  obtain ⟨hp1, hp2⟩ : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) ∧ ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2
  obtain ⟨hu0, x3⟩ := zero_lt_addDiv_and h h6
  have he : invPow s = (fn284 s ^ 2)⁻¹ := by rw [NSDef.invPow, inv_pow]
  have he0 : 0 < invPow s := by rw [he]; positivity
  have h8 : invPow s < 1 / 4 := by rw [he]; exact inv_lt_of_inv_lt₀ (by norm_num) (by nlinarith)
  have hP := struct61 hu0 x3 hl tendstoAtTop hp1
  have h9 : (s.eq24 : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hθ : (mulSubDiv (addDivMulPow n a s) s.lam : ℝ) = s.lam * (2 - addDivMulPow n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  have hR : (upperEndToNNRealDefToNNGe (addDivMulPow n a s) s.lam : ℝ) = s.lam * (1 + addDivMulPow n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  rw [h9]
  refine ⟨⟨hP.le20, ?_, ?_, ⟨?_, h6, ?_⟩, mul_sqrt_binEntropy_mul hl tendstoAtTop⟩, struct61 he0 h8 hl tendstoAtTop hp1, hP, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, hθ, hR, h9]
    push_cast; ring
  · rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [hθ, hR, h9]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have hp0 : 0 < ((p.1 : ℕ) : ℝ) := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    have h10 : Real.log ((p.1 : ℕ) : ℝ) ≤ 1 + 10 * fn284 s :=
      calc Real.log ((p.1 : ℕ) : ℝ) ≤ Real.log (2 * s.J ^ 10) := Real.log_le_log hp0 hp2
        _ = Real.log 2 + 10 * Real.log s.J := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ 1 + 10 * fn284 s := by linarith [Real.log_two_lt_d9, h.ok.2.2.2]
    calc (n : ℝ) * Real.log ((p.1 : ℕ) : ℝ) ≤ n * (1 + 10 * fn284 s) := by gcongr
      _ ≤ fn284 s ^ 2 := by nlinarith
  · nlinarith
  · have h11 : 1 ≤ 2 * s.J ^ 10 := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    rw [Sc.fn65, pow_one]
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n ≤ (2 * s.J    ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp2 n
      _ ≤ (2 * s.J ^ 10) ^ (n + 3) * s.J   ^ 20 :=
        (pow_le_pow_right₀ h11 (by omega)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJ1))
      _ ≤ s.eqEq16 n 10 := hbase
      _ ≤ (s.eqEq16 n 10 : ℝ) + 2 := by linarith

end Arithmetic2.E.NSIsUniformP
