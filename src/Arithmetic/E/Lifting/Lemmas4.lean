import Arithmetic.E.Lifting.Lifts

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.Lifting
open CoreLib CoreLib.ModP MetricCone
open CoreLib.ModP.NSImpImp2 (fn144 fn225)
open Arithmetic2.NSDef (Def2 fn284 invPow invPowDefDef fn75)

namespace DefPredImpDefGlobalImpFactPrime

theorem div_le4 {t l : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ l) : l / 2 ≤ lo (t⁻¹ ^ 2) l := by
  have h : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  rw [lo]
  nlinarith

theorem mul_mul_div_le_div {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) :
    14 / lo (t⁻¹ ^ 2) l + 3 * t⁻¹ ^ 8 ≤ invPowDiv t / 2 := by
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have hlo : t ^ 20 / 2 ≤ lo (t⁻¹ ^ 2) l := (div_le_div_of_nonneg_right hl (by norm_num)).trans
    (div_le4 t1 ((pow_nonneg t0.le 20).trans hl))
  have x0 : 0 < t⁻¹ := inv_pos.2 t0
  have x1 : t⁻¹ ≤ 10⁻¹ ^ 6 := by rw [inv_pow]; exact inv_anti₀ (by positivity) ht
  have e1 : 14 / lo (t⁻¹ ^ 2) l ≤ 28 * t⁻¹ ^ 20 := by
    rw [div_le_iff₀ (by linarith [pow_pos t0 20]), inv_pow]
    calc (14 : ℝ) = 28 * (t ^ 20)⁻¹ * (t ^ 20 / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have e2 : t⁻¹ ^ 6 ≤ invPowDiv t := by
    have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨t0.le, by nlinarith⟩
    rw [invPowDiv, pow_succ, div_eq_mul_inv]
    gcongr
  have h6 : t⁻¹ ^ 20 ≤ t⁻¹ ^ 8 := pow_le_pow_of_le_one x0.le (x1.trans (by norm_num)) (by norm_num)
  have h8 : 62 * t⁻¹ ^ 2 ≤ 1 := by
    have : t⁻¹ ^ 2 ≤ (10⁻¹ ^ 6) ^ 2 := by gcongr
    linarith [show (62 : ℝ) * (10⁻¹ ^ 6) ^ 2 ≤ 1 by norm_num]
  have h9 : 31 * t⁻¹ ^ 8 ≤ t⁻¹ ^ 6 / 2 := by
    have : t⁻¹ ^ 8 = t⁻¹ ^ 6 * t⁻¹ ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos x0 6]
  linarith

end DefPredImpDefGlobalImpFactPrime

open DefPredImpDefGlobalImpFactPrime in
theorem defPred5 : DefPredImpDefGlobalImpFactPrime := by
  intro le_mul_pow_mul_and aux46 x2 K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW x3 hj hQ x4 he₁ he₂ x5 x6
  obtain ⟨h, x7, good⟩ := aux46 U hA hW hj hQ x4 he₁ he₂ x5 x6
  obtain ⟨hT, x8, -, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ fn284 s := (Arithmetic2.NSDef.le204 le_rfl).trans hT
  have hl : fn284 s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans x8
  have h6 : 1 ≤ s.lam := (one_le_pow₀ (by linarith)).trans hl
  have hL : s.lam / 2 ≤ lo (invPow s) s.lam := div_le4 (by linarith) (by linarith)
  have h8 : (2 : ℝ) ≤ fn20 (fn284 s) := by exact_mod_cast (le_self_add : (2 : ℝ≥0) ≤ 2 + fn122 (fn284 s) / 2)
  have h9 : (0 : ℝ) < lo (invPow s) s.lam := by linarith
  have h10 : 1 ≤ (fn20 (fn284 s) : ℝ) * lo (invPow s) s.lam := by nlinarith
  have coe : (((fn20 (fn284 s) * toNNRealDefAddMul (invPow s) s.lam)⁻¹ : ℝ≥0) : ℝ) = ((fn20 (fn284 s) : ℝ) * lo (invPow s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, toNNRealDefAddMul, Real.coe_toNNReal _ h9.le]
  have h11 : fn20 (fn284 s) * toNNRealDefAddMul (invPow s) s.lam ≠ 0 := by
    intro h0
    have := congrArg ((↑) : ℝ≥0 → ℝ) h0
    rw [NNReal.coe_mul, toNNRealDefAddMul, Real.coe_toNNReal _ h9.le, NNReal.coe_zero] at this
    linarith
  refine ⟨(fn20 (fn284 s) * toNNRealDefAddMul (invPow s) s.lam)⁻¹ • h,
    (x7.smul hA (fn20 (fn284 s) * toNNRealDefAddMul (invPow s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ h10)
  · rw [coe, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  · have tr := x2 (𝒮 p) (Q : ℤ) (le_mul_pow_mul_and hW p) (x3 p) hj (U.isUniform p)
    have h14 : fn20 (fn284 s) ≠ 0 := by
      intro h0
      rw [h0, NNReal.coe_zero] at h8
      linarith
    set Z := eqGt5 p.1 (fn144 (fn122 (fn284 s) + 2)) (fun v => fn71 v • U.x p v) Q
    set b := (𝒮 p).T.addOne2 j 1 (addMul (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p)
    have e0 : fn20 (fn284 s) • fn215 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q = (fn20 (fn284 s) * toNNRealDefAddMul (invPow s) s.lam) • b := by
      rw [← smul_smul]
      rfl
    have e1 : (𝒮 p).fn271 b = (fn20 (fn284 s) * toNNRealDefAddMul (invPow s) s.lam)⁻¹ • (𝒮 p).fn271 ((fn20 (fn284 s) * toNNRealDefAddMul (invPow s) s.lam) • b) := by
      rw [Struct63.smul_eq_smul43, smul_smul, inv_mul_cancel₀ h11, one_smul]
    have d2 : dist ((𝒮 p).fn271 Z) ((𝒮 p).fn271 ((fn20 (fn284 s) * toNNRealDefAddMul (invPow s) s.lam) • b)) ≤
        fn20 (fn284 s) * (3 * lo (invPow s) s.lam * (invPowDiv (fn284 s) + (fn284 s)⁻¹ ^ 8)) := by
      rw [← e0, Struct63.dist_eq_dist9]
      calc dist Z _ = dist (fn20 (fn284 s) • (fn20 (fn284 s))⁻¹ • Z) (fn20 (fn284 s) • fn215 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := by
            rw [smul_smul, mul_inv_cancel₀ h14, one_smul]
        _ = fn20 (fn284 s) * dist ((fn20 (fn284 s))⁻¹ • Z) (fn215 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := MetricCone.dist_smul_eq_mul_dist _ _ _
        _ ≤ _ := by gcongr; exact tr
    have key := mul_mul_div_le_div ht hl
    have h15 : invPow s = (fn284 s)⁻¹ ^ 2 := rfl
    rw [← h15] at key
    rw [GlobalSystem.pushforwardEq_smul_eq_smul, e1, MetricCone.dist_smul_eq_mul_dist, coe]
    have fn103 := dist_triangle (A.pushforwardEqRes p.1 h) ((𝒮 p).fn271 Z) ((𝒮 p).fn271 ((fn20 (fn284 s) * toNNRealDefAddMul (invPow s) s.lam) • b))
    rw [inv_mul_le_iff₀ (by linarith)]
    have h16 : 14 = lo (invPow s) s.lam * (14 / lo (invPow s) s.lam) := by field_simp
    have h17 : (0 : ℝ) < fn20 (fn284 s) := by linarith
    have hsum : dist (A.pushforwardEqRes p.1 h) ((𝒮 p).fn271 Z) + fn20 (fn284 s) * (3 * lo (invPow s) s.lam * (invPowDiv (fn284 s) + (fn284 s)⁻¹ ^ 8)) ≤
        (fn20 (fn284 s) : ℝ) * lo (invPow s) s.lam * (ε₁ + ε₂ + 7 / 2 * invPowDiv (fn284 s)) := by
      have hp' : dist (A.pushforwardEqRes p.1 h) ((𝒮 p).fn271 Z) ≤ fn20 (fn284 s) * (lo (invPow s) s.lam * (ε₁ + ε₂) + 14) := hp
      rw [h16] at hp'
      have : (fn20 (fn284 s) : ℝ) * lo (invPow s) s.lam * (14 / lo (invPow s) s.lam + 3 * (fn284 s)⁻¹ ^ 8) ≤
          (fn20 (fn284 s) : ℝ) * lo (invPow s) s.lam * (invPowDiv (fn284 s) / 2) := by gcongr
      nlinarith
    linarith

end Arithmetic2.E.Lifting
