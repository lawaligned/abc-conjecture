import Arithmetic.E.NSIsUniformP.MulPowMulToNNRealDef
import Arithmetic.CoreLib.ModP.IsUniformTruncModComp
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP MetricCone
open Arithmetic2.NSDef (Def2 fn284 invPow invPowDefDef)

private theorem aux_zero_eq {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} {η l : ℝ}
    (L : Zero4 D η l) (j : ℕ) : aux33 L 0 j = L.G j := by
  cases j <;> rfl

private theorem zero_le_logRatio {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 3) : 0 ≤ logRatio η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem defGlobal12 (d4 : DefPredImpPrimeWindowLeSum) (d5 : DefPredImp) (f3 : FactPrimeNeZero27) :
    DefGlobalSystemDegreeFn6 := by
  intro K A d C n a s _ _ _ 𝒮 T hA adm j hj round V fn218 hV
  have hs : Arithmetic2.NSDef.LeLamMulPowLe s := Arithmetic2.NSDef.of_abs_iff.1 Arithmetic2.NSDef.leLam2 s adm.ok
  obtain ⟨h6, x2, -, unit, x3, x4, -, -⟩ := d5 adm
  obtain ⟨y, eqv, imp2, lifts⟩ := round
  have ht := hs.t
  have hl := hs.lam
  have tendstoAtTop := hs.J
  have h8 := hs.eq24
  have hbase : 1 ≤ s.eqEq16 n 10 := Nat.ceil_pos.2 (pow_pos (by nlinarith) _)
  obtain ⟨u, hu, lift⟩ := lifts V fn218 fun ω => (hV ω).trans (by
    exact_mod_cast PosPath.le226 hbase (by unfold ex; omega))
  have h9 : (1 : ℝ) ≤ mulPowMulToNNRealDef n a s := by exact_mod_cast h6
  have hΘ : 1 ≤ mul2 a s := by linarith
  have hε0 : 0 < mulAddMul2 n a s := hs.zero_lt_invPow _
  have hinv : (fn284 s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h10 : mulAddMul2 n a s ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hsq : mulAddMul2 n a s ≤ √(fn284 s * mulAddMul2 n a s) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h11 : mul2 a s ^ j ≤ mul2 a s ^ n := pow_le_pow_right₀ hΘ hj
  have h14 : 0 ≤ mul2 a s ^ j * √(fn284 s * mulAddMul2 n a s) := by positivity
  have h15 : mul2 a s ^ j * √(fn284 s * mulAddMul2 n a s) * mul2 a s ≤ 1 := by
    rw [← unit, pow_succ]
    have := mul_le_mul_of_nonneg_right h11 (Real.sqrt_nonneg (fn284 s * mulAddMul2 n a s))
    nlinarith
  have h16 : 0 < invPowDefDef s a := hs.zero_lt_invPow a
  have h17 : invPowDefDef s a ≤ 1 := pow_le_one₀ (by positivity) hinv
  have h18 : fn284 s ^ a * invPowDefDef s a = 1 := by
    rw [Arithmetic2.NSDef.invPowDefDef, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
  have hId : mul2 a s * invPowDefDef s a ^ 2 = fn284 s ^ 2 := by
    calc mul2 a s * invPowDefDef s a ^ 2 = fn284 s ^ 2 * (fn284 s ^ a * invPowDefDef s a) ^ 2 := by rw [mul2]; ring
      _ = fn284 s ^ 2 := by rw [h18]; ring
  have hXE : mul2 a s ^ j * √(fn284 s * mulAddMul2 n a s) * 10000 ≤ invPowDefDef s a ^ 2 := by
    have : mul2 a s ^ j * √(fn284 s * mulAddMul2 n a s) * fn284 s ^ 2 ≤ invPowDefDef s a ^ 2 := by
      rw [← hId]; nlinarith
    nlinarith
  have h19 : mul2 a s ^ j * mulAddMul2 n a s ≤ mul2 a s ^ j * √(fn284 s * mulAddMul2 n a s) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have h20 : a + 1 ≤ K.al := by
    have := adm.exponent
    have := Nat.le_mul_of_pos_right (12 * a + 12) (show 0 < n + 1 by omega)
    omega
  have h22 : 100 ≤ invPowDefDef s a * s.lam := by
    have := adm.ok.pow_le_lam h20
    rw [pow_succ] at this
    nlinarith
  have h24 : mul2 a s ^ j ≤ s.lam := by
    rw [mul2, ← pow_mul]
    refine adm.ok.pow_le_lam ?_
    have := adm.exponent
    have := Nat.mul_le_mul (show 2 * a + 2 ≤ 12 * a + 12 by omega) (show j ≤ n + 1 by omega)
    omega
  have key : ∀ p : PrimeWindow 10 s.J, (IsUniformPairedImp (mul2 a s ^ j * √(fn284 s * mulAddMul2 n a s) * s.lam) (fun E => s.eq24 • (T.low p).G j E) (y p) ∧
      (IsUniformPairedImp (mul2 a s ^ j * √(fn284 s * mulAddMul2 n a s) * s.lam) (y p) fun E => s.eq24 • aux33 (T.high p) (j - j) j E) ∧
      ∀ E, IsUniform E → nrm (projAbsRenSmul (y p E)) ≤ 2 * (mul2 a s ^ j * mulAddMul2 n a s * s.lam)) →
      ∀ E, IsUniform E → dist (y p E) (s.eq24 • (T.low p).G j E) ≤ 3 / 5 * invPowDefDef s a * s.lam := by
    rintro p ⟨lo, up, nu⟩ E hE
    rw [Nat.sub_self, aux_zero_eq] at up
    have h25 : 0 ≤ invPow s := by unfold invPow; positivity
    have h26 : invPow s ≤ 1 := pow_le_one₀ (by positivity) hinv
    have h27 : (2 : ℝ) / mulPowMulToNNRealDef n a s ≤ 2 := div_le_self (by norm_num) h9
    have h28 : 0 ≤ logRatio (addDivMulPow n a s) :=
      zero_le_logRatio (add_nonneg h25 (by positivity)) (show invPow s + 2 / mulPowMulToNNRealDef n a s ≤ 3 by linarith)
    have hn : (n : ℝ) + 1 ≤ fn284 s := (Arithmetic2.NSDef.add_one_le n).trans adm.ok.1
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have h29 : (j : ℝ) * invPow s ≤ 1 :=
      calc (j : ℝ) * invPow s ≤ fn284 s * (fn284 s)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) h25
        _ = (fn284 s)⁻¹ := by field_simp
        _ ≤ 1 := hinv
    have absTrueInl := f3 (T.high p) (T.low p) (d4 adm p).2.2.1 (d4 adm p).2.1
      ((mul_le_mul_of_nonneg_right hj' h28).trans x4)
      ((mul_le_mul_of_nonneg_left hs.logRatio_le (Nat.cast_nonneg j)).trans h29) (eqv p) lo up nu E hE
    have hdiff : (j : ℝ) * (logRatio (addDivMulPow n a s) - logRatio (invPow s)) ≤ invPowDefDef s a ^ 2 / 4 := by
      rcases le_total 0 (logRatio (addDivMulPow n a s) - logRatio (invPow s)) with h | h
      · exact (mul_le_mul_of_nonneg_right hj' h).trans x3
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) h]
    obtain ⟨D, hD⟩ : ∃ D, D = dist (y p E) (s.eq24 • (T.low p).G j E) := ⟨_, rfl⟩
    rw [← hD] at absTrueInl ⊢
    rw [h8] at absTrueInl
    set X := mul2 a s ^ j * √(fn284 s * mulAddMul2 n a s)
    have h30 : 0 ≤ s.lam := by linarith [sq_nonneg (fn284 s)]
    have hν : X * s.lam + 2 * (mul2 a s ^ j * mulAddMul2 n a s * s.lam) ≤ 3 * X * s.lam := by
      linarith [mul_le_mul_of_nonneg_right h19 h30]
    have hX1 : X ≤ 1 := by linarith [pow_le_one₀ (n := 2) h16.le h17]
    have h₂ : (X * s.lam + 2 * (mul2 a s ^ j * mulAddMul2 n a s * s.lam)) *
        (4 * s.lam + (X * s.lam + 2 * (mul2 a s ^ j * mulAddMul2 n a s * s.lam))) ≤
        3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) :=
      mul_le_mul hν (by linarith) (by positivity) (by positivity)
    have h₃ : 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) ≤ s.lam ^ 2 * (21 / 10000 * invPowDefDef s a ^ 2) :=
      calc 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) = s.lam ^ 2 * (12 * X + 9 * X ^ 2) := by ring
        _ ≤ s.lam ^ 2 * (21 * X) := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hX1 h14]) (sq_nonneg _)
        _ ≤ s.lam ^ 2 * (21 / 10000 * invPowDefDef s a ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_left hdiff (sq_nonneg s.lam)
    have : D ^ 2 ≤ (3 / 5 * invPowDefDef s a * s.lam) ^ 2 :=
      calc _ ≤ s.lam ^ 2 * (invPowDefDef s a ^ 2 / 4) + s.lam ^ 2 * (21 / 10000 * invPowDefDef s a ^ 2) := by linarith
        _ ≤ (3 / 5 * invPowDefDef s a * s.lam) ^ 2 := by linarith [sq_nonneg (invPowDefDef s a * s.lam)]
    exact (pow_le_pow_iff_left₀ (hD ▸ dist_nonneg) (by positivity) two_ne_zero).1 this
  have h30 : 0 < s.lam := by linarith [mul_pos (by linarith : (0 : ℝ) < fn284 s) (by linarith : (0 : ℝ) < fn284 s)]
  have h33 : s.eq24 ≠ 0 := fun e => by rw [e, NNReal.coe_zero] at h8; linarith
  have eqGtAddOne2 : Arithmetic2.NSDef.Eq20 𝒮 (9 * mul2 a s ^ j * mulAddMul2 n a s + 9 * mul2 a s ^ j * mulAddMul2 n a s)
      (mul2 a s ^ j * mulAddMul2 n a s + 3 / 5 * invPowDefDef s a) (s.eq24⁻¹ • u) (fun p => (𝒮 p).T.G j) V := by
    refine AlmostAll.mono (AlmostAll.eq_gt_and lift imp2) le_rfl ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have h₁ := key p hp₂ _ (NSAux15.isUniform_truncMod_comp hj hE.1)
    rw [← (𝒮 p).dist_eq_dist9, Struct63.smul_eq_smul43] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add (hp₁ E hE) h₁)
    have h₃ := MetricCone.dist_smul_eq_mul_dist s.eq24 (A.pushforwardEqRes p.1 (s.eq24⁻¹ • u)) ((𝒮 p).fn271 ((𝒮 p).T.G j E))
    rw [GlobalSystem.pushforwardEq_smul_eq_smul, smul_smul, mul_inv_cancel₀ h33, one_smul, h8, ← GlobalSystem.pushforwardEq_smul_eq_smul, T.link p j] at h₃
    show dist _ ((𝒮 p).fn271 ((𝒮 p).T.G j E)) ≤ _
    rw [T.link p j]
    exact le_of_mul_le_mul_left (h₃.ge.trans (h₂.trans_eq (by ring))) h30
  have h34 : invPowDefDef s a ^ 2 ≤ invPowDefDef s a := pow_le_of_le_one h16.le h17 two_ne_zero
  have h35 : 100 * invPowDefDef s a ≤ 1 := hs.mul_invPow_le_one adm.accuracy
  obtain ⟨G, hG, x5⟩ := Arithmetic2.NSDef.of_abs_iff.1 (Arithmetic2.NSDef.isRat_add_one_and_of_abs_omega (n := n) hA (le_refl 10) 1
    (Arithmetic2.NSDef.fn261 (by intro _ _; omega))) s adm.ok 𝒮 _ _ _ _ _ _ V (fun p E hE =>
      ⟨((𝒮 p).T.leIsUniformImpNrmPow _ hj E hE).2, Arithmetic2.NSDef.of_abs_iff.1 (Arithmetic2.NSDef.nrm_le_one_of_abs_fact n) s adm.ok (𝒮 p).T j hj E hE,
        (((𝒮 p).T.eqvIs3 _ hj).inPolar E hE).average⟩) fn218 (by linarith) (by linarith) (hu.smul hA s.eq24⁻¹) eqGtAddOne2
  have hti : s.lamInvPow 1 * (invPowDefDef s a * s.lam) = invPowDefDef s a := by
    rw [show s.lamInvPow 1 * (invPowDefDef s a * s.lam) = invPowDefDef s a * (s.lam * s.lamInvPow 1) by ring, hs.lam_mul_lamInv_one_eq_one, mul_one]
  have x6 := mul_le_mul_of_nonneg_left h22 (hs.zero_lt_lamInv 1).le
  refine ⟨G, hG.mono le_rfl ?_, x5.mono (by linarith) (by linarith)⟩
  rw [NNReal.coe_inv, h8]
  calc s.lam⁻¹ * (3 * mul2 a s ^ j * s.lam ^ 255) ≤ s.lam⁻¹ * (3 * s.lam * s.lam ^ 255) := by gcongr
    _ = 3 * s.lam ^ 255 := by field_simp
    _ ≤ s.lam * s.lam ^ 255 := by gcongr; linarith [hs.le24]
    _ = s.lam ^ 256 := by ring
end Arithmetic2.E.NSIsUniformP
