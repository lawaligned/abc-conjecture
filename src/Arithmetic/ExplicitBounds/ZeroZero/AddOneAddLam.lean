import Arithmetic.ExplicitBounds.ZeroZero.Lemmas
import Arithmetic.ExplicitBounds.NSFactPrimeAnd.GlobalSystem
import Arithmetic.ExplicitBounds.NSGlobalSystemDegree.Lipschitz
import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystem2

open scoped NNReal
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone

private theorem mul_exp_le_pow_sub_one_div {J t k x : ℝ} (tendstoAtTop : 1 ≤ J) (ht : 3 ≤ t) (hk : k ≤ t)
    (h6 : Real.exp (-t) ≤ J⁻¹) (hx : x ≤ -t ^ 2) : k * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have e0 := (Real.exp_pos (-t)).le
  have h1 : Real.exp x ≤ Real.exp (-t) * Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : t * Real.exp (-t) ≤ 1 := by
    calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) e0
      _ = 1 := by rw [← Real.exp_add]; simp
  have hi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ tendstoAtTop
  have h10 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le tendstoAtTop (by norm_num)
  calc k * Real.exp x ≤ t * (Real.exp (-t) * Real.exp (-t) * Real.exp (-t)) :=
        mul_le_mul hk h1 (Real.exp_pos x).le (by linarith)
    _ = (t * Real.exp (-t)) * (Real.exp (-t) * Real.exp (-t)) := by ring
    _ ≤ 1 * (J⁻¹ * J⁻¹) := mul_le_mul h2 (mul_le_mul h6 h6 e0 h10) (by positivity) zero_le_one
    _ ≤ J⁻¹ := by nlinarith
    _ ≤ _ := h3

private theorem sub_one_le_pow {J : ℝ} (tendstoAtTop : 9 ≤ J) (s : ℕ) (hs : (s : ℝ) ≤ Real.exp (3 * J)) :
    ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have e : ht (-(s : ℤ), 1) = Real.log ((max s 1 : ℕ) : ℝ) := by simp [ht]
  have h3 : Real.log ((max s 1 : ℕ) : ℝ) ≤ 3 * J := by
    have hm : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
    rw [Real.log_le_iff_le_exp (by linarith), Nat.cast_max, Nat.cast_one]
    exact max_le hs (Real.one_le_exp (by linarith))
  have h32 : J ^ (3 / 2 : ℝ) = J * √J := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsq : (3 : ℝ) ≤ √J := Real.le_sqrt_of_sq_le (by linarith)
  rw [e, h32]
  nlinarith

private theorem mul_pow_mul_log_mul_le {J t : ℝ} {k X : ℕ} (ht : 186 ≤ t) (h10 : 1 ≤ k) (hk : (k : ℝ) ≤ t)
    (hX : (X : ℝ) ≤ J ^ (1 / 10 : ℝ)) (h8 : t ^ 30 ≤ J ^ (1 / 10 : ℝ))
    (h6 : Real.exp (-t) ≤ J⁻¹) (tendstoAtTop : 1 ≤ J) : 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ J := by
  have h11 : 0 < J := by linarith
  set w := J ^ (1 / 10 : ℝ) with hw
  have h14 : J = w ^ 10 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h11.le]
    norm_num
  have h9 : 1 ≤ t := by linarith
  have h15 : t ^ 2 ≤ w := (pow_le_pow_right₀ h9 (by norm_num)).trans h8
  have hw1 : 1 ≤ w := (one_le_pow₀ h9).trans h15
  have h16 : Real.log J ≤ t := by
    rw [Real.log_le_iff_le_exp h11]
    rw [Real.exp_neg] at h6
    exact (inv_le_inv₀ (Real.exp_pos t) h11).1 h6
  rcases Nat.eq_zero_or_pos X with rfl | h17
  · simpa using h11.le
  have h18 : (1 : ℝ) ≤ k := by exact_mod_cast h10
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast h17
  have h19 : 2 * (k : ℝ) * X ≤ w ^ 10 := by
    have a2 : 2 * (k : ℝ) * X ≤ t * t * w := mul_le_mul (by nlinarith) hX (by positivity)
      (by positivity)
    have h20 : w ^ 2 ≤ w ^ 10 := pow_le_pow_right₀ hw1 (by norm_num)
    nlinarith
  have h22 : Real.log (2 * k * X) ≤ t :=
    (Real.log_le_log (by positivity) (h14 ▸ h19)).trans h16
  have h24 : 0 ≤ Real.log (2 * k * X) := Real.log_nonneg (by nlinarith)
  have h25 : (X : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2
  have h26 : w ^ 3 ≤ w ^ 10 := pow_le_pow_right₀ hw1 (by norm_num)
  calc 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ t * w ^ 2 * t :=
        mul_le_mul (mul_le_mul ht h25 (by positivity) (by linarith)) h22 h24 (by positivity)
    _ = t ^ 2 * w ^ 2 := by ring
    _ ≤ w * w ^ 2 := mul_le_mul_of_nonneg_right h15 (sq_nonneg w)
    _ = w ^ 3 := by ring
    _ ≤ J := h14 ▸ h26

namespace LevelDefImp
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {K : LevelDefImp d n}

private theorem add_one_add_lam (h : K.LeZeroLt) (isHomogeneousSubOne2 : (K.Q : ℝ) ^ 61 ≤ K.lamDefEq)
    (hk : (K.k : ℝ) = (K.Q : ℝ) ^ 122) :
    K.fn171 60 + 1 + K.level.lam * √(n / K.k) ≤ 2 * K.fn171 60 := by
  have h10 : 1 ≤ K.fn171 61 := (one_le_div (h.zero_lt_pow3 61)).2 isHomogeneousSubOne2
  have m := h.mul_le17 (i := 60) (j := 61) (by norm_num)
  have hQ := h.zero_lt_pow3 120
  have h11 : (0 : ℝ) < 1 / (10 * (K.Q : ℝ) ^ 60) :=
    div_pos one_pos (mul_pos (by norm_num) (h.zero_lt_pow3 60))
  have hq : (n : ℝ) / K.k ≤ (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 := by
    rw [show (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 = 1 / (100 * (K.Q : ℝ) ^ 120) by ring, hk,
      div_le_div_iff₀ (h.zero_lt_pow3 122) (mul_pos (by norm_num) hQ)]
    calc (n : ℝ) * (100 * (K.Q : ℝ) ^ 120) ≤ K.Q * (K.Q * (K.Q : ℝ) ^ 120) :=
          mul_le_mul h.le191 (mul_le_mul_of_nonneg_right h.le197 hQ.le)
            (mul_pos (by norm_num) hQ).le h.zero_lt26.le
      _ = 1 * (K.Q : ℝ) ^ 122 := by ring
  have hs : √((n : ℝ) / K.k) ≤ 1 / (10 * (K.Q : ℝ) ^ 60) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq h11.le)
  have hl : K.level.lam * √((n : ℝ) / K.k) ≤ K.fn171 60 / 10 := by
    calc K.level.lam * √((n : ℝ) / K.k) ≤ K.level.lam * (1 / (10 * (K.Q : ℝ) ^ 60)) :=
          mul_le_mul_of_nonneg_left hs h.zero_lt_lamDef.le
      _ = K.fn171 60 / 10 := by simp only [fn171]; ring
  linarith

end LevelDefImp

namespace NumLogLeLe
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {S : FinsetPrimesMem d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem fintypeDecidable4 (h : NumLogLeLe S b C J t Q) :
    (levelEqPow S b J t Q).FintypeDecidableEqImp4 := by
  obtain ⟨-, -, x2, mapPtInvFunInftyDefOnePoint, eqPtPointOfDef, -⟩ := NSFactPrimeAnd.factPrime153
  obtain ⟨-, -, -, -, -, -, -, -, -, -, x3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, x4,
    -⟩ := NSEqGtExists.globalSystem107
  have hN := h.leZero3
  obtain ⟨x5, x6, -, htJ, h6⟩ := h.le_le
  set K := levelEqPow S b J t Q
  have h10 : (1 : ℝ) ≤ Q := by exact_mod_cast (le_trans (by norm_num) h.le7 : 1 ≤ Q)
  have h11 : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi =>
    (pow_le_pow_right₀ h10 hi).trans h.le6
  have h9 : (1 : ℝ) ≤ t := by linarith
  have h14 : (K.k : ℝ) = (Q : ℝ) ^ 122 := by simp [K, levelEqPow]
  have h15 : (K.k : ℝ) ≤ t := h14 ▸ h11 122 (by norm_num)
  have h16 : 2 ≤ K.k := hN.nodes.1
  have h17 : 0 < K.k := by omega
  have hJ1 : (1 : ℝ) ≤ J := hN.one_le11
  have h18 : (9 : ℝ) ≤ J := by
    have := hN.le9
    have := pow_le_pow_right₀ h10 (by norm_num : 1 ≤ 60)
    have : (100 : ℝ) ≤ Q := by exact_mod_cast h.le7
    simp only [K, levelEqPow] at *
    linarith
  have h19 : (K.Q : ℝ) ^ 61 ≤ K.lamDefEq :=
    (h11 61 (by norm_num)).trans ((le_self_pow₀ h9 (by norm_num)).trans x6)
  intro σ _ _ Z z α γ a y h20
  have hfin : A.RangeStepFinite y := h20.rep.1.1
  obtain ⟨F⟩ := x2 Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => ((v : ℕ) : ℤ) + 1) 0 h20.locAnd
    h20.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_of_nonneg (by positivity)]; omega)
    h17 hfin h20.field125.1
  have h22 : ∀ s : ℕ, F.Pred6 (-(s : ℤ), 1) := fun s =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  refine ⟨fun s => F.oneNamespaceDefPred (-(s : ℤ), 1), fun s hs => ?_, fun s u G L a₀ hs hu hL => ?_⟩
  · have h24 : z γ + t ^ 2 ≤ z α := h20.field32
    have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π :=
      mul_exp_le_pow_sub_one_div hJ1 (by linarith) h15 h6 (by linarith)
    have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
      h20.sum_le.trans ((h11 28 (by norm_num)).trans (le_self_pow₀ h9 (by norm_num)))
    have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
    have h25 : (K.k : ℝ) ≤ t ^ 9 := h15.trans (le_self_pow₀ h9 (by norm_num))
    have h26 : (K.k : ℝ) ≤ t ^ 10 := h15.trans (le_self_pow₀ h9 (by norm_num))
    obtain ⟨-, hD, -, hrep⟩ := NSFactPrimeAnd.globalSystem28 F S b C J t a _ _ _ (-(s : ℤ), 1) h.num h.le24
        h.zeroLt2
      h20.ne h20.locAnd.1 hfin h20.rep.2 hsum h20.fieldEqGtEqGt
      ⟨h17, h25⟩ h26 hρ h20.field125.2 (h22 s) (sub_one_le_pow h18 s hs)
    have fib := eqPtPointOfDef F S (-(s : ℤ), 1) hfin (h22 s)
    have h27 := x4 S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast h17.ne' : (K.k : ℝ≥0) ≠ 0)] at h27
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · change J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast
      nlinarith [sq_nonneg J]
    · refine x3 S _ _ _ _ _ _ _ _ _ h27 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left
          (LevelDefImp.add_one_add_lam hN h19 h14) (Nat.cast_nonneg _)
      · push_cast
        linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith [pow_le_pow_right₀ hJ1 (by norm_num : 5 ≤ 6)]
  · have p3 : F.fn159.Pred49 (0, 1) := by simpa [oneNamespaceGlobalSystem] using mapPtInvFunInftyDefOnePoint F (0, 1) (by simpa using h22 0)
    have p4 : F.fn159.Pred49 (((-(s : ℤ) : ℤ) : ℚ), 1) := by simpa [oneNamespaceGlobalSystem] using mapPtInvFunInftyDefOnePoint F _ (h22 s)
    obtain ⟨c, hc1, x7, hc3⟩ := NSGlobalSystemDegree.lipschitz2.globalSystem3 A d K.k F.fn159 (-(s : ℤ)) u G
        L a₀ h16 (by omega)
      (dvd_neg.2 (Int.natCast_dvd_natCast.2        hu)) p3 p4 hL
    refine ⟨c, hc1, x7, ?_⟩
    have e0 : F.oneNamespaceDefPred (-((0 : ℕ) : ℤ), 1)        = F.fn159.eq20 (0, 1) :=
        by simp [NSFactPrimeAnd.TranslationFinImp.oneNamespaceDefPred,          oneNamespaceGlobalSystem]
    have h28 : F.oneNamespaceDefPred (-(s : ℤ), 1) = F.fn159.eq20 (((-(s : ℤ) : ℤ) : ℚ), 1) := by
      simp only [NSFactPrimeAnd.TranslationFinImp.oneNamespaceDefPred,          oneNamespaceGlobalSystem, Int.cast_one]
    dsimp only
    rw [e0, h28]
    refine hc3.trans ?_
    have hz : ∀ v, d.D (F.fn159.z v) = d.D y := fun v => by
      rw [F.eqTranslationSmul v]
      exact d.eqEq_eq5 (F.translation v) hfin
    have h29 : F.fn159.eq_add = K.k * K.ρ₀ := by
      simp only [ProjLine.Data2.eq_add, F.eq74, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hX : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) :=
      (Nat.cast_le.2 hN.nodes.2.1).trans (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
    have h8 : t ^ 30 ≤ J ^ (1 / 10 : ℝ) := (pow_le_pow_right₀ h9 (by omega)).trans htJ
    have htail := mul_pow_mul_log_mul_le (by linarith) h17 h15 hX h8 h6 hJ1
    have h30 : K.J = J := rfl
    unfold NSGlobalSystemDegree.sumSubZero
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h29,
      F.eq69, h30]
    linarith

end NumLogLeLe

end ExplicitBounds2.ZeroZero2
