import Arithmetic.ExplicitBounds.ZeroZero.LogMul
import Arithmetic.ExplicitBounds.ZeroZero.ExistsFinsetLevelInvMul

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone

variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

namespace MemPosZero
variable {R : FinsetCoordIdxFinset K dep τ} {q : Nat.Primes} {m : ℕ}

private theorem pow_le_pow_mul_log_add_one (Q : ℕ) : Q ^ 19 ≤ 2 ^ (19 * (Nat.log 2 Q + 1)) := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two Q).le 19

private theorem pow_mul_log_add {Q : ℕ} (hQ : 16 ≤ Q) :
    2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 ≤ Q ^ 50 := by
  have h₁ : 2 ^ (Nat.log 2 Q + 1) ≤ 2 * Q := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h₂ : 2 ^ 39 ≤ Q ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left hQ 12)
  calc 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 = (2 ^ (Nat.log 2 Q + 1)) ^ 38 * 2 := by
        rw [← pow_mul]; ring_nf
    _ ≤ (2 * Q) ^ 38 * 2 := by gcongr
    _ = 2 ^ 39 * Q ^ 38 := by ring
    _ ≤ Q ^ 12 * Q ^ 38 := by gcongr
    _ = Q ^ 50 := by ring

theorem andIntegral2 (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (hg : MemPosZero R q m) :
    AndIntegralImpZero K q (R.fn77 q m) R.fn116 := by
  intro y e hy he x2
  set Λ := R.fn77 q m
  obtain ⟨g, hoff, hdist⟩ := hg.eqGt29 h hs
  obtain ⟨-, -, -, -, x3, -, -, x4, -⟩ := NSEqGtImp.omegaImp4 fintypeImp39
      oneLe15 NSEqGtExists.globalSystem107
  have hsym : NSEqGtImp.ExistsFinsetEqGtExistsOmega K.level R.I (g • y) e ((K.Q : ℝ) ^ 10 * K.μ + 1) := by
    simpa using x4 K.level R.I R.fn116 g⁻¹ y e _ _ 1 x2
      (existsFinset_level_inv_mul h hs R q m g hoff)
  have hgy := hy.smul h g
  have hnorm : nrm (g • y).average2 = nrm y.average2 := LevelDefImp.nrm_smul_average_eq g hy.1
  have hY : 0 ≤ nrm y.average2 := zero_le_nrm _
  have hQ : 16 ≤ K.Q := le_trans (by norm_num) h.le7
  have hk₁ := pow_le_pow_mul_log_add_one K.Q
  have hk₂ := pow_mul_log_add hQ
  have hk₃ : 2 * (19 * (Nat.log 2 K.Q + 1)) ≤ 38 * K.Q := by
    have := Nat.log_lt_self 2 (show K.Q ≠ 0 by omega)
    omega
  generalize 19 * (Nat.log 2 K.Q + 1) = k at hk₁ hk₂ hk₃
  have h6 : (K.Q : ℝ) ^ 19 ≤ 2 ^ k := by exact_mod_cast hk₁
  have h8 : (2 : ℝ) ^ (2 * k) * 2 ≤ (K.Q : ℝ) ^ 50 := by exact_mod_cast hk₂
  have h9 : ((2 * k : ℕ) : ℝ) ≤ 38 * K.Q := by exact_mod_cast hk₃
  have h10 : √2 ^ (2 * k) = 2 ^ k := by rw [pow_mul, Real.sq_sqrt zero_le_two]
  have h11 : 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.level.field9 :=
    calc 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 50 * (K.Q ^ 10 * K.ρ) :=
        Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ two_pos).trans hk₂)
      _ = K.Q ^ 60 * K.ρ := by ring
      _ ≤ K.level.field9 := h.low.1
  have hD := h.zero_lt17
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.one_le17
  have hX : (1 : ℝ) ≤ (K.Q : ℝ) ^ 10 * K.ρ :=
    one_le_mul_of_one_le_of_one_le (h.one_le_pow2 10) hρ
  have hc : 2 * K.level.field105 * (K.level.field9 : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 10 * K.ρ *
      K.D₀ :=
    calc _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.mul_mul_add
      _ ≤ K.J := div_le_self h.zero_lt24.le (h.one_le_pow2 60)
      _ ≤ K.D₀ := h.low.2.2.1
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := le_mul_of_one_le_left hD.le hX
  have h14 : (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ +
      2 * K.level.field105 * (K.level.field9 : ℝ) ^ 2) ≤ K.level.threshold :=
    calc _ ≤ (2 : ℝ) ^ (2 * k) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) := by gcongr; linarith
      _ = (2 : ℝ) ^ (2 * k) * 2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 50 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by gcongr
      _ = (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ := by ring
      _ ≤ K.level.threshold := h.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + 2 * ((2 * k : ℕ) : ℝ) * K.level.mulThresholdAdd <
      K.level.fn268.card := by
    apply h.lt_card
    have e₁ := h.mul_pow_le_pow2 (i := 1) (j := 10) (by norm_num)
    have e₂ := h.mul_pow_le_pow2 (i := 10) (j := 60) (by norm_num)
    have e₃ : 2 * ((2 * k : ℕ) : ℝ) * K.level.mulThresholdAdd ≤ 2 * (38 * K.Q) * K.μ := by
      gcongr
      exacts [h.zeroLeMulThreshold.1, h.zeroLeMulThreshold.2.1]
    rw [pow_one] at e₁
    nlinarith [h.one_le_pow2 10, h.one_le20, h.zero_lt26]
  have ha : 0 ≤ (K.Q : ℝ) ^ 8 * K.lamDefEq * K.J := by
    have := h.zero_lt_lamDef; have := h.zero_lt24; positivity
  have ha' : 0 ≤ K.fn171 60 * K.J := mul_nonneg (h.zero_lt27 60).le h.zero_lt24.le
  have main := x3 K.level R.I _ _ _ _ (hg.fn75 h hs) ha ha'
    (div_nonneg h.zero_lt24.le (h.zero_lt_pow3 60).le) h.zeroLeMulThreshold.1 (2 * k) (g • y) _ _ e _
    hgy.1 hgy.2.1 hgy.2.2 h11 h14 hsym he hcard
  rw [h10, hnorm] at main
  have hvol : (A.pl q).fn269 Λ = 0 := ((A.pl q).of_dist_le ((m : ℝ≥0) • R.y₀) 0).2.1
  have h15 : (A.pl q).fn269 (g • Λ) = 0 := (A.smul_eq_smul_eq q g _).1.trans hvol
  have hinv : NSGlobalSystemDegree.subLogMul d q (g • Λ) (g • y) = NSGlobalSystemDegree.subLogMul d q Λ y :=
    (NSGlobalSystemDegree.globalSystem97 A d q g Λ).2.2.1 y hy.1
  have hlip := (abs_le.1 ((NSGlobalSystemDegree.globalSystem21 A d q _ _ h15 hvol).2.1 (g • y))).1
  rw [hinv, hnorm] at hlip
  have h16 : Real.log (q : ℕ) * (nrm y.average2 * dist (g • Λ) Λ) ≤
      2 * K.fn171 11 * K.J * nrm y.average2 :=
    calc _ ≤ Real.log (q : ℕ) * (nrm y.average2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lamDefEq))) := by
          gcongr
      _ = (m * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lamDefEq) * nrm y.average2 := by ring
      _ ≤ K.divPowDef * (2 * (K.Q : ℝ) ^ 2 * K.lamDefEq) * nrm y.average2 := by
          have := h.zero_lt_lamDef
          gcongr
          linarith [hg.hi, h.field165.1]
      _ = 2 * K.fn171 11 * K.J * nrm y.average2 := by
          have h₁ := K.divPow_mul_eq_add 0
          rw [zero_add, K.zero_eq_lamDef] at h₁
          rw [← h.pow_mul_eq (a := 2) (i := 11) (j := 13) rfl]
          linear_combination (2 * (K.Q : ℝ) ^ 2 * nrm y.average2) * h₁
  have tendstoAtTop := h.zero_lt24
  have hE : ∀ {i j : ℕ}, i ≤ j → K.fn171 j * K.J ≤ K.fn171 i * K.J :=
    fun hij => mul_le_mul_of_nonneg_right (h.le256 hij) tendstoAtTop.le
  have h17 : ∀ {i j : ℕ}, i < j → 100 * (K.fn171 j * K.J) ≤ K.fn171 i * K.J :=
    fun hij => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.mul_le17 hij) tendstoAtTop.le
  have c₀ : (K.Q : ℝ) ^ 8 * K.lamDefEq * K.J / 2 ^ k ≤ K.fn171 11 * K.J :=
    calc _ ≤ (K.Q : ℝ) ^ 8 * K.lamDefEq * K.J / (K.Q : ℝ) ^ 19 :=
          div_le_div_of_nonneg_left ha (h.zero_lt_pow3 19) h6
      _ = K.fn171 11 * K.J := by
          have := h.zero_lt26.ne'
          rw [K.eq_lamDef_div_pow]
          field_simp
  have c₁ : ((K.Q : ℝ) ^ 8 * K.lamDefEq * K.J / 2 ^ k + 2 * (K.fn171 60 * K.J) +
      2 * K.fn171 11 * K.J) * nrm y.average2 ≤ K.fn171 10 * K.J * nrm y.average2 := by
    gcongr
    linarith [hE (i := 11) (j := 60) (by norm_num), h17 (i := 10) (j := 11) (by norm_num),
      mul_pos (h.zero_lt27 11) tendstoAtTop]
  have hB : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lamDefEq * K.J +
      2 * (K.fn171 60 * K.J)) ≤ (K.Q : ℝ) ^ 11 * K.lamDefEq * K.J := by
    have hP : 0 < K.lamDefEq * K.J := mul_pos h.zero_lt_lamDef tendstoAtTop
    have b₁ : K.fn171 60 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lamDefEq * K.J := by
      have := hE (Nat.zero_le 60)
      rw [K.zero_eq_lamDef] at this
      exact (this.trans (le_mul_of_one_le_left hP.le (h.one_le_pow2 8))).trans_eq (by ring)
    have b₂ := h.mul_pow_le_pow2 (i := 9) (j := 10) (by norm_num)
    have b₃ := h.mul_pow_le_pow2 (i := 10) (j := 11) (by norm_num)
    calc _ ≤ (152 * K.Q) * (3 * ((K.Q : ℝ) ^ 8 * K.lamDefEq * K.J)) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = 456 * (K.Q : ℝ) ^ 9 * (K.lamDefEq * K.J) := by ring
      _ ≤ (K.Q : ℝ) ^ 11 * (K.lamDefEq * K.J) := by
          gcongr
          linarith [h.zero_lt_pow3 9]
      _ = (K.Q : ℝ) ^ 11 * K.lamDefEq * K.J := by ring
  have c₂ : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lamDefEq * K.J +
      2 * (K.fn171 60 * K.J)) * K.level.sqrtMulField ≤ K.fn171 49 * K.J :=
    calc _ ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lamDefEq * K.J +
          2 * (K.fn171 60 * K.J)) * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left h.trace.1 (mul_nonneg (by positivity) (by linarith))
      _ ≤ (K.Q : ℝ) ^ 11 * K.lamDefEq * K.J * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K.fn171 49 * K.J := by
          have := h.zero_lt26.ne'
          rw [K.eq_lamDef_div_pow]
          field_simp
  have c₃ : K.fn171 49 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.fn171 40 * K.J := by
    have f : K.J / (K.Q : ℝ) ^ 60 ≤ K.fn171 60 * K.J := by
      rw [K.eq_lamDef_div_pow, div_mul_eq_mul_div]
      gcongr
      exact le_mul_of_one_le_left tendstoAtTop.le h.one_le_lamDef
    linarith [hE (i := 41) (j := 49) (by norm_num), hE (i := 41) (j := 60) (by norm_num),
      h17 (i := 40) (j := 41) (by norm_num), mul_pos (h.zero_lt27 41) tendstoAtTop]
  linarith [mul_le_mul_of_nonneg_right hB he]

end MemPosZero

end ExplicitBounds2.ZeroZero2
