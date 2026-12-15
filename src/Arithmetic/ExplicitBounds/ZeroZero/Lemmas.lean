import Arithmetic.ExplicitBounds.ZeroZero.ZeroLtLamDef

open scoped NNReal
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone

namespace NumLogLeLe
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {S : FinsetPrimesMem d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

private theorem pow_one_div_pow {J : ℝ} (tendstoAtTop : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast tendstoAtTop]
  ring_nf

private theorem pow_le3 {q t : ℝ} {a : ℕ} (hq : 1 ≤ q) (ha : a ≤ 200)
    (ht : q ^ 200 ≤ t) : q ^ a ≤ t :=
  (pow_le_pow_right₀ hq ha).trans ht

private theorem mul_pow_le4 {c q t : ℝ} {a : ℕ} (hc : c ≤ q) (hq : 1 ≤ q) (ha : a < 200)
    (ht : q ^ 200 ≤ t) : c * q ^ a ≤ t :=
  calc c * q ^ a ≤ q * q ^ a := by gcongr
    _ = q ^ (a + 1) := (pow_succ' q a).symm
    _ ≤ t := pow_le3 hq (by         omega) ht

private theorem mul_le_mul_pow2 {n q : ℝ} (hn : n ≤ q) (hq : 1 ≤ q) :
    2 * n ≤ (2 * q) ^ 2 := by
  nlinarith

private theorem sub_pow_le_mul {t : ℝ} (ht : 20 ≤ t) : -t ^ 2 ≤ 20 * -t := by nlinarith

private theorem mul_sub_pow_le {n t : ℝ} (h : 11 * n + 20 ≤ t) (ht : 0 ≤ t) :
    n * (11 * t) - t ^ 2 ≤ 20 * -t := by
  nlinarith

private theorem pow_add_mul_le {t : ℝ} (ht : 4000 ≤ t) : t ^ 2 + 11 * t ≤ t ^ 3 := by nlinarith

private theorem lt_pow2 {J : ℝ} (h : 20 ≤ J) : 2 < J ^ 2 := by nlinarith

theorem le_le (h : NumLogLeLe S b C J t Q) :
    4000 ≤ t ∧ t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧
      t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast h.le7
  have h6 : (4000 : ℝ) ≤ t :=
    calc (4000 : ℝ) ≤ 100 ^ 2 := by norm_num
      _ ≤ (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ t := h.le6
  have h8 : (1 : ℝ) ≤ t := by linarith
  have hb : 20 ≤ b := h.le24.le16
  have isHomogeneousSubOne2 : t ^ b ≤ (S.lam : ℝ) := by rw [h.num.lam]; exact Nat.le_ceil _
  have h9 : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by
      rw [h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have : t ^ b * 2 ≤ t ^ b * t := by gcongr; linarith
    rw [pow_succ]
    linarith [one_le_pow₀ (n := b) h8]
  have h10 : t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) := by
    have hp : (t ^ (b + 30)) ^ 10 ≤ J := by rw [← pow_mul, Nat.mul_comm]; exact h.le24.powMulAddLe
    calc t ^ (b + 30) = ((t ^ (b + 30)) ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ J ^ ((10 : ℕ) : ℝ)⁻¹ := by gcongr
      _ = J ^ (1 / 10 : ℝ) := by norm_num
  have tendstoAtTop : 0 < J := by linarith [h.le24.le12]
  refine ⟨h6, (pow_le_pow_right₀ h8 hb).trans isHomogeneousSubOne2, ?_, h10, ?_⟩
  · calc (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 := by gcongr
      _ = t ^ (b + 30) := by ring
      _ ≤ J ^ (1 / 10 : ℝ) := h10
  · rw [Real.exp_neg]
    exact inv_anti₀ tendstoAtTop ((Real.exp_log tendstoAtTop).symm.le.trans (Real.exp_le_exp.2 h.le24.log_le))

theorem leZero3 (h : NumLogLeLe S b C J t Q) : (levelEqPow S b J t Q).LeZeroLt := by
  obtain ⟨h6, isHomogeneousSubOne2, h9, h10, x2⟩ := h.le_le
  have h11 : (20 : ℝ) ≤ J := h.le24.le12
  have h14 : 0 ≤ J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hu : J ^ (1 / 10 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 2 := by
    rw [pow_one_div_pow h14]; norm_num
  have fn94 : J ^ (1 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 5 := by
    rw [pow_one_div_pow h14]; norm_num
  have hD : J ^ (5 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 25 := by
    rw [pow_one_div_pow h14]; norm_num
  have hpi : J ^ (-1 / 2 : ℝ) = ((J ^ (1 / 20 : ℝ)) ^ 10)⁻¹ := by
    rw [pow_one_div_pow h14, ← Real.rpow_neg h14]; norm_num
  have h15 : J = (J ^ (1 / 20 : ℝ)) ^ 20 := by rw [pow_one_div_pow h14]; norm_num
  have hw0 : 0 ≤ J ^ (1 / 20 : ℝ) := Real.rpow_nonneg h14 _
  have h16 : (S.field9 : ℝ) ≤ J ^ (1 / 4 : ℝ) := by
    rw [h.num.field9]; exact Nat.floor_le (Real.rpow_nonneg h14 _)
  rw [hu] at h10 h9
  rw [fn94] at h16
  generalize J ^ (1 / 20 : ℝ) = w at hu fn94 hD hpi h15 hw0 h16 h10 h9
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast h.le7
  have h17 : (1 : ℝ) ≤ Q := by linarith
  have ht : (Q : ℝ) ^ 200 ≤ t := h.le6
  have h8 : 1 ≤ t := by linarith
  have h18 : 0 ≤ t := by linarith
  have hb : 20 ≤ b := h.le24.le16
  have h19 : t ^ 50 ≤ w ^ 2 := (pow_le_pow_right₀ h8 (by omega)).trans h10
  have h20 : t ≤ w := by
    have h2 : t ^ 2 ≤ w ^ 2 := (pow_le_pow_right₀ h8 (by norm_num)).trans h19
    exact (pow_le_pow_iff_left₀ h18 hw0 (by norm_num)).1 h2
  have hw1 : 1 ≤ w := h8.trans h20
  have hwk : ∀ {k : ℕ}, k ≠ 0 → t ≤ w ^ k := fun hk => h20.trans (le_self_pow₀ hw1 hk)
  have h22 : (0 : ℝ) ≤ S.lam := S.lam.2
  have h24 : (S.lam : ℝ) ≤ w ^ 2 := (le_mul_of_one_le_right h22 (one_le_pow₀ h8)).trans h9
  have h25 : (Q : ℝ) ^ 60 ≤ J := by
    rw [h15]; exact (pow_le3 h17 (by norm_num) ht).trans (hwk (by norm_num))
  have hc₀ : S.field105 ≤ t ^ 2 := h.num.field105
  have hη : S.η = (J ^ 2)⁻¹ := by rw [h.num.η, inv_pow]
  have h26 : (J ^ 2)⁻¹ * J ^ 6 = J ^ 4 := by field_simp
  have h27 : t ^ 4 ≤ J := by
    rw [h15]
    exact (pow_le_pow_left₀ h18 h20 4).trans (pow_le_pow_right₀ hw1 (by norm_num))
  refine
    { le7 := h.le7
      zeroLt2 := h.zeroLt2
      le19 := h.le19
      le9 := h25
      powLeLamDef := ((pow_le3 h17 (by norm_num) ht).trans
        (le_self_pow₀ h8 (by norm_num))).trans isHomogeneousSubOne2
      powDivLeAnd := ?_
      zeroLeField := ?_
      trace := ?_
      mul_mul_add := ?_
      low := ?_
      zeroLeMulThreshold := ?_
      le_mul_pow_mul_and := ?_
      zeroLtAnd := ?_
      field165 := ?_
      mem7 := ?_
      field147 := ?_
      nodes := ?_ }
  · obtain ⟨h28, h29, -, field103⟩ := h.num.powDivLeAnd
    exact ⟨h28, h29, field103⟩
  ·
    change 0 ≤ S.field21 ∧ S.field21 * (Q : ℝ) ^ 2 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    obtain ⟨e0, e1⟩ := h.num.field21
    refine ⟨e0, ?_⟩
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast h.le19
    have hs : √(2 * (n : ℝ)) ≤ 2 * Q :=
      Real.sqrt_le_iff.2 ⟨by positivity, mul_le_mul_pow2 hn h17⟩
    have h30 : 2 * (Q : ℝ) ^ 63 ≤ t ^ 2 :=
      (mul_pow_le4 (by linarith) h17 (by norm_num) ht).trans (le_self_pow₀ h8 two_ne_zero)
    calc S.field21 * (Q : ℝ) ^ 2 ≤ (2 * Q * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by
          gcongr; exact e1.trans (by gcongr)
      _ ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * (Q : ℝ) * S.lam * (Q : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.lam * (2 * (Q : ℝ) ^ 63) := by
              ring
          _ ≤ S.lam * t ^ 2 := by gcongr
  ·
    change S.sqrtMulField ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    refine ⟨?_, ?_⟩
    · unfold FinsetPrimesMem.sqrtMulField
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h120 : 8 * (Q : ℝ) ^ 120 ≤ w ^ 35 :=
        (mul_pow_le4 (by linarith) h17 (by norm_num) ht).trans (hwk (by norm_num))
      calc 8 * (S.field9 : ℝ) * S.η ≤ 8 * w ^ 5 * (J ^ 2)⁻¹ := by rw [hη]; gcongr
        _ = 8 * w ^ 5 / (w ^ 20) ^ 2 := by rw [h15, div_eq_mul_inv]
        _ ≤ (1 / (Q : ℝ) ^ 60) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          calc 8 * w ^ 5 * ((Q : ℝ) ^ 60) ^ 2 = w ^ 5 * (8 * (Q : ℝ) ^ 120) := by ring
            _ ≤ w ^ 5 * w ^ 35 := by gcongr
            _ = 1 * (w ^ 20) ^ 2 := by ring
    · rw [hη, one_div]
      exact inv_anti₀ (by positivity) (h25.trans (le_self_pow₀ hJ1 two_ne_zero))
  ·
    change 2 * S.field105 * (S.field9 : ℝ) ^ 2 ≤ J / (Q : ℝ) ^ 60
    rw [le_div_iff₀ (by positivity)]
    have h33 : 2 * (Q : ℝ) ^ 60 ≤ t := mul_pow_le4 (by linarith) h17 (by norm_num) ht
    calc 2 * S.field105 * (S.field9 : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.field105 *
        (S.field9 : ℝ) ^ 2 * (2 * (Q : ℝ) ^ 60) := by
          ring
      _ ≤ t ^ 2 * (w ^ 5) ^ 2 * t := by gcongr
      _ = t ^ 3 * w ^ 10 := by ring
      _ ≤ w ^ 10 * w ^ 10 := by
        gcongr
        exact (pow_le_pow_left₀ h18 h20 3).trans (pow_le_pow_right₀ hw1 (by norm_num))
      _ = J := by rw [h15]; ring
  ·
    change Q ^ 60 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.field9 ∧
      (Q : ℝ) ^ 60 * (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) * J ^ 2 ≤ S.threshold ∧ J ≤ J ^ 2 ∧
      (S.lam : ℝ) ≤ (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ)
    rw [hu]
    refine ⟨?_, ?_, le_self_pow₀ hJ1 two_ne_zero, ?_⟩
    · rw [h.num.field9, fn94]
      apply Nat.le_floor
      push_cast
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℝ) ≤ w ^ 3 * w ^ 2 := by
            gcongr
            · exact (pow_le3 h17 (by norm_num) ht).trans (hwk (by norm_num))
            · exact Nat.floor_le (by positivity)
        _ = w ^ 5 := by ring
    · rw [h.num.threshold]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℕ) * J ^ 2 ≤ (w ^ 18 * w ^ 2) * J ^ 2 := by
            gcongr
            · exact (pow_le3 h17 (by norm_num) ht).trans (hwk (by norm_num))
            · exact Nat.floor_le (by positivity)
        _ = J ^ 3 := by rw [h15]; ring
    · have hc : ((⌈t ^ b⌉₊ : ℕ) : ℝ) ≤ w ^ 2 := h.num.lam ▸ h24
      rw [h.num.lam]
      exact_mod_cast Nat.le_floor hc
  ·
    change 0 ≤ S.mulThresholdAdd ∧ S.mulThresholdAdd ≤ J ^ 6 ∧ (Q : ℝ) ^ 20 * J ^ 2 ≤ S.η * J ^ 6
    have hcR : S.field105 * (S.field9 : ℝ) ^ 2 ≤ J ^ 3 :=
      calc S.field105 * (S.field9 : ℝ) ^ 2 ≤ t ^ 2 * (w ^ 5) ^ 2 := by gcongr
        _ ≤ w ^ 10 * (w ^ 5) ^ 2 := by
          gcongr
          exact (pow_le_pow_left₀ h18 h20 2).trans (pow_le_pow_right₀ hw1 (by norm_num))
        _ = J := by rw [h15]; ring
        _ ≤ J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
    have h34 : S.mulThresholdAdd = 4 * (J ^ 3 + S.field105 * (S.field9 : ℝ) ^ 2) / (J ^
        2)⁻¹ := by
      unfold FinsetPrimesMem.mulThresholdAdd; rw [h.num.threshold, hη]
    rw [h34, hη, h26]
    have h35 : 0 ≤ S.field105 := S.structField.nonneg
    refine ⟨div_nonneg (by positivity) (by positivity), ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity), mul_comm (J ^ 6), h26]
      calc 4 * (J ^ 3 + S.field105 * (S.field9 : ℝ) ^ 2) ≤ 8 * J ^ 3 := by linarith
        _ ≤ J * J ^ 3 := by gcongr; linarith
        _ = J ^ 4 := by ring
    · calc (Q : ℝ) ^ 20 * J ^ 2 ≤ J ^ 2 * J ^ 2 := by
            gcongr
            exact ((pow_le_pow_right₀ h17 (by norm_num)).trans h25).trans
              (le_self_pow₀ hJ1 two_ne_zero)
        _ = J ^ 4 := by ring
  ·
    change (Q : ℝ) ^ 60 * J ^ 6 < S.fn268.card
    have hcard : J ^ 9 / 2 ≤ S.fn268.card := h.num.powDivLe
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr
      _ = J ^ 7 := by ring
      _ < J ^ 9 / 2 := by
        have : 2 * J ^ 7 < J ^ 2 * J ^ 7 := by gcongr; exact lt_pow2 h11
        linarith [show J ^ 2 * J ^ 7 = J ^ 9 by ring]
      _ ≤ S.fn268.card := hcard
  ·
    change 0 < J ^ (-1 / 2 : ℝ) ∧ (Q : ℝ) ^ 60 * Real.exp (-t ^ 2) ≤ J ^ (-1 / 2 : ℝ) ∧
      (Q : ℝ) ^ 60 * Real.exp (n * S.field93 - t ^ 2) ≤ J ^ (-1 / 2 : ℝ)
    have h36 : Real.exp (20 * -t) ≤ (w ^ 20)⁻¹ ^ 20 := by
      rw [← h15, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      gcongr
    have hfin : (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ J ^ (-1 / 2 : ℝ) := by
      have h37 : (Q : ℝ) ^ 60 ≤ w ^ 390 :=
        (pow_le3 h17 (by norm_num) ht).trans (hwk (by norm_num))
      calc (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ w ^ 390 * (w ^ 20)⁻¹ ^ 20 := by gcongr
        _ = J ^ (-1 / 2 : ℝ) := by rw [hpi]; field_simp
    refine ⟨Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < J) _, ?_, ?_⟩
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hfin
      exact sub_pow_le_mul (by linarith)
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hfin
      rw [h.num.field93]
      exact mul_sub_pow_le h.le24.leAndMul.2.1 h18
  ·
    change 0 ≤ t ^ 2 ∧ 0 ≤ S.field93 ∧ t ^ 2 + S.field93 ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 2 * t ^ 2 ≤ divPowAdd J t Q ∧
        divPowAdd J t Q ≤ 2 * (J / (Q : ℝ) ^ 12)
    have maxAbsZero : t ^ 2 + 11 * t ≤ t ^ 3 := pow_add_mul_le h6
    refine ⟨sq_nonneg t, by rw [h.num.field93]; linarith, ?_, le_rfl, ?_⟩
    · rw [h.num.field93, le_div_iff₀ (by positivity)]
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ t ^ 3 * t := by
            gcongr; exact pow_le3 h17 (by norm_num) ht
        _ = t ^ 4 := by ring
        _ ≤ J := h27
    · have h2t : 2 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        have h12 : 2 * (Q : ℝ) ^ 12 ≤ t := mul_pow_le4 (by linarith) h17 (by norm_num) ht
        calc 2 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (2 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * t ^ 2 := by gcongr; exact h12.trans (le_self_pow₀ h8 two_ne_zero)
          _ = t ^ 4 := by ring
          _ ≤ J := h27
      unfold divPowAdd
      linarith
  ·
    change t ^ 2 ∈ S.sizes ∧ ∀ i : ℕ, i ≤ Q ^ 13 + 1 →
      divPowAdd J t Q + i * (J / (Q : ℝ) ^ 13) ∈ S.sizes
    rw [h.sizes]
    refine ⟨Finset.mem_insert_self _ _, fun i hi => Finset.mem_insert_of_mem ?_⟩
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  ·
    intro P x3
    obtain ⟨p1, p2⟩ := h.num.memPowLe P x3
    refine ⟨?_, p2⟩
    change (S.lam : ℝ) ^ 3 ≤ ((P : ℕ) : ℝ)
    have h38 : (S.lam : ℝ) ≤ J := by
      rw [h15]; exact h24.trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := by gcongr
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    change 2 ≤ Q ^ 122 ∧ Q ^ 122 * ⌊t ^ (b + 16)⌋₊ ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2
    rw [hu]
    have h39 : (Q : ℝ) ^ 122 ≤ t := pow_le3 h17 (by norm_num) ht
    refine ⟨(show 2 ≤ Q by have := h.le7; omega).trans (Nat.le_self_pow (by norm_num) Q), ?_, ?_⟩
    · apply Nat.le_floor
      push_cast
      calc (Q : ℝ) ^ 122 * (⌊t ^ (b + 16)⌋₊ : ℝ) ≤ t * t ^ (b + 16) := by
            gcongr
            exact Nat.floor_le (by positivity)
        _ = t ^ (b + 17) := by ring
        _ ≤ t ^ (b + 30) := pow_le_pow_right₀ h8 (by omega)
        _ ≤ w ^ 2 := h10
    · push_cast
      rw [hD, h15]
      calc (Q : ℝ) ^ 122 * w ^ 25 ≤ w ^ 15 * w ^ 25 := by
            gcongr; exact h39.trans (hwk (by norm_num))
        _ = (w ^ 20) ^ 2 := by ring

end NumLogLeLe

end ExplicitBounds2.ZeroZero2
