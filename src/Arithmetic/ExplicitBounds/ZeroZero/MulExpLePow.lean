import Arithmetic.ExplicitBounds.ZeroZero.Lemmas
import Arithmetic.CoreLib.NSStruct.SumFinMulTheoremZero
import Arithmetic.ExplicitBounds.NSFactPrimeAnd.GlobalSystem
import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystem2

open scoped NNReal
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone

private theorem add_sqrt_mul_add {t lam P R : ℝ} {b : ℕ} (hb : 20 ≤ b) (hP : 1 ≤ P)
    (ht : 8 * P ≤ t) (isHomogeneousSubOne2 : t ^ b ≤ lam) (hR : R ≤ t ^ (b + 16)) :
    2 + √(12 * R + 8) ≤ lam / P := by
  have h6 : 1 ≤ t := by linarith
  have hP0 : 0 < P := by linarith
  have h8 : 0 ≤ t ^ b := by positivity
  have h10 : 1 ≤ t ^ (b + 16) := one_le_pow₀ h6
  have hsq : t ^ (b + 16) * t ^ 4 ≤ t ^ b * t ^ b := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ h6 (by omega)
  have h2 : (8 * P) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht 2
  have h4 : 80 * P ^ 2 ≤ t ^ 4 := by
    nlinarith [mul_le_mul h2 h2 (by positivity) (by positivity),
      mul_le_mul_of_nonneg_left (one_le_pow₀ hP : 1 ≤ P ^ 2) (sq_nonneg P)]
  have h11 : (12 * R + 8) * (2 * P) ^ 2 ≤ lam ^ 2 := by
    have h5 : t ^ b * t ^ b ≤ lam * lam := mul_le_mul isHomogeneousSubOne2 isHomogeneousSubOne2 h8 (h8.trans isHomogeneousSubOne2)
    nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ t ^ (b + 16))]
  have hs : √(12 * R + 8) ≤ lam / (2 * P) :=
    Real.sqrt_le_iff.2 ⟨by have := h8.trans isHomogeneousSubOne2; positivity,
      by rw [div_pow, le_div_iff₀ (by positivity)]; exact h11⟩
  have hl : 2 ≤ lam / (2 * P) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [le_self_pow₀ h6 (by omega : b ≠ 0)]
  have e : lam / P = lam / (2 * P) + lam / (2 * P) := by field_simp; ring
  linarith

private theorem one_add_mul_sqrt {lam P n k : ℝ} (hP : 0 < P) (hk : 0 < k)
    (hnk : n * (4 * P ^ 2) ≤ k) (isHomogeneousSubOne2 : 2 * P ≤ lam) : 1 + lam * √(n / k) ≤ lam / P := by
  have hs : √(n / k) ≤ 1 / (2 * P) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, div_le_div_iff₀ hk (by positivity)]
    nlinarith
  have h1 : lam * √(n / k) ≤ lam / (2 * P) :=
    (mul_le_mul_of_nonneg_left hs (by linarith)).trans_eq (mul_one_div _ _)
  have h2 : 1 ≤ lam / (2 * P) := by rw [le_div_iff₀ (by positivity)]; linarith
  have e : lam / P = lam / (2 * P) + lam / (2 * P) := by field_simp; ring
  linarith

private theorem mul_add_sqrt_pow {m X k R τ e : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hX : X / k ≤ R)
    (hR : 0 ≤ R) (hτ : τ ≤ 1) (he : 2 + √(12 * R + 8) ≤ e) :
    2 * m + √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k) ≤ m * e := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : 4 * m * (R + 1) * τ / k ≤ 4 * m ^ 2 * (R + 1) := by
    rw [div_le_iff₀ (by linarith)]
    have a : 0 ≤ 4 * m * (R + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hτ a, mul_le_mul_of_nonneg_left hm a,
      mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 4 * m ^ 2 * (R + 1))]
  have h2 : m ^ 2 * (8 * (X / k) + 4) ≤ m ^ 2 * (8 * R + 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg m)
  have hsq : √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k) ≤ m * √(12 * R + 8) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith⟩
  nlinarith

private theorem mul_exp_le_pow {t J H x : ℝ} (ht : 4000 ≤ t) (tendstoAtTop : 1 ≤ J)
    (h9 : Real.exp (-t) ≤ J⁻¹) (hH : H ≤ t) (hx : x ≤ -t ^ 2) :
    H * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have h1 : H * Real.exp x ≤ Real.exp t * Real.exp (-t ^ 2) :=
    mul_le_mul (hH.trans (by linarith [Real.add_one_le_exp t])) (Real.exp_le_exp.2 hx)
      (Real.exp_nonneg _) (Real.exp_nonneg _)
  have h2 : Real.exp t * Real.exp (-t ^ 2) ≤ Real.exp (-t) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le tendstoAtTop (by norm_num)
  linarith

private theorem one_le_pow_div {u : ℕ} {J : ℝ} (tendstoAtTop : 1 ≤ J) (hu : (u : ℝ) ≤ Real.exp J) :
    ht ((u : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have h1 : ht ((u : ℤ), 1) ≤ J := by
    simp only [ht, Int.natAbs_natCast, Int.natAbs_one, Nat.cast_max, Nat.cast_one]
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_right _ _))]
    exact max_le hu (Real.one_le_exp (by linarith))
  calc ht ((u : ℤ), 1) ≤ J := h1
    _ = J ^ (1 : ℝ) := (Real.rpow_one J).symm
    _ ≤ J ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le tendstoAtTop (by norm_num)

namespace NumLogLeLe
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {S : FinsetPrimesMem d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem fintypeDecidable2 (h : NumLogLeLe S b C J t Q) :
    (levelEqPow S b J t Q).FintypeDecidableEqImpFinImp := by
  obtain ⟨-, -, x2, -, eqPtPointOfDef, -, -, x3, -⟩ := NSFactPrimeAnd.factPrime153
  obtain ⟨-, -, -, -, -, -, -, -, -, -, x4, -, -, -, -, -, -, -, -, -, -, -, -, -, -, x5,
    -⟩ := NSEqGtExists.globalSystem107
  obtain ⟨-, -, -, -, -, -, -, x6, -, -, -, -, x7, -⟩ := oneLe15
  have hN := h.leZero3
  obtain ⟨x8, -, -, -, h9⟩ := h.le_le
  set K := levelEqPow S b J t Q
  have h10 : (100 : ℝ) ≤ Q := hN.le197
  have h11 : (1 : ℝ) ≤ Q := by linarith
  have h14 : (0 : ℝ) < (Q : ℝ) ^ 60 := by positivity
  have h15 : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi =>
    (pow_le_pow_right₀ h11 hi).trans h.le6
  have h6 : (1 : ℝ) ≤ t := by linarith
  have h16 : (K.k : ℝ) = (Q : ℝ) ^ 122 := by simp [K, levelEqPow]
  have h17 : (K.k : ℝ) ≤ t := h16 ▸ h15 122 (by norm_num)
  have h18 : 2 ≤ K.k := hN.nodes.1
  have h19 : 0 < K.k := by omega
  have h20 : (1 : ℝ) ≤ K.k := by exact_mod_cast h19
  have hJ1 : (1 : ℝ) ≤ J := hN.one_le11
  have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
  have isHomogeneousSubOne2 : t ^ b ≤ K.lamDefEq := by
    change t ^ b ≤ (S.lam : ℝ)
    rw [h.num.lam]
    exact Nat.le_ceil _
  have hE : K.fn171 60 = K.lamDefEq / (Q : ℝ) ^ 60 := rfl
  have h22 : 8 * (Q : ℝ) ^ 60 ≤ t := by
    have e : (Q : ℝ) ^ 61 = (Q : ℝ) ^ 60 * Q := by ring
    nlinarith [h15 61 (by norm_num)]
  have h24 : 2 + √(12 * (K.ρ₀ : ℝ) + 8) ≤ K.fn171 60 :=
    hE ▸ add_sqrt_mul_add h.le24.le16 (one_le_pow₀ h11) h22 isHomogeneousSubOne2 hρ
  have h25 : K.fn171 60 + 1 + K.lamDefEq * √(n / K.k) ≤ 2 * K.fn171 60 := by
    have hnk : (n : ℝ) * (4 * ((Q : ℝ) ^ 60) ^ 2) ≤ K.k := by
      have hn : (n : ℝ) ≤ Q := hN.le191
      have h26 : (0 : ℝ) < (Q : ℝ) ^ 120 := by positivity
      rw [h16, show ((Q : ℝ) ^ 60) ^ 2 = (Q : ℝ) ^ 120 by ring,
        show (Q : ℝ) ^ 122 = (Q : ℝ) ^ 120 * (Q * Q) by ring]
      nlinarith [mul_le_mul hn (by linarith : (4 : ℝ) ≤ Q) (by norm_num) (by linarith)]
    have h8 : t ≤ t ^ b := le_self_pow₀ h6 (by have := h.le24.le16; omega)
    have h2 : 2 * (Q : ℝ) ^ 60 ≤ K.lamDefEq := by linarith
    have := one_add_mul_sqrt h14 (by positivity) hnk h2
    rw [hE]
    linarith
  intro σ _ _ Z z α γ a y h27
  have hfin : A.RangeStepFinite y := h27.rep.1.1
  obtain ⟨F⟩ := x2 Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => -((v : ℕ) : ℤ) - 1) 0 h27.locAnd
    h27.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_le]; constructor <;> omega) h19 hfin h27.field125.1
  have h28 : ∀ u : ℕ, F.Pred6 ((u : ℤ), 1) := fun u =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
    h27.sum_le.trans ((h15 28 (by norm_num)).trans (le_self_pow₀ h6 (by norm_num)))
  have hnum := fun (u : ℕ) (hu : (u : ℝ) ≤ Real.exp J) =>
    NSFactPrimeAnd.globalSystem28 F S b C J t a _ _ _ ((u : ℤ), 1) h.num h.le24 h.zeroLt2 h27.ne h27.locAnd.1 hfin
      h27.rep.2 hsum h27.fieldEqGtEqGt ⟨h19, h17.trans (le_self_pow₀ h6 (by norm_num))⟩
      (h17.trans (le_self_pow₀ h6 (by norm_num))) hρ h27.field125.2 (h28 u) (one_le_pow_div hJ1 hu)
  refine ⟨fun u => F.oneNamespaceDefPred ((u : ℤ), 1), fun u hu => ?_, ?_⟩
  · have h29 : z γ - z α ≤ -t ^ 2 := by
      have := h27.field32
      change z γ + t ^ 2 ≤ z α at this
      linarith
    have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π := mul_exp_le_pow x8 hJ1 h9 h17 h29
    obtain ⟨-, hD, -, hrep⟩ := hnum u hu
    have fib := eqPtPointOfDef F S ((u : ℤ), 1) hfin (h28 u)
    have h30 := x5 S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast h19.ne' : (K.k : ℝ≥0) ≠ 0)] at h30
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · change J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast
      nlinarith [sq_nonneg J]
    · refine x4 S _ _ _ _ _ _ _ _ _ h30 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left h25 (Nat.cast_nonneg _)
      · push_cast
        linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith [pow_le_pow_right₀ hJ1 (by norm_num : 5 ≤ 6)]
  · obtain ⟨τ₀, x9, x10, x11⟩ := x3 F S hfin h18 fun v => by omega
    have h33 : F.mulAddMul4 S ≤ J ^ (3 / 2 : ℝ) := (hnum 0 (by simpa               using (Real.exp_pos J).le)).1
    have x12 := x7 S τ₀ (J ^ (3 / 2 : ℝ)) 1 x9 one_pos fun s          => (x10 s).trans h33
    have hμ : 2 * J ^ (3 / 2 : ℝ) / 1 ≤ K.μ := by
      have h1 : J ^ (3 / 2 : ℝ) ≤ J ^ 2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2 : (2 : ℝ) ≤ J ^ 4 :=
        le_trans (by linarith [h.le24.le12]) (le_self_pow₀ hJ1                (by norm_num))
      change _ ≤ J ^ 6
      rw [div_one, show J ^ 6 = J ^ 2 * J ^ 4 by ring]
      nlinarith [sq_nonneg J]
    have hX : nrm (F.oneNamespaceDefPred (0, 1)).average2 / K.k ≤ K.ρ₀ := by
      rw [div_le_iff₀ (by positivity)]
      have := NSStruct.nrm_average_le (eqPtPointOfDef F S (0, 1) hfin (h28 0)).2.1
      push_cast at this
      linarith
    refine x6 S _ _ _ _ x12 hμ fun q _ hq m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have fn94 : padicValInt (q : ℕ) (((q : ℕ) ^ m : ℕ) : ℤ) = m := by
        have := Fact.mk q.2
        rw [padicValInt.of_nat, padicValNat.prime_pow]
      have hs := x11 q ((q : ℕ) ^ m) (pow_pos q.2.pos m)
      simp only [fn94, NNReal.coe_natCast] at hs
      exact hs.trans (mul_add_sqrt_pow (Nat.one_le_cast.2 hm) h20 hX                     (Nat.cast_nonneg _) hq h24)

end NumLogLeLe

end ExplicitBounds2.ZeroZero2
