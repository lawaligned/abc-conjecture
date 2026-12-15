import Arithmetic.ExplicitBounds.ZeroZero.Lemmas
import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystem2

open scoped NNReal
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone

private theorem zero_le_totalOf {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    0 ≤ NSAbsFinEq.totalOf n κ a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) hκ

private theorem totalOf_le_mul_sum {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    NSAbsFinEq.totalOf n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  rw [NSAbsFinEq.totalOf, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

namespace LevelDefImp
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (K : LevelDefImp d n)

private theorem zero_le_sumTotal_and {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0)
    {B : ℝ} (hz : ∀ α, 0 ≤ z α ∧ z α ≤ B) :
    0 ≤ K.sumTotalOfEq z a ∧ K.sumTotalOfEq z a ≤ B * (n * K.level.κ) * ∑ x, (a x : ℝ) := by
  have hκ := K.level.zeroLe5
  refine ⟨Finset.sum_nonneg fun α _ => mul_nonneg (zero_le_totalOf hκ _) (hz α).1, ?_⟩
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hs : 0 ≤ ∑ j, (a (α, j) : ℝ) := Finset.sum_nonneg fun j _ => (a (α, j)).2
  calc NSAbsFinEq.totalOf n K.level.κ (fun j => a (α, j)) * z α
      ≤ (n * K.level.κ * ∑ j, (a (α, j) : ℝ)) * B :=
        mul_le_mul (totalOf_le_mul_sum hκ _) (hz α).2 (hz α).1 (by positivity)
    _ = B * (n * K.level.κ) * ∑ j, (a (α, j) : ℝ) := by ring

end LevelDefImp

namespace NumLogLeLe
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {S : FinsetPrimesMem d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem fintypeDecidable3 (h : NumLogLeLe S b C J t Q) :
    (levelEqPow S b J t Q).FintypeDecidableEqImp3 := by
  intro σ _ _ Z z a hz hcard hsum
  have hU := h.leZero3
  obtain ⟨x2, -, hlt, x3, -⟩ := h.le_le
  obtain ⟨-, x4⟩ := NSEqGtExists.globalSystem50
  obtain ⟨_, _, _, _, _, _, _, _, _, _, x5, _⟩ := NSEqGtExists.globalSystem107
  have h6 : ∀ i : ℕ, (0 : ℝ) < (Q : ℝ) ^ i := hU.zero_lt_pow3
  have h8 : ∀ i : ℕ, (1 : ℝ) ≤ (Q : ℝ) ^ i := hU.one_le_pow2
  have h9 : ∀ {i j : ℕ}, i < j → 100 * (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hU.mul_pow_le_pow2
  have h10 : ∀ {x : ℝ}, 0 ≤ x → ∀ {i j : ℕ}, i < j → 100 * (x / (Q : ℝ) ^ j) ≤ x / (Q : ℝ) ^ i :=
    fun hx _ _ hij => hU.mul_div_pow_le hx hij
  have h11 : ∀ (x : ℝ) {a i j : ℕ}, j = i + a →
      (Q : ℝ) ^ a * (x / (Q : ℝ) ^ j) = x / (Q : ℝ) ^ i :=
    fun x _ _ _ e => hU.pow_mul_div_pow x e
  have h14 : ∀ i ≤ 200, (Q : ℝ) ^ i ≤ t := fun i hi => (hU.pow_le_pow2 hi).trans h.le6
  have h15 : 1 ≤ t := (h8 0).trans (h14 0 (by norm_num))
  have h16 : 0 < t := by linarith
  have hJ1 : 1 ≤ J := hU.one_le11
  have h17 : 0 < J := by linarith
  set L : ℝ := (S.lam : ℝ)
  have h18 : 0 ≤ L := S.lam.2
  set s : ℝ := ∑ x, (a x : ℝ)
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have h19 : s ≤ (Q : ℝ) ^ 28 := hsum
  have h20 : (Fintype.card σ : ℝ) * n ≤ t ^ 7 := calc
    (Fintype.card σ : ℝ) * n ≤ (Q : ℝ) ^ 15 * Q :=
        mul_le_mul (by exact_mod_cast hcard) hU.le191 (Nat.cast_nonneg n) (h6 15).le
    _ = (Q : ℝ) ^ 16 := by ring
    _ ≤ t ^ 7 := (h14 16 (by norm_num)).trans (le_self_pow₀ h15 (by norm_num))
  have hst : s ≤ t ^ 3 :=
    h19.trans ((h14 28 (by norm_num)).trans (le_self_pow₀ h15 (by norm_num)))
  obtain ⟨y, eqPtPointOfDef, x6, -, hD, x7⟩ :=
    x4 S b C J t Z z 0 a h.num h.le24 hz (Real.rpow_nonneg h17.le _) h20 hst
  have h22 : 4 * s / t ^ 3 + (1 + s) / t ^ 4 ≤ 1 / (Q : ℝ) ^ 60 := by
    have h1 : 4 * s / t ^ 3 ≤ 4 * s / t :=
      div_le_div_of_nonneg_left (by positivity) h16 (le_self_pow₀ h15 (by norm_num))
    have h2 : (1 + s) / t ^ 4 ≤ (1 + s) / t :=
      div_le_div_of_nonneg_left (by positivity) h16 (le_self_pow₀ h15 (by norm_num))
    have h3 : (4 * s + (1 + s)) / t ≤ 1 / (Q : ℝ) ^ 60 := by
      rw [div_le_div_iff₀ h16 (h6 60)]
      calc (4 * s + (1 + s)) * (Q : ℝ) ^ 60 ≤ 6 * (Q : ℝ) ^ 28 * (Q : ℝ) ^ 60 := by
            gcongr; linarith [h8 28]
        _ = 6 * (Q : ℝ) ^ 88 := by ring
        _ ≤ (Q : ℝ) ^ 89 := by linarith [h9 (by norm_num : 88 < 89), h6 88]
        _ ≤ 1 * t := by rw [one_mul]; exact h14 89 (by norm_num)
    rw [add_div] at h3
    linarith
  have h24 : 100 * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) := by
    have h1 : 100 ≤ J ^ (1 / 6 : ℝ) := calc
      (100 : ℝ) ≤ t := by linarith
      _ ≤ t ^ (b + 30) := le_self_pow₀ h15 (by omega)
      _ ≤ J ^ (1 / 10 : ℝ) := x3
      _ ≤ J ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h2 : J ^ (-1 / 3 : ℝ) = J ^ (1 / 6 : ℝ) * J ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add h17]; norm_num
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h17.le _)
  set K := levelEqPow S b J t Q
  have h25 : ∀ α, 0 ≤ z α ∧ z α ≤ 2 * J := fun α =>
    ⟨S.memSizesZero _ (hz α).1, (h.num.sizes _ (hz α).1).2⟩
  obtain ⟨hg0, hg⟩ := K.zero_le_sumTotal_and z a h25
  set X : ℝ := L ^ 2 * J with hX
  have h26 : 0 ≤ X := by positivity
  have h27 : K.sumTotalOfEq z a ≤ (Q : ℝ) ^ 29 * X := by
    have hnk : n * S.κ ≤ 2 / 5 * Q * L ^ 2 := hU.mul_le_div_mul_lamDef_pow
    calc K.sumTotalOfEq z a ≤ 2 * J * (n * S.κ) * s := hg
      _ ≤ 2 * J * (2 / 5 * Q * L ^ 2) * (Q : ℝ) ^ 28 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnk (by positivity)) h19 hs0 (by positivity)
      _ = 4 / 5 * ((Q : ℝ) ^ 29 * X) := by ring
      _ ≤ (Q : ℝ) ^ 29 * X := by nlinarith [h6 29]
  have h28 : d.D y ≤ K.sumTotalOfEq z a + X / (Q : ℝ) ^ 60 := by
    have h29 : (Q : ℝ) ^ 100 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact h.le6)
    have e1 : 3 / √t * K.sumTotalOfEq z a ≤ 3 * (X / (Q : ℝ) ^ 71) := calc
      3 / √t * K.sumTotalOfEq z a ≤ 3 / (Q : ℝ) ^ 100 * ((Q : ℝ) ^ 29 * X) :=
          mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (h6 100) h29) h27 hg0
            (by positivity)
      _ = 3 * ((Q : ℝ) ^ 29 * (X / (Q : ℝ) ^ 100)) := by ring
      _ = 3 * (X / (Q : ℝ) ^ 71) := by rw [h11 X (by norm_num : 100 = 71 + 29)]
    have e2 : X / t ^ 13 ≤ X / (Q : ℝ) ^ 71 :=
      div_le_div_of_nonneg_left h26 (h6 71)
        ((h14 71 (by norm_num)).trans (le_self_pow₀ h15 (by norm_num)))
    have h30 : 100 * (X / (Q : ℝ) ^ 71) ≤ X / (Q : ℝ) ^ 60 :=
      h10 h26 (by norm_num)
    have h33 : 0 ≤ X / (Q : ℝ) ^ 71 := div_nonneg h26 (h6 71).le
    have hD' : d.D y ≤ (1 + 3 / √t) * K.sumTotalOfEq z a + X / t ^ 13 := hD
    nlinarith
  have hD1 : d.D y ≤ J ^ (5 / 4 : ℝ) := by
    have h34 : L ≤ J ^ (1 / 10 : ℝ) :=
      (le_mul_of_one_le_right h18 (one_le_pow₀ h15)).trans hlt
    have h35 : 2 * (Q : ℝ) ^ 29 ≤ t ^ 29 := calc
      2 * (Q : ℝ) ^ 29 ≤ (Q : ℝ) ^ 30 := by
          linarith [h9 (by norm_num : 29 < 30), h6 29]
      _ ≤ t ^ 29 := (h14 30 (by norm_num)).trans (le_self_pow₀ h15 (by norm_num))
    have h36 : X / (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 29 * X :=
      (div_le_self h26 (h8 60)).trans (le_mul_of_one_le_left h26 (h8 29))
    calc d.D y ≤ 2 * (Q : ℝ) ^ 29 * L * L * J := by rw [hX] at h27 h36 h28; nlinarith
      _ ≤ t ^ 29 * L * L * J := by gcongr
      _ = (L * t ^ 29) * L * J := by ring
      _ ≤ J ^ (1 / 10 : ℝ) * J ^ (1 / 10 : ℝ) * J := by gcongr
      _ = J ^ (6 / 5 : ℝ) := by
          rw [← Real.rpow_add h17, ← Real.rpow_add_one h17.ne']
          norm_num
      _ ≤ J ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  refine ⟨y, ⟨x6, hD1⟩, ⟨⟨eqPtPointOfDef, x6.mono ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [one_mul]
    exact Nat.floor_le_floor ((pow_le_pow_right₀ h15 (by omega)).trans x3)
  · change d.D y ≤ ((1 : ℕ) : ℝ) * J ^ 2
    rw [Nat.cast_one, one_mul, ← Real.rpow_two]
    exact hD1.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  · refine x5 S Z _ y _ _ _ _ _ _ x7 ?_ ?_ ?_
    · rw [← Finset.sum_div, ← mul_div_assoc]
      calc L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L * (1 / (Q : ℝ) ^ 60) :=
            mul_le_mul_of_nonneg_left h22 h18
        _ = L / (Q : ℝ) ^ 60 := mul_one_div L _
    · change ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ)
      exact_mod_cast h24
    · change J ^ 5 ≤ ((1 : ℕ) : ℝ) * J ^ 6
      rw [Nat.cast_one, one_mul]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
  · change d.D y ≤ K.sumTotalOfEq z a + L / (Q : ℝ) ^ 60 * L * J
    calc d.D y ≤ K.sumTotalOfEq z a + X / (Q : ℝ) ^ 60 := h28
      _ = K.sumTotalOfEq z a + L / (Q : ℝ) ^ 60 * L * J := by rw [hX]; ring

end NumLogLeLe

end ExplicitBounds2.ZeroZero2
