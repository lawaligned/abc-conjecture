import Arithmetic.E.Lifting.Lifts

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.Lifting
open CoreLib CoreLib.ModP MetricCone
open CoreLib.ModP.NSImpImp2 (fn144)

namespace FactPrimeImpFactPrime17

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X]

theorem nrm_le_nrm_add_dist (x y : X) : nrm x ≤ nrm y + dist x y := by
  unfold nrm
  linarith [dist_triangle x y 0]

variable [Convexity X]

theorem dist_smul_pow_le (h q V : X) (W : ℝ≥0) :
    dist h (W • q ⊞₂ V) ^ 2 ≤ dist h V ^ 2 - 2 * W * inner_ h q + W ^ 2 * nrm q ^ 2 + 2 * W * inner_ q V := by
  have h₁ := inner__add_inner__inner_ h (W • q) V
  rw [inner__smul_eq_mul_inner_2] at h₁
  have h₂ := nrm_pow_eq_nrm_pow_add_nrm (W • q) V
  rw [nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_, mul_pow] at h₂
  rw [dist_pow_eq_pow_add, dist_pow_eq_pow_add, h₂]
  linarith

theorem nrm_le_nrm_add_nrm (x y : X) {ν : ℝ} (hν : 0 ≤ ν) (hx : nrm x = ν) (hy : nrm y = ν) : nrm (x ⊞₂ y) ≤ 2 * ν := by
  have h₁ := nrm_pow_eq_nrm_pow_add_nrm x y
  have h₂ := (le_abs_self _).trans (abs_inner__abs_le_nrm_mul_nrm x y)
  rw [hx, hy] at h₁ h₂
  nlinarith [zero_le_nrm (x ⊞₂ y)]

end Cone

theorem le69 {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem aux12 {t u L K : ℝ} (ht : 10 ^ 6 ≤ t) (htu : t * u = 1) (hK : t ^ 7 ≤ K) (hK' : K ≤ t ^ 7 + 1)
    (hL : t ^ 20 / 2 ≤ L) : 0 < u ∧ u ≤ 1 ∧ 1 ≤ K * u ^ 7 ∧ 10 ^ 6 ≤ K ∧ 44 * K ≤ L * u ^ 3 ∧ 44 * K ≤ L * u := by
  have h18 : (1 : ℝ) ≤ t := by linarith
  have hu0 : 0 < u := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have h7 : t ≤ t ^ 7 := by simpa using pow_le_pow_right₀ h18 (show 1 ≤ 7 by norm_num)
  have h19 : t ≤ t ^ 10 := by simpa using pow_le_pow_right₀ h18 (show 1 ≤ 10 by norm_num)
  have hKu : 1 ≤ K * u ^ 7 := by
    have := mul_le_mul_of_nonneg_right hK (pow_nonneg hu0.le 7)
    rwa [← mul_pow, htu, one_pow] at this
  have h20 : 44 * K ≤ L * u ^ 3 := by
    have e : t ^ 20 * u ^ 3 = t ^ 7 * t ^ 10 := by
      rw [show t ^ 20 = t ^ 7 * t ^ 10 * t ^ 3 by ring, mul_assoc, ← mul_pow, htu, one_pow, mul_one]
    have := mul_le_mul_of_nonneg_right hL (pow_nonneg hu0.le 3)
    have h22 : 88 * t ^ 7 ≤ t ^ 7 * t ^ 10 / 2 := by nlinarith
    nlinarith
  have hu3 : u ^ 3 ≤ u := by nlinarith [pow_pos hu0 2]
  have h6 : 0 ≤ L := by nlinarith [pow_pos hu0 3]
  exact ⟨hu0, hu1, hKu, by linarith, h20, h20.trans (mul_le_mul_of_nonneg_left hu3 h6)⟩

theorem add_div_mul_pow {u L K ν D μ S h18 h19 h20 : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hK : 10 ^ 6 ≤ K)
    (hM3 : 44 * K ≤ L * u ^ 3) (hM : 44 * K ≤ L * u) (h8 : L * u / 2 ≤ ν) (h9 : ν ≤ L) (hD0 : 0 ≤ D)
    (hD : D ≤ 2 * (L * u) ^ 2) (hμ : ν - 3 * u ≤ μ) (hS : (2 + K / 2) * ν - (K + 2) * (6 * u) ≤ S)
    (hγ : μ * (S - D / (ν - 1)) ≤ h18) (hq : h18 - h19 ≤ h20 * (3 * u)) (h10 : h20 ≤ (2 + K / 2) * ν) :
    (2 + K / 2) * ν ^ 2 - D - L ^ 2 * u ^ 4 ≤ h19 := by
  set M := L * u with h22
  set δ := D / (ν - 1) with hδ
  have h11 : 2 ≤ ν := by nlinarith
  have h24 : ν * δ = D + δ := by
    rw [hδ]
    field_simp [show ν - 1 ≠ 0 by linarith]
    ring
  have h25 : 0 ≤ δ := div_nonneg hD0 (by linarith)
  have h26 : δ ≤ 8 * M := by
    rw [hδ, div_le_iff₀ (by linarith)]
    nlinarith
  set k := 2 + K / 2 with hk
  set B := k * ν - (K + 2) * (6 * u) - δ with hB
  have hB0 : 0 ≤ B := by
    have h1 : K * M / 4 ≤ k * ν := by nlinarith
    have h2 : (K + 2) * (6 * u) ≤ 18 * K := by nlinarith
    nlinarith
  have h27 : B ≤ k * ν := by nlinarith
  have hμ0 : 0 ≤ μ := by nlinarith
  have e1 : μ * B ≤ h18 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hμ0) hγ
  have e2 : (ν - 3 * u) * B ≤ μ * B := mul_le_mul_of_nonneg_right hμ hB0
  have h14 : 3 * u * B ≤ 3 * u * (k * ν) := mul_le_mul_of_nonneg_left h27 (by linarith)
  have h28 : h20 * (3 * u) ≤ k * ν * (3 * u) := mul_le_mul_of_nonneg_right h10 (by linarith)
  have h29 : (K + 2) * (6 * u) * ν ≤ (K + 2) * (6 * u) * L := mul_le_mul_of_nonneg_left h9 (by positivity)
  have h30 : 6 * u * k * ν ≤ 6 * u * k * L := mul_le_mul_of_nonneg_left h9 (by positivity)
  have h33 : 44 * K * M ≤ L * u ^ 3 * M := mul_le_mul_of_nonneg_right hM3 (by linarith)
  have h34 : L * u ^ 3 * M = L ^ 2 * u ^ 4 := by rw [h22]; ring
  have h35 : (K + 2) * (6 * u) * L + 8 * M + 6 * u * k * L ≤ 44 * K * M := by
    rw [hk, h22]
    nlinarith [mul_pos hu0 (show 0 < L by nlinarith)]
  have expand : (ν - 3 * u) * B = k * ν ^ 2 - (K + 2) * (6 * u) * ν - (D + δ) - 3 * u * B := by
    rw [← h24, hB]; ring
  nlinarith

theorem add_div_inv_mul {t u L K A B : ℝ} (ht : 0 < t) (hu : u = t⁻¹) (hKu : 1 ≤ K * u ^ 7) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hA : A ^ 2 ≤ 2 * (K / 2) * (2 * L ^ 2 * u ^ 4)) 
    (hB : B ^ 2 ≤ 2 * L ^ 2 * u ^ 2) :
    (2 + K / 2)⁻¹ * (A + B) ≤ 3 * L * (u ^ 5 / √t + u ^ 8) := by
  have hu0 : 0 < u := hu ▸ inv_pos.2 ht
  have hs : (u ^ 5 / √t) ^ 2 = u ^ 11 := by
    rw [div_pow, Real.sq_sqrt ht.le, div_eq_mul_inv, ← hu]; ring
  have hs0 : 0 ≤ u ^ 5 / √t := by positivity
  set W := K / 2 with hW
  have h18 : 1 / 2 ≤ W * u ^ 7 := by rw [hW]; linarith
  have h19 : 0 ≤ W := by positivity
  have hA' : A ≤ (2 + W) * (3 * L * (u ^ 5 / √t)) := by
    refine le69 (by positivity) (hA.trans ?_)
    rw [mul_pow, mul_pow, hs]
    have h1 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h2 : 2 * W * (2 * L ^ 2 * u ^ 4) ≤ 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) := by
      have := mul_le_mul_of_nonneg_left h18 (show 0 ≤ 9 * L ^ 2 * u ^ 4 * W by positivity)
      nlinarith [sq_nonneg L, pow_pos hu0 4]
    have h3 : 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) = W ^ 2 * (3 * L) ^ 2 * u ^ 11 := by ring
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (3 * L) ^ 2 * u ^ 11 by positivity)
    nlinarith
  have hB' : B ≤ (2 + W) * (3 * L * u ^ 8) := by
    refine le69 (by positivity) (hB.trans ?_)
    have h1 : 1 / 4 ≤ (W * u ^ 7) ^ 2 := by nlinarith
    have h2 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 9 * L ^ 2 * u ^ 2 by positivity)
    have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 9 * L ^ 2 * u ^ 16 by positivity)
    nlinarith [sq_nonneg L, pow_pos hu0 2]
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

theorem rescaleBy {p n j : ℕ} {t η l : ℝ} (hR : Holds p n t η l) (hj : j < n) :
    0 < t⁻¹ ∧ t⁻¹ ≤ 1 / 2 ∧ 1 ≤ (fn122 t : ℝ) * t⁻¹ ^ 7 ∧ 10 ^ 6 ≤ (fn122 t : ℝ) ∧
    44 * (fn122 t : ℝ) ≤ lo η l * t⁻¹ ^ 3 ∧ 44 * (fn122 t : ℝ) ≤ lo η l * t⁻¹ ∧ 0 ≤ lo η l ∧
    lo η l * t⁻¹ / 2 ≤ mulSqrtMulAddOne η l j ∧ mulSqrtMulAddOne η l j ≤ lo η l ∧ 0 ≤ mulUpperEndSub η l ∧
    mulUpperEndSub η l ≤ lo η l ^ 2 * logRatio η + lo η l ^ 2 * t⁻¹ ^ 4 ∧ mulUpperEndSub η l ≤ 2 * (lo η l * t⁻¹) ^ 2 ∧
    logRatio η ≤ t⁻¹ ^ 2 ∧ fn122 t + 2 ≤ p := by
  have window : NSImpImp2.zero2 η l := NSImpImp2.window hR.par.zeroLt6 hR.par.ltOneDiv (by linarith [hR.par.field51])
  have h15 : (0 : ℝ) < t := by linarith [hR.le24]
  have htu : t * t⁻¹ = 1 := mul_inv_cancel₀ h15.ne'
  have h18 : t ^ 7 ≤ (fn122 t : ℝ) := Nat.le_ceil _
  have h19 : (fn122 t : ℝ) ≤ t ^ 7 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h20 : t ^ 20 / 2 ≤ lo η l := le_trans (by linarith [hR.pow]) window.divLe
  obtain ⟨hu0, hu1, hKu, hK, hM3, hM⟩ := aux12 hR.le24 htu h18 h19 h20
  have hu2 : t⁻¹ ≤ 1 / 2 := by nlinarith [hR.le24]
  have hw0 : t⁻¹ ^ 2 / 2 ≤ logRatio η := by
    calc t⁻¹ ^ 2 / 2 = η / 2 := by rw [hR.width]
      _ ≤ logRatio η := window.divLeLogRatio
  have hw1 : logRatio η ≤ t⁻¹ ^ 2 := by
    calc logRatio η ≤ η := window.logRatio_le
      _ = t⁻¹ ^ 2 := hR.width
  have h6 : 0 ≤ lo η l := by nlinarith [pow_pos hu0 3]
  have h22 : t⁻¹ / 2 ≤ √((2 * j + 1) * logRatio η) := Real.le_sqrt_of_sq_le (by nlinarith [pow_pos hu0 2])
  have h24 : √((2 * j + 1) * logRatio η) ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have h25 : 2 * (j : ℝ) + 1 ≤ 2 * t := by linarith [hR.order]
    have := mul_le_mul h25 hw1 (by linarith) (by linarith)
    nlinarith
  have h8 : lo η l * t⁻¹ / 2 ≤ mulSqrtMulAddOne η l j := by
    have := mul_le_mul_of_nonneg_left h22 h6
    rw [mulSqrtMulAddOne]
    linarith
  have h9 : mulSqrtMulAddOne η l j ≤ lo η l := by
    have := mul_le_mul_of_nonneg_left h24 h6
    rw [mulSqrtMulAddOne]
    linarith
  have hD0 : 0 ≤ mulUpperEndSub η l := by
    have : 0 ≤ upperEnd η l - lo η l := by unfold upperEnd lo; nlinarith [hR.par.zeroLt6, hR.par.field51]
    exact mul_nonneg h6 this
  have h16 : mulUpperEndSub η l ≤ lo η l ^ 2 * logRatio η + lo η l ^ 2 * t⁻¹ ^ 4 := by
    have h₁ := mul_le_mul_of_nonneg_left window.len h6
    have h₂ : η * logRatio η ≤ t⁻¹ ^ 4 := by
      have e : η * logRatio η = t⁻¹ ^ 2 * logRatio η := congrArg (· * logRatio η) hR.width
      rw [e]
      nlinarith [pow_pos hu0 2]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (lo η l))
    rw [mulUpperEndSub]
    nlinarith
  have hD : mulUpperEndSub η l ≤ 2 * (lo η l * t⁻¹) ^ 2 := by
    have : lo η l ^ 2 * logRatio η ≤ lo η l ^ 2 * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hw1 (sq_nonneg _)
    have : lo η l ^ 2 * t⁻¹ ^ 4 ≤ lo η l ^ 2 * t⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hu0 2]) (sq_nonneg _)
    nlinarith
  have h17 : fn122 t + 2 ≤ p := by
    have h26 : t ^ 7 ≤ t ^ 20 := pow_le_pow_right₀ (by linarith [hR.le24]) (by norm_num)
    have h3 : (3 : ℝ) ≤ t ^ 7 := by linarith
    have : (fn122 t : ℝ) + 2 ≤ p := by linarith [hR.pow, hR.par.lp]
    exact_mod_cast this
  exact ⟨hu0, hu2, hKu, hK, hM3, hM, h6, h8, h9, hD0, h16, hD, hw1, h17⟩

end FactPrimeImpFactPrime17

open FactPrimeImpFactPrime17 in
theorem factPrime140 : FactPrimeImpFactPrime17 := by
  intro hT hH auxDegreeMulSub x2 x3 p _ _ field54 n j t η l S E₁ E₂ σ hR hF hj hE
  obtain ⟨hu0, hu2, hKu, hK, hM3, hM, h6, h8, h9, hD0, h16, hD, hw1, h17⟩ := rescaleBy hR hj
  have h15 : (0 : ℝ) < t := by linarith [hR.le24]
  have hu1 : t⁻¹ ≤ 1 := by linarith
  set ν := mulSqrtMulAddOne η l j with hν
  have h11 : 2 ≤ ν := by nlinarith
  set q := fn215 S.T j E₁ E₂ with hq
  have eq37 := (x2 S hR hj hE).1
  obtain ⟨γ, μ, hγ⟩ := hT hR h11 eq37
  have h18 : 3 / t = 3 * t⁻¹ := div_eq_mul_inv _ _
  have hμ : ν - 3 * t⁻¹ ≤ μ := by
    have := nrm_le_nrm_add_dist (q σ) (γ σ)
    rw [(eq37 σ).1, (hγ σ).1, dist_comm] at this
    linarith [(hγ σ).2.1]
  set a : Fin (fn122 t + 2) → S.W.M.F := fun v => fn71 v • q (fn144 _ v) with ha
  have h19 : ∀ v, (a v).average = 0 := fun v => by
    simp only [ha]
    rw [RFiltration.smul_average_eq_mul, (eq37 _).2.1, mul_zero]
  have arg18 : ∀ v : Fin (fn122 t + 2),
      (if (v : ℕ) < 2 then ν - 6 * t⁻¹ else ν / 2 - 6 * t⁻¹) ≤ μ - dist (a v) (γ (fn144 _ v)) := by
    intro v
    have h20 := hγ (fn144 _ v)
    have hqv := (eq37 (fn144 _ v)).1
    simp only [ha, fn71]
    split_ifs with fn94
    · rw [one_smul, dist_comm]
      linarith [h20.2.1]
    · have hh := hH (γ (fn144 _ v)) (q (fn144 _ v)) (3 / t) ν (by rw [dist_comm]; exact h20.2.1) (by linarith)
        (by rw [h20.1]; linarith)
      rw [hqv, h20.1] at hh
      have : (3 / t) ^ 2 / ν ≤ 6 * t⁻¹ := by
        rw [div_le_iff₀ (by linarith), h18]
        nlinarith
      linarith
  have hsum : (2 + (fn122 t : ℝ) / 2) * ν - ((fn122 t : ℝ) + 2) * (6 * t⁻¹) ≤
      ∑ v, (μ - dist (a v) (γ (fn144 _ v))) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun v _ => arg18 v)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have two := auxDegreeMulSub a (ν / 2) σ h17 fun v fn94 => by
    simp only [ha, fn71, show ¬ (v : ℕ) < 2 by omega, ite_false]
    rw [nrm_smul_eq_mul_nrm, (eq37 _).1]
    norm_num
    linarith
  have hV : a 0 ⊞₂ a 1 = q 0 ⊞₂ q (-1) := by simp [ha, fn71, fn144]
  rw [hV] at two
  set V := q 0 ⊞₂ q (-1) with x4
  obtain ⟨h22, h24⟩ := x3 S σ hR.par hF hj hE
  have h25 : nrm V ≤ 2 * ν := nrm_le_nrm_add_nrm _ _ (by linarith) (eq37 0).1 (eq37 (-1)).1
  obtain ⟨h, hh⟩ : ∃ h, h = eqGt5 p (fn144 (fn122 t + 2)) a σ := ⟨_, rfl⟩
  rw [← hh] at two
  rw [← hh]
  have h10 : nrm h ≤ (2 + (fn122 t : ℝ) / 2) * ν := by
    have := nrm_le_nrm_add_dist h V
    linarith
  have hIq : inner_ h (γ σ) - inner_ h (q σ) ≤ nrm h * (3 * t⁻¹) :=
    (inner__sub_inner__le_nrm_mul_dist h (γ σ) (q σ)).trans (mul_le_mul_of_nonneg_left (h18 ▸ (hγ σ).2.1) (zero_le_nrm h))
  have h26 := (hγ σ).2.2 a h19
  rw [← hh] at h26
  have hip := add_div_mul_pow hu0 hu1 hK hM3 hM h8 h9 hD0 hD hμ hsum h26 hIq h10
  obtain ⟨W, hW⟩ : ∃ W : ℝ≥0, W = (fn122 t : ℝ≥0) / 2 := ⟨_, rfl⟩
  have hWr : (W : ℝ) = (fn122 t : ℝ) / 2 := by rw [hW]; push_cast; ring
  have h27 : fn20 t = W + 2 := by rw [hW, fn20, add_comm]
  have hA := dist_smul_pow_le h (q σ) V W
  rw [(eq37 σ).1, h22, hWr] at hA
  have hA' : dist h (W • q σ ⊞₂ V) ^ 2 ≤ 2 * ((fn122 t : ℝ) / 2) * (2 * lo η l ^ 2 * t⁻¹ ^ 4) := by
    have e1 := mul_le_mul_of_nonneg_left hip (show 0 ≤ (fn122 t : ℝ) / 2 by positivity)
    have e2 : dist h V ^ 2 ≤ ((fn122 t : ℝ) / 2 * ν) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (by linarith) 2
    have h14 := mul_le_mul_of_nonneg_left h16 (show 0 ≤ (fn122 t : ℝ) / 2 by positivity)
    linarith
  have hB : dist V ((2 : ℝ≥0) • q σ) ^ 2 ≤ 2 * lo η l ^ 2 * t⁻¹ ^ 2 := by
    rw [h24]
    linarith [mul_le_mul_of_nonneg_left hw1 (sq_nonneg (lo η l))]
  have h28 : (0 : ℝ) < fn20 t := by rw [h27]; push_cast; positivity
  have h29 : ((fn20 t : ℝ≥0) : ℝ) = 2 + (fn122 t : ℝ) / 2 := by rw [h27]; push_cast; rw [hWr]; ring
  have hdist : dist h (fn20 t • q σ) ≤ dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ) := by
    rw [h27, ← smul_eq_add_smul5]
    refine (dist_triangle _ (W • q σ ⊞₂ V) _).trans (add_le_add le_rfl ?_)
    simpa using dist_dist2 (W • q σ) V (W • q σ) ((2 : ℝ≥0) • q σ)
  calc dist ((fn20 t)⁻¹ • h) (q σ) = ((fn20 t)⁻¹ : ℝ≥0) * dist h (fn20 t • q σ) := by
        conv_lhs => rw [← inv_smul_smul₀ (NNReal.coe_pos.1 h28).ne' (q σ)]
        rw [MetricCone.dist_smul_eq_mul_dist]
    _ ≤ ((fn20 t)⁻¹ : ℝ≥0) * (dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ)) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
    _ ≤ 3 * lo η l * (invPowDiv t + t⁻¹ ^ 8) := by
        rw [NNReal.coe_inv, h29, invPowDiv]
        exact add_div_inv_mul h15 rfl hKu (by positivity) h6 hA' hB

end Arithmetic2.E.Lifting
