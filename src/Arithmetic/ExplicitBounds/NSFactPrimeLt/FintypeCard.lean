import Arithmetic.ExplicitBounds.NSFactPrimeLt.FinEqTrueImpZero

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSFactPrimeLt

variable [Pred13]


private theorem mul_pow_le6 (k : ℕ) : 100 * k ^ 3 ≤ Pred13.sz k :=
    by have := Pred13.le24 k; omega

private theorem zero_lt_eqZero_and (k s j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    0 < NSAux11.eqZeroOneDivMul k s j ∧ 0 ≤ NSAux11.eqZeroOneDivMul k s (j - 1) ∧ NSAux11.eqZeroOneDivMul k s (j
        - 1) ≤ NSAux11.eqZeroOneDivMul k s j * (1 / (12 * (k : ℝ) ^ 4)) ∧
      0 ≤ NSAux11.eqZeroOneMul k s ∧ NSAux11.eqZeroOneMul k s ≤ NSAux11.eqZeroOneDivMul k s j * (1 / (12 *
          (k : ℝ) ^ 4)) / 20 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hq : 0 < 1 / (4 * NSAux11.powAddDefEqZeroEq k) := by
    unfold NSAux11.powAddDefEqZeroEq; apply one_div_pos.mpr; nlinarith
  have hr : NSAux11.oneDivMul2 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) :=
      by unfold NSAux11.oneDivMul2; ring
  have h12 : (0 : ℝ) < 12 * (k : ℝ) ^ 4 := mul_pos (by norm_num) (pow_pos hK0 4)
  have hr0 : 0 < 1 / (12 * (k : ℝ) ^ 4) := one_div_pos.mpr h12
  have hr1 : 1 / (12 * (k : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one h12]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
    linarith
  have hcj : NSAux11.eqZeroOneDivMul k s j = 1 / (4 * NSAux11.powAddDefEqZeroEq k) * (1 / (12 * (k : ℝ) ^ 4)) ^
      (s - j) := by
    unfold NSAux11.eqZeroOneDivMul; rw [if_neg (by omega), hr]
  have hc1 : NSAux11.eqZeroOneDivMul k s 1 = 1 / (4 * NSAux11.powAddDefEqZeroEq k) * (1 / (12 * (k : ℝ) ^ 4)) ^
      (s - 1) := by
    unfold NSAux11.eqZeroOneDivMul; rw [if_neg (by omega), hr]
  have hcpos : 0 < NSAux11.eqZeroOneDivMul k s j := by rw [hcj]; exact mul_pos hq (pow_pos hr0 _)
  have h14 : 0 < NSAux11.eqZeroOneDivMul k s 1 := by rw [hc1]; exact mul_pos hq (pow_pos hr0 _)
  have h15 : 0 ≤ NSAux11.eqZeroOneDivMul k s (j - 1) ∧ NSAux11.eqZeroOneDivMul k s (j - 1) ≤
      NSAux11.eqZeroOneDivMul k s j * (1 / (12 * (k : ℝ) ^ 4)) := by
    rcases Nat.lt_or_ge 1 j with h | h
    · have hc' : NSAux11.eqZeroOneDivMul k s (j - 1) = 1 / (4 * NSAux11.powAddDefEqZeroEq k) * (1 / (12 * (k :
        ℝ) ^ 4)) ^ (s - (j - 1)) := by
        unfold NSAux11.eqZeroOneDivMul; rw [if_neg (by omega), hr]
      have hsj : s - (j - 1) = s - j + 1 := by omega
      rw [hc', hsj, pow_succ, hcj]
      exact ⟨mul_nonneg hq.le (mul_nonneg (pow_nonneg hr0.le _) hr0.le), le_of_eq (by ring)⟩
    · have h0 : NSAux11.eqZeroOneDivMul k s (j - 1) = 0 := by
        have : j - 1 = 0 := by omega
        rw [this]; unfold NSAux11.eqZeroOneDivMul; simp
      rw [h0]
      exact ⟨le_refl 0, mul_nonneg hcpos.le hr0.le⟩
  have h6 : NSAux11.eqZeroOneMul k s = NSAux11.eqZeroOneDivMul k s 1 * (1 / (12 * (k : ℝ) ^ 4)) / 20 :=
      by
    unfold NSAux11.eqZeroOneMul; rw [← hr]; ring
  have h16 : NSAux11.eqZeroOneDivMul k s 1 ≤ NSAux11.eqZeroOneDivMul k s j := by
    rw [hc1, hcj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hq.le
  refine ⟨hcpos, h15.1, h15.2, ?_, ?_⟩
  · rw [h6]; exact div_nonneg (mul_nonneg h14.le hr0.le) (by norm_num)
  · rw [h6]
    have := mul_le_mul_of_nonneg_right h16 hr0.le
    linarith

private theorem mul_add_mul_le2 (K R w c e c1 fn55 mu ga h14 S : ℝ) (hK : 1 ≤ K) (hR : 100 * K ^ 3 ≤ R)
    (hw : 0 ≤ w)
    (hc : c = 12 * K ^ 4 * w) (he : e = 1 / (12 * K ^ 2)) (h15 : 0 ≤ c1) (hc1 : c1 ≤ w)
    (h16 : 0 ≤ fn55) (h6 : fn55 ≤ w / 20) (h8 : mu ≤ (1 + 2 * K) * fn55) (h17 : 0 ≤ ga)
    (hga : ga ≤ K ^ 2 / 4) (h9 : h14 ≤ ga + 2 * e + 1 / R)
    (hS : (c - 2 * c1 - 4 * fn55) * (ga + 1 / K - K ^ 2 * (1 / R)) - K * fn55 ≤ S) :
    c * h14 + mu + fn55 + c * e ≤ S := by
  subst hc he
  have hK0 : 0 < K := by linarith
  have h10 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have h11 : 0 < R := by linarith
  have h18 : 0 ≤ 1 / R := one_div_nonneg.mpr h11.le
  have hu1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hKu : K * (1 / K) = 1 := mul_one_div_cancel hK0.ne'
  have h12 : 12 * K ^ 2 * (1 / (12 * K ^ 2)) = 1 :=
    mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 2)).ne'
  have hF : 100 * K ^ 3 * (1 / R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR h18
    have h19 : R * (1 / R) = 1 := mul_one_div_cancel h11.ne'
    linarith
  have h20 : 0 ≤ K * w := mul_nonneg hK0.le hw
  have h22 : 0 ≤ K ^ 3 * w := mul_nonneg (pow_nonneg hK0.le 3) hw
  have indicMulIndic := mul_le_mul_of_nonneg_left hF h20
  have zModDefExistsFin := mul_le_mul_of_nonneg_left hF h22
  have h24 : K ^ 4 * w * (1 / K) = K ^ 3 * w := by linear_combination (K ^ 3 * w) * hKu
  have E2 : K ^ 4 * w * (1 / (12 * K ^ 2)) = K ^ 2 * w / 12 := by
    linear_combination (K ^ 2 * w / 12) * h12
  have h25 : c1 * (1 / K) ≤ c1 := mul_le_of_le_one_right h15 hu1
  have h26 : fn55 * (1 / K) ≤ fn55 := mul_le_of_le_one_right h16 hu1
  have h27 : 0 ≤ c1 * (K ^ 2 * (1 / R)) := mul_nonneg h15 (mul_nonneg (by positivity) h18)
  have h28 : 0 ≤ fn55 * (K ^ 2 * (1 / R)) := mul_nonneg h16 (mul_nonneg (by positivity) h18)
  have h29 : c1 * ga ≤ w * (K ^ 2 / 4) := mul_le_mul hc1 hga h17 hw
  have h30 : fn55 * ga ≤ w / 20 * (K ^ 2 / 4) := mul_le_mul h6 hga h17 (by linarith)
  have h33 : K * fn55 ≤ K * (w / 20) := mul_le_mul_of_nonneg_left h6 hK0.le
  have h34 : fn55 ≤ K * fn55 := le_mul_of_one_le_left h16 hK
  have h35 : 12 * K ^ 4 * w * h14 ≤ 12 * K ^ 4 * w * (ga + 2 * (1 / (12 * K ^ 2)) + 1 / R) :=
    mul_le_mul_of_nonneg_left h9 (mul_nonneg (by positivity) hw)
  have M0 : K ≤ K ^ 2 := by nlinarith
  have h36 : K ^ 2 ≤ K ^ 3 := by nlinarith
  have M2 : K ^ 2 * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right h36 hw
  have h37 : K * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right (M0.trans h36) hw
  have h38 : w ≤ K ^ 3 * w := le_mul_of_one_le_left hw h10
  linarith

private theorem sum_mem_mul_max {φ : Type} [Fintype φ] (A : Finset φ) (K c b θ : ℝ) (G : φ → ℕ)
    (d : φ → ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : b ≤ c) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K) :
    ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ c * K ^ 2 / 3 := by
  have hKc : 0 ≤ K * c := mul_nonneg hK hc
  have arg18 : ∀ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ 1 / 4 * (K * c) := by
    intro f
    have h14 : (0 : ℝ) ≤ G f := Nat.cast_nonneg _
    have hm : max 0 ((G f : ℝ) * b - 4 * θ) ≤ K * c := by
      apply max_le hKc
      have : (G f : ℝ) * b ≤ (G f : ℝ) * c := mul_le_mul_of_nonneg_left hb h14
      have : (G f : ℝ) * c ≤ K * c := mul_le_mul_of_nonneg_right (hG f) hc
      linarith
    exact mul_le_mul (hd f).2 hm (le_max_left _ _) (by norm_num)
  have x2 := mul_nonneg hK hKc
  calc ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ ∑ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun f _ _ => mul_nonneg (hd f).1 (le_max_left _ _))
    _ ≤ ∑ _f : φ, 1 / 4 * (K * c) := Finset.sum_le_sum (fun f _ => arg18 f)
    _ = (Fintype.card φ : ℝ) * (1 / 4 * (K * c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * (1 / 4 * (K * c)) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ c * K ^ 2 / 3 := by linarith

private theorem mul_add_one_div {φ : Type} [Fintype φ] (A : Finset φ) (K R a θ γ : ℝ) (G : φ → ℕ)
    (d : φ → ℝ)
    (hK : 0 ≤ K) (h11 : 0 < R) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K)
    (hA : ∀ f, f ∉ A → G f = 0 ∨ d f < 1 / R)
    (hsum : γ + 1 / K ≤ ∑ f, (G f : ℝ) * d f) :
    a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) := by
  classical
  have h14 : 0 ≤ K * (1 / R) := mul_nonneg hK (one_div_nonneg.mpr h11.le)
  have h15 : ∑ f ∈ A, d f ≤ K / 4 := by
    calc ∑ f ∈ A, d f ≤ ∑ f, d f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun f _ _ => (hd f).1)
      _ ≤ ∑ _f : φ, (1 / 4 : ℝ) := Finset.sum_le_sum (fun f _ => (hd f).2)
      _ = (Fintype.card φ : ℝ) * (1 / 4) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K / 4 := by linarith
  have hex : ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K ^ 2 * (1 / R) := by
    have arg18 : ∀ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K * (1 / R) := by
      intro f hf
      rw [Finset.mem_compl] at hf
      rcases hA f hf with h | h
      · rw [h, Nat.cast_zero, zero_mul]; exact h14
      · exact mul_le_mul (hG f) h.le (hd f).1 hK
    calc ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ ∑ _f ∈ Aᶜ, K * (1 / R) := Finset.sum_le_sum arg18
      _ ≤ ∑ _f : φ, K * (1 / R) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => h14)
      _ = (Fintype.card φ : ℝ) * (K * (1 / R)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (K * (1 / R)) := mul_le_mul_of_nonneg_right hcard h14
      _ = K ^ 2 * (1 / R) := by ring
  have hsplit : ∑ f ∈ A, (G f : ℝ) * d f + ∑ f ∈ Aᶜ, (G f : ℝ) * d f = ∑ f, (G f : ℝ) * d f :=
    Finset.sum_add_sum_compl A _
  have h16 : γ + 1 / K - K ^ 2 * (1 / R) ≤ ∑ f ∈ A, (G f : ℝ) * d f := by linarith
  have h17 : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) ≤ ∑ f ∈ A, d f * max 0
      ((G f : ℝ) * a - 4 * θ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd f).1)
  have h18 : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) =
      a * ∑ f ∈ A, (G f : ℝ) * d f - 4 * θ * ∑ f ∈ A, d f := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have h1 : a * (γ + 1 / K - K ^ 2 * (1 / R)) ≤ a * ∑ f ∈ A, (G f : ℝ) * d f :=
    mul_le_mul_of_nonneg_left h16 ha
  have h2 : 4 * θ * ∑ f ∈ A, d f ≤ 4 * θ * (K / 4) := mul_le_mul_of_nonneg_left h15 (by linarith)
  linarith

theorem fintypeCard : FintypeCardLe4 := by
  intro ι φ _ _ s k _hι hφ hk _hs g τ γ x2 hτ hj
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have h10 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hK
  have hK2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hR : 100 * (k : ℝ) ^ 3 ≤ (Pred13.sz k : ℝ) := by exact_mod_cast mul_pow_le6 k
  have h11 : (0 : ℝ) < Pred13.sz k := by linarith
  have h14 : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
  have heC : NSAux11.oneDivMul2 k = 1 / (12 * (k : ℝ) ^ 2) := rfl
  have he0 : 0 ≤ NSAux11.oneDivMul2 k := by rw [heC]; positivity
  have h15 : NSAux11.oneDivMul2 k ≤ 1 / 12 := by
    rw [heC]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have h16 : NSAux11.oneDivMul2 k / k ≤ 1 / 12 := le_trans (div_le_self he0 hK) h15
  have h17 : 0 ≤ NSAux11.oneDivMul2 k / k := div_nonneg he0 hK0.le
  have h18 : ∀ j, j < s → ∑ f, (g j f : ℝ) * x2 j f ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h := hj j hj'
    calc ∑ f, (g j f : ℝ) * x2 j f ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
          Finset.sum_le_sum (fun f _ => mul_le_mul (by exact_mod_cast (h.1 f).1) (h.1 f).2.2
            (h.1 f).2.1 hK0.le)
      _ = (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) := mul_le_mul_of_nonneg_right h14 (by positivity)
      _ = (k : ℝ) ^ 2 / 4 := by ring
  have h19 : ∀ j, j < s → γ j ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h1 := (hj j hj').2.2
    have h2 := h18 j hj'
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have h20 : ∀ l, ⌈(τ l + NSAux11.oneDivMul2 k / k) * (Pred13.sz k : ℝ)⌉₊ < Pred13.sz k := by
    intro l
    have hy0 : 0 ≤ (τ l + NSAux11.oneDivMul2 k / k) * (Pred13.sz k : ℝ) := mul_nonneg
        (by linarith [(hτ l).1]) h11.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (τ l + NSAux11.oneDivMul2 k / k) * (Pred13.sz k : ℝ) ≤ (1 / 4 + 1 / 12) * (Pred13.sz k :
        ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [(hτ l).2]) h11.le
    have h3 : (⌈(τ l + NSAux11.oneDivMul2 k / k) * (Pred13.sz k : ℝ)⌉₊ : ℝ) < Pred13.sz k :=
        by linarith
    exact_mod_cast h3
  have hgq : ∀ i : Fin s, ⌈(γ i + 2 * NSAux11.oneDivMul2 k) * (Pred13.sz k : ℝ)⌉₊ ≤ k * k * Pred13.sz
      k := by
    intro i
    have x3 := h19 i i.isLt
    have x4 := (hj i i.isLt).2.1
    have hy0 : 0 ≤ (γ i + 2 * NSAux11.oneDivMul2 k) * (Pred13.sz k : ℝ) := mul_nonneg
        (by linarith) h11.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (γ i + 2 * NSAux11.oneDivMul2 k) * (Pred13.sz k : ℝ) ≤ ((k : ℝ) ^ 2 / 4 + 1 / 6) *
        (Pred13.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) h11.le
    have h4 : (Pred13.sz k : ℝ) ≤ (k : ℝ) ^ 2 * (Pred13.sz k : ℝ) := le_mul_of_one_le_left h11.le hK2
    have h3 : (⌈(γ i + 2 * NSAux11.oneDivMul2 k) * (Pred13.sz k : ℝ)⌉₊ : ℝ) ≤ ((k * k * Pred13.sz k :
        ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h3
  refine ⟨(fun l => ⟨⌈(τ l + NSAux11.oneDivMul2 k / k) * (Pred13.sz k : ℝ)⌉₊, h20 l⟩,
      fun i => ⟨⌈(γ i + 2 * NSAux11.oneDivMul2 k) * (Pred13.sz k : ℝ)⌉₊, Nat.lt_succ_of_le (hgq i)⟩,
      fun i f => ⟨g i f, Nat.lt_succ_of_le ((hj i i.isLt).1 f).1⟩,
      fun i f => decide (1 ≤ g i f ∧ 1 / (Pred13.sz k : ℝ) ≤ x2 i f)), ?_, ?_, ?_⟩

  · unfold FinEqTrue
    refine ⟨?_, ?_, ?_⟩
    · intro i f h
      dsimp only at h ⊢
      simp only [decide_eq_true_eq] at h
      exact ⟨rfl, h.1⟩
    · intro l
      have hy0 : 0 ≤ (τ l + NSAux11.oneDivMul2 k / k) * (Pred13.sz k : ℝ) := mul_nonneg
          (by linarith [(hτ l).1]) h11.le
      have h1 := Nat.ceil_lt_add_one hy0
      have h0 := Nat.le_ceil ((τ l + NSAux11.oneDivMul2 k / k) * (Pred13.sz k : ℝ))
      have h3 : (τ l + NSAux11.oneDivMul2 k / k + 3 / (Pred13.sz k : ℝ)) * (Pred13.sz k : ℝ) = (τ l +
          NSAux11.oneDivMul2 k / k) *
          (Pred13.sz k : ℝ) + 3 := by
        rw [add_mul, div_mul_cancel₀ (3 : ℝ) h11.ne']
      unfold maxOneGe
      dsimp only
      push_cast
      constructor
      · rw [le_div_iff₀ h11]
        exact le_trans h0 (le_max_right _ _)
      · rw [div_le_iff₀ h11, h3]
        apply max_le <;> linarith
    · intro i
      unfold oneDivVariable
      dsimp only
      rw [le_div_iff₀ h11]
      exact Nat.le_ceil _
  · unfold FinEqTrueImpZero
    refine ⟨?_, ?_, ?_⟩
    · intro i f _
      exact ((hj i i.isLt).1 f).2.1
    · intro i
      unfold NSAux11.eqZeroMulAdd NSAux11.def5 NSAux11.mulEqZeroSub oneDivVariable
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, x5, x6, x7, x8⟩ := zero_lt_eqZero_and k s (↑i + 1) hk (by omega) (by omega)
      have h12 : 12 * (k : ℝ) ^ 4 * (1 / (12 * (k : ℝ) ^ 4)) = 1 :=
        mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 4)).ne'
      have hw : 0 ≤ NSAux11.eqZeroOneDivMul k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) :=
        mul_nonneg hcpos.le (one_div_nonneg.mpr (by positivity))
      have hwc : NSAux11.eqZeroOneDivMul k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) ≤ NSAux11.eqZeroOneDivMul k
          s (↑i + 1) * (1 / 12) := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
        linarith
      have h8 : NSAux11.oneAddMulSubMul k s (↑i + 1) ≤ (1 + 2 * (k : ℝ)) * NSAux11.eqZeroOneMul k s := by
        unfold NSAux11.oneAddMulSubMul
        have : ((s - (↑i + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - (↑i + 1) ≤ k)
        exact mul_le_mul_of_nonneg_right (by linarith) x7
      have h9 : (⌈(γ ↑i + 2 * NSAux11.oneDivMul2 k) * (Pred13.sz k : ℝ)⌉₊ : ℝ) / (Pred13.sz k : ℝ) ≤
          γ ↑i + 2 * NSAux11.oneDivMul2 k + 1 / (Pred13.sz k : ℝ) := by
        have h5 : (γ ↑i + 2 * NSAux11.oneDivMul2 k + 1 / (Pred13.sz k : ℝ)) * (Pred13.sz k : ℝ) =
            (γ ↑i + 2 * NSAux11.oneDivMul2 k) * (Pred13.sz k : ℝ) + 1 := by
          linear_combination one_div_mul_cancel h11.ne'
        rw [div_le_iff₀ h11, h5]
        exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hi.2.1]) h11.le)).le
      refine mul_add_mul_le2 (k : ℝ) (Pred13.sz k : ℝ) (NSAux11.eqZeroOneDivMul k s (↑i + 1) * (1 / (12 * (k : ℝ)
          ^ 4))) _ _
        (NSAux11.eqZeroOneDivMul k s (↑i + 1 - 1)) _ _ (γ ↑i) _ _ hK hR hw
        (by linear_combination (-NSAux11.eqZeroOneDivMul k s (↑i + 1)) * h12) heC x5 x6 x7 x8 h8 hi.2.1
        (h19 i i.isLt) h9 ?_
      refine mul_add_one_div _ (k : ℝ) (Pred13.sz k : ℝ) _ (NSAux11.eqZeroOneMul k s) (γ ↑i)
          (fun f => g ↑i f)
        (fun f => x2 ↑i f) hK0.le h11 (by linarith) x7 h14 (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩)
        (fun f => by exact_mod_cast (hi.1 f).1) (fun f hf => ?_) hi.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and,
        not_le] at hf
      by_cases hg : g ↑i f = 0
      · exact Or.inl hg
      · exact Or.inr (hf (by omega))
    · intro i
      unfold NSAux11.def5 NSAux11.mulEqZeroSub
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, x5, -, x7, -⟩ := zero_lt_eqZero_and k s (↑i + 1) hk (by omega) (by omega)
      have hb : NSAux11.eqZeroOneDivMul k s (↑i + 1) - 2 * NSAux11.eqZeroOneDivMul k s (↑i + 1 - 1) - 4 *
          NSAux11.eqZeroOneMul k s ≤ NSAux11.eqZeroOneDivMul k s (↑i + 1) :=
          by linarith
      exact sum_mem_mul_max _ (k : ℝ) (NSAux11.eqZeroOneDivMul k s (↑i + 1)) _ (NSAux11.eqZeroOneMul k s)
          (fun f => g ↑i f)
        (fun f => x2 ↑i f) hK0.le hcpos.le hb x7 h14
        (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩) (fun f => by exact_mod_cast (hi.1 f).1)
  · intro i f
    simp only [decide_eq_true_eq]

end ExplicitBounds2.NSFactPrimeLt
