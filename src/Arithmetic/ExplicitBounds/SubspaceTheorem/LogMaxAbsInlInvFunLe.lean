import Arithmetic.ExplicitBounds.SubspaceTheorem.AbsInlEq3

section
noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Arithmetic2 MvPolynomial NSSumMemAdd
section Field
variable {F : Type} [Field F] [NumberField F]

private theorem eval_absInl_eq_zero {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞
    F)) (arg47 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (eq62 : FinImpFinAddOne N q (kappa5 N t) → 𝓞 F)
    (y' : FinImpFinAddOne N q (kappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : FinImpFinAddOne N q (kappa5 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N)
    (hy' : ∀ g i b, (M : 𝓞 F) ^ kappa5 N t * ∑ j, B g.1 i j * y b j = eq62 g ^ (g.2 i : ℕ) * y' (g, i,
        b))
    (hA : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, eq62 g' ^ kappa9MulSumSubOne N q t g' = (M : 𝓞 F) ^ kappa15 N q t)
    (h₁ : (M₀ : 𝓞 F) * fn28 y j₁ = gg * a) (h₂ : (M₀ : 𝓞 F) * (fn28 y j₂ + (n2 : 𝓞 F) * fn28 y j₁) =
        gg * cc)
    (hb : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)) (x : FinSubOne2 N q d (kappa5 N t)) :
    eval (absInlEq5 B arg47 y ε θ eq62 y' A a cc gg s₀ t₀) (absInlKappa13KappaMul N q d t (𝓞 F) B arg47 M M₀ n2 j₁ j₂
        x) = 0 := by
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · simp [absInlKappa13KappaMul, absInlEq28, sumFinMulDefFin, absInlEq5]
  · simp [absInlKappa13KappaMul, absInlEq28, absInlEq5]
  · fin_cases k
    · simp [absInlKappa13KappaMul, absInlEq28, absInlEq5]
    · simp [absInlKappa13KappaMul, absInlEq28, absInlEq5]
  · simp only [absInlKappa13KappaMul, absInlEq28, sumFinMulDefFin, map_sub, map_mul, map_pow, map_sum, eval_C, eval_X,
      absInlEq5]
    exact sub_eq_zero.2 (hy' g i b)
  · fin_cases k
    · simp only [absInlKappa13KappaMul, absInlEq28, prodMemErasePowDef, Fin.zero_eta, Matrix.cons_val_zero, map_sub, map_mul,
        map_pow, map_sum,
        map_prod, eval_C, eval_X, absInlEq5]
      exact sub_eq_zero.2 hA
    · simp [absInlKappa13KappaMul, absInlEq28, absInlEq5, eval_subOne_eq_gt2, h₁]
    · simp [absInlKappa13KappaMul, absInlEq28, absInlEq5, eval_subOne_eq_gt2, h₂]
    · simp [absInlKappa13KappaMul, absInlEq28, absInlEq5, hb]

end Field

private theorem zero_le_one_div (N q d t : ℕ) :
    0 ≤ 1 / (2 * (kappa13 N q d t : ℝ)) ∧ 1 / (2 * (kappa13 N q d t : ℝ)) ≤ 1 ∧
      1 / (2 * (kappa13 N q d t : ℝ)) * kappa13 N q d t ≤ 1 := by
  rcases Nat.eq_zero_or_pos (kappa13 N q d t) with h | h
  · simp [h]
  · have he : (1 : ℝ) ≤ kappa13 N q d t := by exact_mod_cast h
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith

private theorem mul_kappa8_le_kappa11_2 {N q d t : ℕ} (hd : 1 ≤ d) : N * kappa8 N q ≤ kappa11 N q d t := by
  have h0 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have h1 : N ≤ 2 * d * N ^ 2 := by nlinarith
  calc N * kappa8 N q ≤ 2 * d * N ^ 2 * kappa8 N q := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ kappa11 N q d t := Nat.le_succ _

private theorem mul_pow_mul_kappa9_le_kappa11 (N q d t : ℕ) : 2 * d * N ^ 2 * kappa9 N q t ≤ kappa11 N q d t :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_succ _)

private theorem mul_le_kappa11 {N q d t : ℕ} : 2 * d * N ≤ kappa11 N q d t := by
  have hs : 1 ≤ kappa9 N q t + kappa8 N q := by unfold kappa8; omega
  have h1 : N ≤ N ^ 2 * (kappa9 N q t + kappa8 N q) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  calc 2 * d * N ≤ 2 * d * (N ^ 2 * (kappa9 N q t + kappa8 N q)) := Nat.mul_le_mul_left _ h1
    _ = 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) := by ring
    _ ≤ kappa11 N q d t := Nat.le_succ _

private theorem mul_add_le_kappa21 {N q d t : ℕ} (hN : 1 ≤ N) : 8 * d * N + 8 ≤ kappa21 N q d t := by
  have hA : 2 * d * N ≤ kappa11 N q d t := mul_le_kappa11
  unfold kappa21
  nlinarith [Nat.zero_le (kappa11 N q d t * kappa13 N q d t),
    Nat.zero_le (kappa15 N q t * kappa20 N q t * (8 * d * N + 8))]

private theorem kappaMul_le_kappa15 {N q t : ℕ} (g : FinImpFinAddOne N q (kappa5 N t)) : kappa9MulSumSubOne N q t g ≤ kappa15 N
    q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * kappa5 N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, kappa5 N t := Finset.sum_le_sum fun i _ =>
           Nat.lt_succ_iff.1 (g.2 i).2
      _ = N * kappa5 N t := by simp
  unfold kappa9MulSumSubOne kappa15
  calc kappa9 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - kappa8 N q ≤ kappa9 N q t * ((∑ i, (g.2 i : ℕ)) -
         1) := Nat.sub_le _ _
    _ ≤ kappa9 N q t * (N * kappa5 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) hs)
    _ = kappa9 N q t * N * kappa5 N t := by ring

private theorem mul_add_kappa6_add {N q t : ℕ} (hN : 1 ≤ N) : N * N + kappa6 N q + N * kappa5 N t ≤ kappa15 N
    q t := by
  have hs : kappa6 N q + 4 ≤ kappa8 N q := by unfold kappa8; omega
  have hr : 0 < kappa5 N t := pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hN)
      (Nat.succ_pos N))
    (Nat.succ_pos t)) 2
  have hs1 : 0 < kappa8 N q := by omega
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have e1 : N * N ≤ N * N * (kappa8 N q * kappa5 N t) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hr)
  have e2 : kappa6 N q ≤ N * N * (kappa8 N q * kappa5 N t) :=
    le_trans (by omega : kappa6 N q ≤ kappa8 N q) (le_trans (Nat.le_mul_of_pos_right _ hr)
      (Nat.le_mul_of_pos_left _ hNN))
  have h19 : N * kappa5 N t ≤ N * N * (kappa8 N q * kappa5 N t) :=
    calc N * kappa5 N t ≤ N * kappa5 N t * (N * kappa8 N q) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hN
           hs1)
      _ = N * N * (kappa8 N q * kappa5 N t) := by ring
  unfold kappa15 kappa9
  calc N * N + kappa6 N q + N * kappa5 N t ≤ 3 * (N * N * (kappa8 N q * kappa5 N t)) := by omega
    _ ≤ (16 * (t + 1)) * (N * N * (kappa8 N q * kappa5 N t)) := Nat.mul_le_mul_right _        (by omega)
    _ = 16 * N * kappa8 N q * (t + 1) * N * kappa5 N t := by ring

private theorem one_add_mul_add_kappa13_add_one (h6 cN arg53 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {N q d t u : ℕ} (hN : 1 ≤
    N) {L hh x₀ x₁ : ℝ}
    (h8 : 1 ≤ hh) (hL : L ≤ hh - 1) (h₀ : x₀ ≤ cN N q d t u * hh) (h₁ : x₁ ≤ arg53 N q d t u * hh) :
    1 + (N : ℝ) * N + ((kappa13 N q d t + 1 : ℕ) : ℝ) * d + (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * kappa5
        N t) + L +
      ((kappa5 N t + kappa15 N q t : ℕ) : ℝ) * x₀ + x₁ ≤ kappa23 h6 cN arg53 N q d t u * hh := by
  have hg := mul_add_kappa6_add (q := q) (t := t) hN
  have n3 : N * N + (kappa13 N q d t + 1) * d + kappa6 N q + N * kappa5 N t + 1 +
      (kappa5 N t + kappa15 N q t) * cN N q d t u + arg53 N q d t u ≤ kappa23 h6 cN arg53 N q d t u := by
    unfold kappa23
    nlinarith [Nat.zero_le (kappa13 N q d t * d * cN N q d t u), Nat.zero_le (d * cN N q d t u),
      Nat.zero_le ((kappa15 N q t + kappa5 N t + kappa13 N q d t * d + d) * arg53 N q d t u),
      Nat.zero_le ((kappa15 N q t + kappa5 N t + kappa13 N q d t * d + d + 4) * h6 N q d t u)]
  have h19 : ((N * N + (kappa13 N q d t + 1) * d + kappa6 N q + N * kappa5 N t + 1 +
      (kappa5 N t + kappa15 N q t) * cN N q d t u + arg53 N q d t u : ℕ) : ℝ) ≤ kappa23 h6 cN arg53 N q d t u
          := by
    exact_mod_cast n3
  push_cast at h19 ⊢
  have hC : (0 : ℝ) ≤ (N : ℝ) * N + ((kappa13 N q d t : ℝ) + 1) * d + kappa6 N q + N * kappa5 N t := by
      positivity
  have x2 := le_mul_of_one_le_right hC h8
  have x3 := mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (kappa5 N t : ℝ) + kappa15 N q t)
  have x4 := mul_le_mul_of_nonneg_right h19 (by linarith : (0 : ℝ) ≤ hh)
  nlinarith

private theorem factorial_le_exp_mul (N : ℕ) : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
    _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm

private theorem absInl_le_mul_pow2 {N q d t : ℕ} (hN : 2 ≤ N) (h9 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    {h19 : ℝ} (h20 : (N : ℝ) ≤ h19) (h22 : (kappa11 N q d t : ℝ) ≤ h19) (heR : (kappa13 N q d t : ℝ) ≤ h19)
    (h24 : (kappa21 N q d t : ℝ) ≤ h19) (h25 : 10 ≤ h19) (l : FinSubOne3 N q d (kappa5 N t)) :
    absInlEq15 N q d t c' h' l ≤ 5 * h19 ^ 2 := by
  have h10 : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ kappa13 N q d t := Nat.cast_nonneg _
  obtain ⟨t0, t1, t2⟩ := zero_le_one_div N q d t
  have h11 : (1 : ℝ) ≤ d := by exact_mod_cast h9
  have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h14 : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
  have h15 : (kappa11 N q d t : ℝ) * kappa13 N q d t ≤ h19 ^ 2 := by
    rw [sq]; exact mul_le_mul h22 heR he0 (by linarith)
  have h26 : h19 ≤ h19 ^ 2 := by nlinarith
  have hcc : (1 + 1 / (4 * (d : ℝ))) * h' ≤ 2 * N := by nlinarith
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show (2 : ℝ) ≤ _
    nlinarith
  · show 2 * (kappa11 N q d t : ℝ) + 1 / (2 * kappa13 N q d t) ≤ _
    nlinarith
  · show 2 * (kappa11 N q d t : ℝ) + c' ρ i + 1 / (2 * kappa13 N q d t) ≤ _
    nlinarith [(hc ρ i).2]
  · show 3 * (kappa11 N q d t : ℝ) - (kappa9 N q t * ∑ i, c' ρ i + N * kappa8 N q) + 1 / (2 * kappa13 N q d
      t) ≤ _
    have hs : -((N : ℝ) * (2 * d * N)) ≤ ∑ i, c' ρ i := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hc ρ i).1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hl : (0 : ℝ) ≤ kappa9 N q t := Nat.cast_nonneg _
    have h27 : ((2 * d * N ^ 2 * kappa9 N q t : ℕ) : ℝ) ≤ kappa11 N q d t := by
        exact_mod_cast mul_pow_mul_kappa9_le_kappa11 N q d t
    push_cast at h27
    have x2 := mul_le_mul_of_nonneg_left hs hl
    have h28 : (0 : ℝ) ≤ (N : ℝ) * kappa8 N q := by positivity
    nlinarith
  · show (kappa21 N q d t : ℝ) ≤ _
    nlinarith
  · show (kappa21 N q d t : ℝ) ≤ _
    nlinarith
  · show (kappa21 N q d t : ℝ) ≤ _
    nlinarith
  · fin_cases k
    · show 2 * (kappa11 N q d t : ℝ) ≤ _
      nlinarith
    · show (2 * (kappa11 N q d t : ℝ) + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t ≤ _
      nlinarith
    · show (kappa21 N q d t : ℝ) ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (N : ℝ) ≤ _
      nlinarith
    · show (kappa21 N q d t : ℝ) ≤ _
      nlinarith
    · show (kappa21 N q d t : ℝ) ≤ _
      nlinarith

private theorem absInl_le_kappa22 {N q d t u : ℕ} (hN : 2 ≤ N) (h9 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    (l : FinSubOne3 N q d (kappa5 N t)) : absInlEq15 N q d t c' h' l ≤ kappa22 N q d t u := by
  obtain ⟨hNB, -, -, hAB, heB, hwB, h16⟩ := le_addKappa_and_le N q d t u
  have h19 : 5 * addKappa10Add N q d t u ^ 2 ≤ 20 * addKappa10Add N q d t u ^ 4 := by
    have : addKappa10Add N q d t u ^ 2 ≤ addKappa10Add N q d t u ^ 4 := Nat.pow_le_pow_right (by omega) (by
        norm_num)
    omega
  have h17 : 5 * (addKappa10Add N q d t u : ℝ) ^ 2 ≤ kappa22 N q d t u := by
    exact_mod_cast h19.trans (mul_addKappa_pow_le N q d t u)
  exact (absInl_le_mul_pow2 hN h9 hc h0 hle (by exact_mod_cast hNB) (by exact_mod_cast hAB) (by
      exact_mod_cast heB)
    (by exact_mod_cast hwB) (by exact_mod_cast h16) l).trans h17

private theorem mul_add_one_add_mul_add_mul {N q d A e B : ℕ} (hN : N ≤ B) (hq : q ≤ B) (hd : d ≤ B) (hA : A ≤
    B) (he : e ≤ B)
    (h16 : 10 ≤ B) : d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N +
        N) ≤ 20 * B ^ 4 := by
  have hB1 : 1 ≤ B := by omega
  have hb2 : B ≤ B * B := Nat.le_mul_of_pos_right _ hB1
  have h19 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB1
  have h20 : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ hB1
  calc d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N)
      ≤ B * (2 * B * B + 1 + 2 * B) + 3 * B * B + 2 + B * B * (B * B + B) := by gcongr
    _ ≤ 20 * B ^ 4 := by nlinarith

private theorem mul_kappa11_mul_kappa13 (N q d t u : ℕ) :
    d * (2 * kappa11 N q d t * kappa13 N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 + q * d * (N * N +
        N) ≤
      kappa22 N q d t u := by
  obtain ⟨hN, hq, hd, hA, he, -, h16⟩ := le_addKappa_and_le N q d t u
  exact (mul_add_one_add_mul_add_mul hN hq hd hA he h16).trans (mul_addKappa_pow_le N q d t u)

section Field
variable {F : Type} [Field F] [NumberField F]

private theorem logMax_mul_prod_pow_le {N q d t : ℕ} (hN : 1 ≤ N) {J : ℝ} (tendstoAtTop : 0 ≤ J) {ψ : 𝓞 F} {eq62 : FinImpFinAddOne N
    q (kappa5 N t) → 𝓞 F}
    (hψ : NSFactPrimeField.logMaxOne ψ ≤ ((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t) * J)
    (hu : ∀ g, NSFactPrimeField.logMaxOne (eq62 g) ≤ (8 * d * N + 8) * J) :
    NSFactPrimeField.logMaxOne (ψ * ∏ g, eq62 g ^ kappa9MulSumSubOne N q t g) ≤ (kappa21 N q d t : ℝ) * J := by
  have hsum : ∑ g, NSFactPrimeField.logMaxOne (eq62 g ^ kappa9MulSumSubOne N q t g) ≤
      (kappa20 N q t : ℝ) * kappa15 N q t * ((8 * d * N + 8) * J) := by
    calc ∑ g, NSFactPrimeField.logMaxOne (eq62 g ^ kappa9MulSumSubOne N q t g)
        ≤ ∑ _g : FinImpFinAddOne N q (kappa5 N t), (kappa15 N q t : ℝ) * ((8 * d * N + 8) * J) :=
          Finset.sum_le_sum fun g _ => (logMax_pow_le_mul_logMax _ _).trans (mul_le_mul (by
              exact_mod_cast kappaMul_le_kappa15 g)
            (hu g) (zero_le_logMax3 _) (Nat.cast_nonneg _))
      _ = (kappa20 N q t : ℝ) * kappa15 N q t * ((8 * d * N + 8) * J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [FinImpFinAddOne, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, kappa20]
          push_cast
          ring
  have hle := (logMax_mul_le_logMax_add_logMax ψ _).trans (add_le_add hψ ((logMax_prod_mem_le_sum_mem_logMax _ _).trans hsum))
  obtain ⟨-, -, t2⟩ := zero_le_one_div N q d t
  have hw : ((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t : ℝ) +
      (kappa20 N q t : ℝ) * kappa15 N q t * (8 * d * N + 8) ≤ kappa21 N q d t := by
    unfold kappa21
    push_cast
    have h10 : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ kappa13 N q d t := Nat.cast_nonneg _
    have h15 : (0 : ℝ) ≤ kappa11 N q d t * kappa13 N q d t := mul_nonneg h10 he0
    have h18 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  calc NSFactPrimeField.logMaxOne (ψ * ∏ g, eq62 g ^ kappa9MulSumSubOne N q t g)
      ≤ ((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t) * J +
        (kappa20 N q t : ℝ) * kappa15 N q t * ((8 * d * N + 8) * J) := hle
    _ = (((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t : ℝ) +
        (kappa20 N q t : ℝ) * kappa15 N q t * (8 * d * N + 8)) * J := by ring
    _ ≤ (kappa21 N q d t : ℝ) * J := mul_le_mul_of_nonneg_right hw tendstoAtTop

private theorem logMax_absInl_invFun_le {N q d t u : ℕ} (hN : 2 ≤ N) (h9 : 1 ≤ d)
    {B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)} {f3 : InfinitePlace F → Fin q} {y : Fin (N - 1) →
        Fin N → 𝓞 F}
    {c : InfinitePlace F → Fin N → ℝ} {J : ℝ} {num : InfinitePlace F → Fin d} {ε : Fin d → 𝓞 F} {θ
        : 𝓞 F}
    (tendstoAtTop : 0 ≤ J) (hI : InjInjectiveNum N q d t B f3 y c J num ε θ)
    {T : Finset (FinitePlace F)} {a : FinitePlace F → Fin N → ℕ} {o : ℝ} {eq62 : FinImpFinAddOne N q (kappa5 N
        t) → 𝓞 F}
    {y' : FinImpFinAddOne N q (kappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F} {A : FinImpFinAddOne N q (kappa5 N t) → 𝓞 F} {M
        : ℤ}
    (hF : NeZeroLogPlusLeNe N q d t B T a y o J eq62 y' A M)
    {o' : ℝ} {j₁ j₂ : Fin N} {n2 : ℕ} {M₀ : ℤ} {a' cc gg s₀ t₀ : 𝓞 F} {h' : ℝ}
    (hP : NeLeNeZeroLogPlus N q d t u y o' J j₁ j₂ n2 M₀ a' cc gg s₀ t₀ h') (l : FinSubOne3 N q d (kappa5 N t)) :
    NSFactPrimeField.logMaxOne (absInlEq5 B (invFunDefInfinitePlaceImpFin num f3) y ε θ eq62 y' A a' cc gg s₀ t₀ l) ≤
      absInlEq15 N q d t (memRangeInvFun num c) h' l * J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h19 : ((8 * d * N + 8 : ℕ) : ℝ) ≤ kappa21 N q d t := by
      exact_mod_cast mul_add_le_kappa21 (q := q) (t := t) (by omega)
  push_cast at h19
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show NSFactPrimeField.logMaxOne (y b i) ≤ 2 * J
    have h20 : 1 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hI.logMaxLeOneAddOne2 b i]
  · exact hI.logMaxLeMulKappa11Add ρ
  · show NSFactPrimeField.logMaxOne (ε ρ * ∑ j, B (invFunDefInfinitePlaceImpFin num f3 ρ) i j * y b j) ≤
      (2 * kappa11 N q d t + memRangeInvFun num c ρ i + 1 / (2 * kappa13 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      rw [invFun_eq2 hI.inj, memRange_eq hI.inj]
      exact hI.logMaxNumMulSumMul w i b
    · rw [hI.zero ρ hρ, zero_mul, logMax_zero_eq_zero, memRange_eq_zero c hρ, add_zero]
      exact mul_nonneg (by positivity) tendstoAtTop
  · show NSFactPrimeField.logMaxOne (ε ρ * θ) ≤
      (3 * kappa11 N q d t - (kappa9 N q t * ∑ i, memRangeInvFun num c ρ i + N * kappa8 N q) + 1 / (2 * kappa13 N q d
          t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      simp only [memRange_eq hI.inj]
      exact hI.logMaxNumMulLeMul w
    · rw [hI.zero ρ hρ, zero_mul, logMax_zero_eq_zero]
      simp only [memRange_eq_zero c hρ, Finset.sum_const_zero, mul_zero, zero_add]
      have hA : ((N * kappa8 N q : ℕ) : ℝ) ≤ kappa11 N q d t := by
          exact_mod_cast mul_kappa8_le_kappa11_2 (t := t) h9
      push_cast at hA
      have t0 := (zero_le_one_div N q d t).1
      have h10 : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) tendstoAtTop
  · show NSFactPrimeField.logMaxOne (eq62 g) ≤ (kappa21 N q d t : ℝ) * J
    exact (hF.logMaxLeMulAddMul g).trans (mul_le_mul_of_nonneg_right h19 tendstoAtTop)
  · exact hF.logMaxLeMul2 x
  · exact hF.logMaxLeMul5 g
  · fin_cases k
    · exact hI.logMaxLeMulKappa11Mul
    · exact hI.logMaxSumPowMul
    · exact logMax_mul_prod_pow_le (by omega) tendstoAtTop hI.logMaxSumPowMul hF.logMaxLeMulAddMul
    · exact hP.logMaxLeOneAddOne3
    · exact hP.logMaxLeOneAddOne
    · exact hP.logMaxLeMul
    · exact hP.logMaxLeMul3
    · exact hP.logMaxLeMul4

private theorem logMax_det_le_mul_add {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) :
    NSFactPrimeField.logMaxOne (B f).det ≤ (N : ℝ) * N + N * Real.log (maxOneISup B) := by
  have h19 : 0 < maxOneISup B := lt_of_lt_of_le one_pos (one_le_maxOne B)
  have h20 : 0 ≤ Real.log (maxOneISup B) := Real.log_nonneg (one_le_maxOne B)
  refine logMax_le5 _ (by positivity) ?_
  have h := NSSumMemAdd.det_le_card_factorial_mul_pow_card (B f) (fun i j => le_maxOne2 B f i j)
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  rw [Real.exp_add, Real.exp_nat_mul (Real.log (maxOneISup B)) N, Real.exp_log h19]
  exact mul_le_mul_of_nonneg_right (factorial_le_exp_mul N) (pow_nonneg h19.le _)

end Field

theorem impLe9 : ImpLeImpImp5 := by
  intro h6 cN arg53 frobLimit eqPtPointOfDef x3 x4 x5 x6 N q d t u hN F _ _ hd B x7 T f3 x8 y hli c a
      J hc1 x9
    x10 x11 x12 x13 hinf hfin hvol tendstoAtTop ξ hξ x14 x15
  have h9 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (maxOneISup B) := Real.log_nonneg (one_le_maxOne B)
  have h8 : 1 ≤ oneAddLog B := by unfold oneAddLog; linarith
  have h19 : Real.log (maxOneISup B) ≤ oneAddLog B - 1 := by unfold oneAddLog; linarith
  have hY : h6 N q d t u + cN N q d t u + arg53 N q d t u + 1 ≤ kappa23 h6 cN arg53 N q d t u := by
    unfold kappa23; exact Nat.le_mul_of_pos_left _ (by positivity)
  have h20 : 4 ≤ kappa23 h6 cN arg53 N q d t u := by
    unfold kappa23
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ kappa23 h6 cN arg53 N q d t u → (k : ℝ) * oneAddLog B ≤ J := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) tendstoAtTop
  have h22 : 4 ≤ J := by
    have h24 : (4 : ℝ) ≤ kappa23 h6 cN arg53 N q d t u := by exact_mod_cast h20
    nlinarith
  have h25 : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := frobLimit N q d t u hN F hd B x7 f3 y hli c J hc1 x9 hinf (hcF _ (by
      omega))
  obtain ⟨eq62, y', A, M, hF⟩ :=
    eqPtPointOfDef N q d t u hN F hd B x7 T x8 y hli a J x10 x11 x12 x13 hfin hI.logMaxLeOneAddOne2 (hcF _ (by
        omega))
  obtain ⟨j₁, j₂, n2, M₀, a', cc, gg, s₀, t₀, h', hP⟩ :=
    x3 N q d t u hN F hd B y hli J hI.logMaxLeOneAddOne2 (hcF _ (by omega)) ξ hξ x14 x15
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h26 : 0 < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have h27 : 0 ≤ h' := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos h26.le hneg.le
    linarith [hP.h_pos]
  have h28 : Arithmetic2.logPlus M ≤ J := hF.logPlusLe2.trans (hcF _ (by omega))
  have h29 : Arithmetic2.logPlus M₀ ≤ J := hP.logPlusLe.trans (hcF _ (by omega))
  have hsize := logMax_absInl_invFun_le hN h9 h25 hI hF hP
  refine ⟨absInlEq5 B (invFunDefInfinitePlaceImpFin num f3) y ε θ eq62 y' A a' cc gg s₀ t₀, invFunDefInfinitePlaceImpFin num f3,
      M, M₀, n2, j₁, j₂,
    memRangeInvFun num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      fn222 := sub_mul_le_memRange_and_memRange_le num hc1 x9
      hb := h27
      le25 := hP.le25
      ne6 := hP.ne6
      field20 := ?_
      ne := ?_
      small := ?_ }
  · exact eval_absInl_eq_zero B (invFunDefInfinitePlaceImpFin num f3) y ε θ eq62 y' A a' cc gg s₀ t₀ M M₀ n2 j₁ j₂
      hF.powMulSumMul hF.sumMulProdMemErase
      hP.mulEqMul2 hP.mulAddMulEqMul hP.mulAddMulEq
  · intro x m
    refine logMax_le5 _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (coeff_le_sumMem3 _ m).trans ((sumMem_absInl_le_mul hN B (invFunDefInfinitePlaceImpFin num f3) M M₀ n2
        hP.le25 j₁ j₂ x).trans
      ((mul_factorialMul_le_exp_one_add_mul (by omega) B M M₀).trans (Real.exp_le_exp.2
        (one_add_mul_add_kappa13_add_one h6 cN arg53 (by omega) h8 h19 hF.logPlusLe2 hP.logPlusLe))))
  · exact absInl_le_kappa22 hN h9 (sub_mul_le_memRange_and_memRange_le num hc1 x9) h27 hP.h_le
  · have h17 : ∀ n : ℕ, n ≤ kappa22 N q d t u → (n : ℝ) * J ≤ kappa22 N q d t u * J := fun n hn =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h25
    obtain ⟨hNB, -, x16, -, -, hwB, h16⟩ := le_addKappa_and_le N q d t u
    have h30 : d * kappa21 N q d t ≤ kappa22 N q d t u := by
      have := mul_addKappa_pow_le N q d t u
      have h2 : d * kappa21 N q d t ≤ addKappa10Add N q d t u * addKappa10Add N q d t u := Nat.mul_le_mul x16 hwB
      have h3 : addKappa10Add N q d t u * addKappa10Add N q d t u ≤ addKappa10Add N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have h33 : 2 * d * N ≤ kappa22 N q d t u := by
      have := mul_addKappa_pow_le N q d t u
      have h2 : d * N ≤ addKappa10Add N q d t u * addKappa10Add N q d t u := Nat.mul_le_mul x16 hNB
      have h3 : addKappa10Add N q d t u * addKappa10Add N q d t u ≤ addKappa10Add N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : absInlEq5 B (invFunDefInfinitePlaceImpFin num f3) y ε θ eq62 y' A a' cc gg s₀ t₀ (absZeroEq18 0) =
          (∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, eq62 g ^ kappa9MulSumSubOne N q t g := rfl
      rw [hz]
      have hφ : NSFactPrimeField.logMaxOne ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, eq62 g ^ kappa9MulSumSubOne N q t g) ≤ (kappa21 N q d t
          : ℝ) * J :=
        hsize (FinSubOne3.eq12)
      have h34 : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) ≠ 0 := Algebra.norm_ne_zero_iff.2
          hI.sumPowMulNe
      have hu0 : ∀ g, Algebra.norm ℤ (eq62 g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.neZero g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, eq62 g ^ kappa9MulSumSubOne N q t g) :
          ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (eq62 g) : ℤ) : ℝ) ^ kappa9MulSumSubOne N q t g := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) : ℝ)| +
          ∑ g, (kappa9MulSumSubOne N q t g : ℝ) * Real.log |(Algebra.norm ℤ (eq62 g) : ℝ)| ≤
          Arithmetic2.logPlus (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, eq62 g ^ kappa9MulSumSubOne N q t
              g)) := by
        refine le_trans (le_of_eq ?_) (log_abs_le_logPlus _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast h34)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, x4 N q d t u _ _ _ _ _ J hN h9 (by linarith) hvol hI.mulKappa11MulAdd hF.mul2 hsum⟩
      calc Arithmetic2.logPlus (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, eq62 g ^ kappa9MulSumSubOne N q t g))
          ≤ d * NSFactPrimeField.logMaxOne ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, eq62 g ^ kappa9MulSumSubOne N q t g) := (x6 d F
              hd _).1
        _ ≤ d * ((kappa21 N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * kappa21 N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h17 _ h30
    | succ j =>
      have hz : absInlEq5 B (invFunDefInfinitePlaceImpFin num f3) y ε θ eq62 y' A a' cc gg s₀ t₀ (absZeroEq18 (j +
          1)) = cc := rfl
      rw [hz]
      have h35 : Algebra.norm ℤ cc ≠ 0 := Algebra.norm_ne_zero_iff.2 hP.neZero2
      refine ⟨?_, x5 N q d t u h' _ J hN h9 (by linarith) hP.h_pos hP.h_le
        (hP.norm.trans (log_abs_le_logPlus _)) (j + 1) (by omega) hj⟩
      have h11 : (1 : ℝ) ≤ d := by exact_mod_cast h9
      have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hcc : (1 + 1 / (4 * (d : ℝ))) * h' * J ≤ 2 * N * J :=
        mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) h25
      calc Arithmetic2.logPlus (Algebra.norm ℤ cc) ≤ d * NSFactPrimeField.logMaxOne cc := (x6 d F hd _).1
        _ ≤ d * (2 * N * J) := mul_le_mul_of_nonneg_left (hP.logMaxLeOneAddOne.trans hcc) (Nat.cast_nonneg _)
        _ = ((2 * d * N : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h17 _ h33
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ cc * M
      * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.neZero7)
        hP.neZero5) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.sumPowMulNe
    · exact Algebra.norm_ne_zero_iff.2 hP.neZero6
    · exact Algebra.norm_ne_zero_iff.2 hP.neZero2
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (x7 f)
  · show Arithmetic2.logPlus (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm
      ℤ cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det) ≤ kappa22 N q d t u * J
    have h1 := NSSumMemAdd.logPlus_mul_le_logPlus_add_logPlus (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ
        gg *
      Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := NSSumMemAdd.logPlus_mul_le_logPlus_add_logPlus (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ
        gg *
      Algebra.norm ℤ cc * M) M₀
    have h3 := NSSumMemAdd.logPlus_mul_le_logPlus_add_logPlus (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ
        gg *
      Algebra.norm ℤ cc) M
    have h4 := NSSumMemAdd.logPlus_mul_le_logPlus_add_logPlus (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ
        gg) (Algebra.norm ℤ cc)
    have h5 := NSSumMemAdd.logPlus_mul_le_logPlus_add_logPlus (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ)) (Algebra.norm ℤ
        gg)
    have x17 := logPlus_prod_mem_le_sum_mem_logPlus Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have h36 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h11 : (1 : ℝ) ≤ d := by exact_mod_cast h9
    obtain ⟨-, -, t2⟩ := zero_le_one_div N q d t
    have mulPowLe2 : Arithmetic2.logPlus (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ)) ≤
        d * ((2 * kappa11 N q d t * kappa13 N q d t + 1 + 2 * kappa11 N q d t) * J) := by
      refine (x6 d F hd _).1.trans (mul_le_mul_of_nonneg_left (hI.logMaxSumPowMul.trans ?_) h36)
      refine mul_le_mul_of_nonneg_right ?_ h25
      nlinarith
    have mulPow2 : Arithmetic2.logPlus (Algebra.norm ℤ gg) ≤ d * (N * J) :=
      (x6 d F hd _).1.trans (mul_le_mul_of_nonneg_left hP.logMaxLeMul h36)
    have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have cardFinPowLePow : Arithmetic2.logPlus (Algebra.norm ℤ cc) ≤ d * (2 * N * J) :=
      (x6 d F hd _).1.trans (mul_le_mul_of_nonneg_left (hP.logMaxLeOneAddOne.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) h25)) h36)
    have h37 : Real.log (maxOneISup B) ≤ J := by
      have := hcF 1 (by omega)
      push_cast at this
      linarith
    have x18 : ∑ f, Arithmetic2.logPlus (Algebra.norm ℤ (B f).det) ≤ q * (d * ((N : ℝ) * N + N * J)) := by
      calc ∑ f, Arithmetic2.logPlus (Algebra.norm ℤ (B f).det) ≤ ∑ _f : Fin q, d * ((N : ℝ) * N + N * J) :=
            Finset.sum_le_sum fun f _ => (x6 d F hd _).1.trans (mul_le_mul_of_nonneg_left
              ((logMax_det_le_mul_add B f).trans (by
                have := mul_le_mul_of_nonneg_left h37 (Nat.cast_nonneg (α := ℝ) N)
                linarith only [this])) h36)
        _ = _ := by simp
    have x19 : (d : ℝ) * (2 * kappa11 N q d t * kappa13 N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 +
        q * d * (N * N + N) ≤ kappa22 N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (mul_kappa11_mul_kappa13 N q d t u)
      have e : ((d * (2 * kappa11 N q d t * kappa13 N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 +
          q * d * (N * N + N) : ℕ) : ℝ) = (d : ℝ) * (2 * kappa11 N q d t * kappa13 N q d t + 1 + 2 * kappa11 N
              q d t) +
          3 * d * N + 2 + q * d * (N * N + N) := by push_cast; ring
      rw [e] at h
      exact h
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    have h14 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have h18 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : (q : ℝ) * (d * ((N : ℝ) * N + N * J)) ≤ q * d * (N * N + N) * J := by
      have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ N * N) hJ1
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ q * d)
      linarith only [h']
    have e2 := mul_le_mul_of_nonneg_right x19 h25
    linarith only [h1, h2, h3, h4, h5, x17, mulPowLe2, mulPow2, cardFinPowLePow, x18, h28, h29, e1, e2]

end ExplicitBounds2.SubspaceTheorem2
