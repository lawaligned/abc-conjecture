import Arithmetic.ExplicitBounds.SubspaceTheorem.MulFactorialMulLeExp

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Arithmetic2 MvPolynomial NSSumMemAdd SubspaceTheorem2.NSSumMemAdd

section Field
variable {F : Type} [Field F] [NumberField F]

def invFunDefInfinitePlace {d q : ℕ} (num : InfinitePlace F → Fin d) (f3 : InfinitePlace F → Fin q)
    (ρ : Fin d) : Fin q :=
  f3 (Function.invFun num ρ)

open Classical in
def memRangeInvFunZeroTheorem {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ)
    (ρ : Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

theorem invFun_eq3 {d q : ℕ} {num : InfinitePlace F → Fin d}
    (hnum : Function.Injective num)
    (f3 : InfinitePlace F → Fin q) (w : InfinitePlace F) : invFunDefInfinitePlace num f3 (num w) = f3 w := by
  unfold invFunDefInfinitePlace
  rw [Function.leftInverse_invFun hnum w]

theorem memRange_eq2 {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : memRangeInvFunZeroTheorem num c (num w) i =
        c w i := by
  unfold memRangeInvFunZeroTheorem
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

theorem memRange_eq_zero2 {d N : ℕ} {num : InfinitePlace F → Fin d}
    (c : InfinitePlace F → Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : memRangeInvFunZeroTheorem num c ρ i = 0 := by
  unfold memRangeInvFunZeroTheorem
  rw [if_neg hρ]

theorem sub_mul_le_memRange {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N → ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (h11 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ memRangeInvFunZeroTheorem num c ρ i ∧ memRangeInvFunZeroTheorem num c ρ i ≤ 1 := by
  unfold memRangeInvFunZeroTheorem
  split_ifs
  · exact ⟨h11 _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

def absInlEq2 {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (arg47 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (eq62 : Fin q × Fin N → 𝓞 F)
    (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F) (A : Fin q → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : FinSubOneFinSub N q d → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (arg47 ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => eq62 g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ field25 N q d t * θ, (∑ ρ, ε ρ) ^ field25 N q d t * θ * ∏ g, eq62 g ^ mulAddSubMulAdd N q t,
      a, cc, gg, s₀, t₀] k

theorem eval_subOne_eq_gt {N q d : ℕ} (z : FinSubOneFinSub N q d → 𝓞 F) (j : Fin N) :
    eval z (subOnePow3 (𝓞 F) j) = fn28 (fun b i => z (FinSubOneFinSub.y b i)) j := by
  unfold subOnePow3 fn28
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

theorem eval_absInl_eq_fieldKappa {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (arg47 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (eq62 : Fin q × Fin N → 𝓞 F)
    (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F) (A : Fin q → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) (M M₀ : ℤ) (n2 : ℕ) (j₁ j₂ : Fin N)
    (hy' : ∀ g i b, (M : 𝓞 F) ^ mulAddOne8 N q t * ∑ j, B g i j * y b j =
        eq62 (g, i) ^ mulAddOne8 N q t * y' (g, i, b))
    (hA : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, ∏ i, eq62 (g', i) ^ mulAddSubMulAdd N q t = (M : 𝓞 F) ^ kappa9MulMulAdd N q t)
    (h₁ : (M₀ : 𝓞 F) * fn28 y j₁ = gg * a) (h₂ : (M₀ : 𝓞 F) * (fn28 y j₂ + (n2 : 𝓞 F) * fn28 y j₁) =
        gg * cc)
    (hb : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)) (x : FinSubOne N q d) :
    eval (absInlEq2 (t := t) B arg47 y ε θ eq62 y' A a cc gg s₀ t₀)
        (fieldKappaMulMulAdd N q d t (𝓞 F) B arg47 M M₀ n2 j₁ j₂ x) = 0 := by
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · simp [fieldKappaMulMulAdd, absInlEq29, fn89, absInlEq2]
  · simp [fieldKappaMulMulAdd, absInlEq29, absInlEq2]
  · fin_cases k
    · simp [fieldKappaMulMulAdd, absInlEq29, absInlEq2]
    · simp [fieldKappaMulMulAdd, absInlEq29, absInlEq2, prodFinPow, Fintype.prod_prod_type]
  · simp only [fieldKappaMulMulAdd, absInlEq29, fn89, map_sub, map_mul, map_pow, map_sum, eval_C, eval_X, absInlEq2]
    exact sub_eq_zero.2 (hy' g i b)
  · fin_cases k
    · simp only [fieldKappaMulMulAdd, absInlEq29, prodMemEraseProdFinDef, prodFinPow, Fin.zero_eta, Matrix.cons_val_zero, map_sub, map_mul,
          map_pow, map_sum,
        map_prod, eval_C, eval_X, absInlEq2]
      exact sub_eq_zero.2 hA
    · simp [fieldKappaMulMulAdd, absInlEq29, absInlEq2, eval_subOne_eq_gt, h₁]
    · simp [fieldKappaMulMulAdd, absInlEq29, absInlEq2, eval_subOne_eq_gt, h₂]
    · simp [fieldKappaMulMulAdd, absInlEq29, absInlEq2, hb]

end Field

theorem zero_le_one_div_mul_field_and (N q d t : ℕ) :
    0 ≤ 1 / (2 * (field25 N q d t : ℝ)) ∧ 1 / (2 * (field25 N q d t : ℝ)) ≤ 1 ∧
      1 / (2 * (field25 N q d t : ℝ)) * field25 N q d t ≤ 1 := by
  rcases Nat.eq_zero_or_pos (field25 N q d t) with h | h
  · simp [h]
  · have he : (1 : ℝ) ≤ field25 N q d t := by exact_mod_cast h
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith

theorem mul_kappa8_le_kappa11 {N q d t : ℕ} (hd : 1 ≤ d) : N * kappa8 N q ≤ kappa11 N q d t := by
  have h0 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have h1 : N ≤ 2 * d * N ^ 2 := by nlinarith
  calc N * kappa8 N q ≤ 2 * d * N ^ 2 * kappa8 N q := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ kappa11 N q d t := Nat.le_succ _

theorem mul_pow_mul_kappa9 (N q d t : ℕ) : 2 * d * N ^ 2 * kappa9 N q t ≤ kappa11 N q d t :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_succ _)

theorem mul_le_kappa11_2 {N q d t : ℕ} : 2 * d * N ≤ kappa11 N q d t := by
  have hs : 1 ≤ kappa9 N q t + kappa8 N q := by unfold kappa8; omega
  have h1 : N ≤ N ^ 2 * (kappa9 N q t + kappa8 N q) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  calc 2 * d * N ≤ 2 * d * (N ^ 2 * (kappa9 N q t + kappa8 N q)) := Nat.mul_le_mul_left _ h1
    _ = 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) := by ring
    _ ≤ kappa11 N q d t := Nat.le_succ _

theorem mul_add_le_mulKappa {N q d t : ℕ} (hN : 1 ≤ N) : 8 * d * N + 8 ≤ mulKappa11Mul N q d t := by
  have hA : 2 * d * N ≤ kappa11 N q d t := mul_le_kappa11_2
  unfold mulKappa11Mul
  nlinarith [Nat.zero_le (kappa11 N q d t * field25 N q d t),
    Nat.zero_le (kappa9MulMulAdd N q t * mulDefMulMul N q t * (8 * d * N + 8))]

theorem mul_add_kappa6_add_mul_mulAdd_le {N q t : ℕ} (hN : 1 ≤ N) : N * N + kappa6 N q + N * mulAddOne8 N q t ≤
    kappa9MulMulAdd N q t := by
  have hs : kappa6 N q + 4 ≤ kappa8 N q := by unfold kappa8; omega
  have hr : 0 < mulAddOne8 N q t := by unfold mulAddOne8; positivity
  have hs1 : 0 < kappa8 N q := by omega
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have e1 : N * N ≤ N * N * (kappa8 N q * mulAddOne8 N q t) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hr)
  have e2 : kappa6 N q ≤ N * N * (kappa8 N q * mulAddOne8 N q t) :=
    le_trans (by omega : kappa6 N q ≤ kappa8 N q) (le_trans (Nat.le_mul_of_pos_right _ hr)
      (Nat.le_mul_of_pos_left _ hNN))
  have h11 : N * mulAddOne8 N q t ≤ N * N * (kappa8 N q * mulAddOne8 N q t) :=
    calc N * mulAddOne8 N q t ≤ N * mulAddOne8 N q t * (N * kappa8 N q) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hs1)
      _ = N * N * (kappa8 N q * mulAddOne8 N q t) := by ring
  unfold kappa9MulMulAdd kappa9
  calc N * N + kappa6 N q + N * mulAddOne8 N q t ≤ 3 * (N * N * (kappa8 N q * mulAddOne8 N q t)) := by omega
    _ ≤ (16 * (t + 1)) * (N * N * (kappa8 N q * mulAddOne8 N q t)) := Nat.mul_le_mul_right _          (by omega)
    _ = 16 * N * kappa8 N q * (t + 1) * N * mulAddOne8 N q t := by ring

theorem one_add_mul_add_field_add_one (h11 cN arg53 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {N q d t u : ℕ} (hN : 1 ≤ N)
    {L hh x₀ x₁ : ℝ}
    (h14 : 1 ≤ hh) (hL : L ≤ hh - 1) (h₀ : x₀ ≤ cN N q d t u * hh) (h₁ : x₁ ≤ arg53 N q d t u * hh) :
    1 + (N : ℝ) * N + ((field25 N q d t + 1 : ℕ) : ℝ) * d +
        (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * mulAddOne8 N q t) + L +
      ((mulAddOne8 N q t + kappa9MulMulAdd N q t : ℕ) : ℝ) * x₀ + x₁ ≤ addMulAddAddMulAdd h11 cN arg53 N q d t u * hh := by
  have hg := mul_add_kappa6_add_mul_mulAdd_le (q := q) (t := t) hN
  have n3 : N * N + (field25 N q d t + 1) * d + kappa6 N q + N * mulAddOne8 N q t + 1 +
      (mulAddOne8 N q t + kappa9MulMulAdd N q t) * cN N q d t u + arg53 N q d t u ≤ addMulAddAddMulAdd h11 cN arg53 N q d t u := by
    unfold addMulAddAddMulAdd
    nlinarith [Nat.zero_le (field25 N q d t * d * cN N q d t u), Nat.zero_le (d * cN N q d t u),
      Nat.zero_le ((kappa9MulMulAdd N q t + mulAddOne8 N q t + field25 N q d t * d + d) * arg53 N q d t u),
      Nat.zero_le ((kappa9MulMulAdd N q t + mulAddOne8 N q t + field25 N q d t * d + d + 4) * h11 N q d t u)]
  have h15 : ((N * N + (field25 N q d t + 1) * d + kappa6 N q + N * mulAddOne8 N q t + 1 +
      (mulAddOne8 N q t + kappa9MulMulAdd N q t) * cN N q d t u + arg53 N q d t u : ℕ) : ℝ) ≤
               addMulAddAddMulAdd h11 cN arg53 N q d t u := by
    exact_mod_cast n3
  push_cast at h15 ⊢
  have hC : (0 : ℝ) ≤ (N : ℝ) * N + ((field25 N q d t : ℝ) + 1) * d + kappa6 N q + N * mulAddOne8 N q t := by
    positivity
  have x2 := le_mul_of_one_le_right hC h14
  have x3 := mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (mulAddOne8 N q t : ℝ) + kappa9MulMulAdd N q t)
  have x4 := mul_le_mul_of_nonneg_right h15 (by linarith : (0 : ℝ) ≤ hh)
  nlinarith

theorem factorial_le_exp_mul (N : ℕ) : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
    _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm

theorem absInl_le_mul_pow {N q d t : ℕ} (hN : 2 ≤ N) (h6 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    {h11 : ℝ} (h14 : (N : ℝ) ≤ h11) (h15 : (kappa11 N q d t : ℝ) ≤ h11) (heR : (field25 N q d t : ℝ) ≤ h11)
    (h16 : (mulKappa11Mul N q d t : ℝ) ≤ h11) (h17 : 10 ≤ h11) (l : FinSubOneFinSub N q d) :
    absInlEq12 N q d t c' h' l ≤ 5 * h11 ^ 2 := by
  have h8 : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ field25 N q d t := Nat.cast_nonneg _
  obtain ⟨t0, t1, t2⟩ := zero_le_one_div_mul_field_and N q d t
  have h18 : (1 : ℝ) ≤ d := by exact_mod_cast h6
  have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h19 : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
  have h9 : (kappa11 N q d t : ℝ) * field25 N q d t ≤ h11 ^ 2 := by
    rw [sq]; exact mul_le_mul h15 heR he0 (by linarith)
  have h20 : h11 ≤ h11 ^ 2 := by nlinarith
  have hcc : (1 + 1 / (4 * (d : ℝ))) * h' ≤ 2 * N := by nlinarith
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show (2 : ℝ) ≤ _
    nlinarith
  · show 2 * (kappa11 N q d t : ℝ) + 1 / (2 * field25 N q d t) ≤ _
    nlinarith
  · show 2 * (kappa11 N q d t : ℝ) + c' ρ i + 1 / (2 * field25 N q d t) ≤ _
    nlinarith [(hc ρ i).2]
  · show 3 * (kappa11 N q d t : ℝ) - (kappa9 N q t * ∑ i, c' ρ i + N * kappa8 N q) + 1 / (2 * field25 N q d t) ≤ _
    have hs : -((N : ℝ) * (2 * d * N)) ≤ ∑ i, c' ρ i := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hc ρ i).1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hl : (0 : ℝ) ≤ kappa9 N q t := Nat.cast_nonneg _
    have h22 : ((2 * d * N ^ 2 * kappa9 N q t : ℕ) : ℝ) ≤ kappa11 N q d t := by
      exact_mod_cast mul_pow_mul_kappa9 N q d t
    push_cast at h22
    have x2 := mul_le_mul_of_nonneg_left hs hl
    have h24 : (0 : ℝ) ≤ (N : ℝ) * kappa8 N q := by positivity
    nlinarith
  · show (mulKappa11Mul N q d t : ℝ) ≤ _
    nlinarith
  · show (mulKappa11Mul N q d t : ℝ) ≤ _
    nlinarith
  · show (mulKappa11Mul N q d t : ℝ) ≤ _
    nlinarith
  · fin_cases k
    · show 2 * (kappa11 N q d t : ℝ) ≤ _
      nlinarith
    · show (2 * (kappa11 N q d t : ℝ) + 1 / (2 * field25 N q d t)) * field25 N q d t + 2 * kappa11 N q d t ≤ _
      nlinarith
    · show (mulKappa11Mul N q d t : ℝ) ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (N : ℝ) ≤ _
      nlinarith
    · show (mulKappa11Mul N q d t : ℝ) ≤ _
      nlinarith
    · show (mulKappa11Mul N q d t : ℝ) ≤ _
      nlinarith

theorem absInl_le_addMul {N q d t u : ℕ} (hN : 2 ≤ N) (h6 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    (l : FinSubOneFinSub N q d) : absInlEq12 N q d t c' h' l ≤ addMulAddAddMulAddAdd N q d t u := by
  obtain ⟨hNB, -, -, hAB, heB, hwB, h10⟩ := le_addMul_and_le N q d t u
  have h11 : 5 * addMulAddAdd2 N q d t u ^ 2 ≤ 20 * addMulAddAdd2 N q d t u ^ 4 := by
    have : addMulAddAdd2 N q d t u ^ 2 ≤ addMulAddAdd2 N q d t u ^ 4 :=
        Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have h14 : 5 * (addMulAddAdd2 N q d t u : ℝ) ^ 2 ≤ addMulAddAddMulAddAdd N q d t u := by
    exact_mod_cast h11.trans (mul_addMul_pow_le N q d t u)
  exact (absInl_le_mul_pow hN h6 hc h0 hle (by exact_mod_cast hNB) (by exact_mod_cast hAB)
      (by exact_mod_cast heB)
    (by exact_mod_cast hwB) (by exact_mod_cast h10) l).trans h14

theorem mul_add_one_add_mul_add_mul {N q d A e B : ℕ} (hN : N ≤ B) (hq : q ≤ B) (hd : d ≤ B) (hA : A ≤ B)
    (he : e ≤ B)
    (h10 : 10 ≤ B) : d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N) ≤
        20 * B ^ 4 := by
  have hB1 : 1 ≤ B := by omega
  have hb2 : B ≤ B * B := Nat.le_mul_of_pos_right _ hB1
  have h11 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB1
  have h14 : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ hB1
  calc d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N)
      ≤ B * (2 * B * B + 1 + 2 * B) + 3 * B * B + 2 + B * B * (B * B + B) := by gcongr
    _ ≤ 20 * B ^ 4 := by nlinarith

theorem mul_kappa11_mul_field (N q d t u : ℕ) :
    d * (2 * kappa11 N q d t * field25 N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 + q * d * (N * N + N) ≤
      addMulAddAddMulAddAdd N q d t u := by
  obtain ⟨hN, hq, hd, hA, he, -, h10⟩ := le_addMul_and_le N q d t u
  exact (mul_add_one_add_mul_add_mul hN hq hd hA he h10).trans (mul_addMul_pow_le N q d t u)

section Field
variable {F : Type} [Field F] [NumberField F]

theorem logMax_mul_prod_pow_le {N q d t : ℕ} (hN : 1 ≤ N) {J : ℝ} (tendstoAtTop : 0 ≤ J) {ψ : 𝓞 F}
    {eq62 : Fin q × Fin N → 𝓞 F}
    (hψ : NSFactPrimeField.logMaxOne ψ ≤ ((2 * kappa11 N q d t + 1 / (2 * field25 N q d t)) * field25 N q d t + 2 * kappa11 N q d t) * J)
    (hu : ∀ g, NSFactPrimeField.logMaxOne (eq62 g) ≤ (8 * d * N + 8) * J) :
    NSFactPrimeField.logMaxOne (ψ * ∏ g, eq62 g ^ mulAddSubMulAdd N q t) ≤ (mulKappa11Mul N q d t : ℝ) * J := by
  have hsum : ∑ g, NSFactPrimeField.logMaxOne (eq62 g ^ mulAddSubMulAdd N q t) ≤
      (mulDefMulMul N q t : ℝ) * kappa9MulMulAdd N q t * ((8 * d * N + 8) * J) := by
    calc ∑ g, NSFactPrimeField.logMaxOne (eq62 g ^ mulAddSubMulAdd N q t)
        ≤ ∑ _g : Fin q × Fin N, (kappa9MulMulAdd N q t : ℝ) * ((8 * d * N + 8) * J) :=
          Finset.sum_le_sum fun g _ => (logMax_pow_le_mul_logMax _ _).trans
              (mul_le_mul (by exact_mod_cast mulAdd_le_kappaMul q t hN)
            (hu g) (SubspaceTheorem2.NSSumMemAdd.zero_le_logMax3 _) (Nat.cast_nonneg _))
      _ = (mulDefMulMul N q t : ℝ) * kappa9MulMulAdd N q t * ((8 * d * N + 8) * J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin, mulDefMulMul]
          push_cast
          ring
  have hle := (logMax_mul_le_logMax_add_logMax ψ _).trans (add_le_add hψ ((logMax_prod_mem_le_sum_mem_logMax _ _).trans hsum))
  obtain ⟨-, -, t2⟩ := zero_le_one_div_mul_field_and N q d t
  have hw : ((2 * kappa11 N q d t + 1 / (2 * field25 N q d t)) * field25 N q d t + 2 * kappa11 N q d t : ℝ) +
      (mulDefMulMul N q t : ℝ) * kappa9MulMulAdd N q t * (8 * d * N + 8) ≤ mulKappa11Mul N q d t := by
    unfold mulKappa11Mul
    push_cast
    have h8 : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ field25 N q d t := Nat.cast_nonneg _
    have h9 : (0 : ℝ) ≤ kappa11 N q d t * field25 N q d t := mul_nonneg h8 he0
    have h11 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  calc NSFactPrimeField.logMaxOne (ψ * ∏ g, eq62 g ^ mulAddSubMulAdd N q t)
      ≤ ((2 * kappa11 N q d t + 1 / (2 * field25 N q d t)) * field25 N q d t + 2 * kappa11 N q d t) * J +
        (mulDefMulMul N q t : ℝ) * kappa9MulMulAdd N q t * ((8 * d * N + 8) * J) := hle
    _ = (((2 * kappa11 N q d t + 1 / (2 * field25 N q d t)) * field25 N q d t + 2 * kappa11 N q d t : ℝ) +
        (mulDefMulMul N q t : ℝ) * kappa9MulMulAdd N q t * (8 * d * N + 8)) * J := by ring
    _ ≤ (mulKappa11Mul N q d t : ℝ) * J := mul_le_mul_of_nonneg_right hw tendstoAtTop

theorem logMax_absInl_eq_invFun {N q d t u : ℕ} (hN : 2 ≤ N) (h6 : 1 ≤ d)
    {B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)} {f3 : InfinitePlace F → Fin q}
    {y : Fin (N - 1) → Fin N → 𝓞 F}
    {c : InfinitePlace F → Fin N → ℝ} {J : ℝ} {num : InfinitePlace F → Fin d} {ε : Fin d → 𝓞 F}
    {θ : 𝓞 F}
    (tendstoAtTop : 0 ≤ J) (hI : InjInjectiveNumZeroNot_mem N q d t B f3 y c J num ε θ)
    {T : Finset (FinitePlace F)} {a : FinitePlace F → Fin N → ℕ} {o : ℝ} {eq62 : Fin q × Fin N → 𝓞 F}
    {y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F} {A : Fin q → 𝓞 F} {M : ℤ}
    (hF : NeZeroLogPlus N q d t B T a y o J eq62 y' A M)
    {o' : ℝ} {j₁ j₂ : Fin N} {n2 : ℕ} {M₀ : ℤ} {a' cc gg s₀ t₀ : 𝓞 F} {h' : ℝ}
    (hP : NeLeNe N q d t u y o' J j₁ j₂ n2 M₀ a' cc gg s₀ t₀ h') (l : FinSubOneFinSub N q d) :
    NSFactPrimeField.logMaxOne (absInlEq2 (t := t) B (invFunDefInfinitePlace num f3) y ε θ eq62 y' A a' cc gg s₀ t₀ l) ≤
      absInlEq12 N q d t (memRangeInvFunZeroTheorem num c) h' l * J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h11 : ((8 * d * N + 8 : ℕ) : ℝ) ≤ mulKappa11Mul N q d t := by
    exact_mod_cast mul_add_le_mulKappa (q := q) (t := t) (by omega)
  push_cast at h11
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show NSFactPrimeField.logMaxOne (y b i) ≤ 2 * J
    have h14 : 1 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hI.logMaxLeOneAddOne2 b i]
  · exact hI.logMaxLeMulKappa11Add ρ
  · show NSFactPrimeField.logMaxOne (ε ρ * ∑ j, B (invFunDefInfinitePlace num f3 ρ) i j * y b j) ≤
      (2 * kappa11 N q d t + memRangeInvFunZeroTheorem num c ρ i + 1 / (2 * field25 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      rw [invFun_eq3 hI.inj, memRange_eq2 hI.inj]
      exact hI.logMaxNumMulSumMul w i b
    · rw [hI.zero ρ hρ, zero_mul, logMax_zero_eq_zero, memRange_eq_zero2 c hρ, add_zero]
      exact mul_nonneg (by positivity) tendstoAtTop
  · show NSFactPrimeField.logMaxOne (ε ρ * θ) ≤
      (3 * kappa11 N q d t - (kappa9 N q t * ∑ i, memRangeInvFunZeroTheorem num c ρ i + N * kappa8 N q) +
          1 / (2 * field25 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      simp only [memRange_eq2 hI.inj]
      exact hI.logMaxNumMulLeMul w
    · rw [hI.zero ρ hρ, zero_mul, logMax_zero_eq_zero]
      simp only [memRange_eq_zero2 c hρ, Finset.sum_const_zero, mul_zero, zero_add]
      have hA : ((N * kappa8 N q : ℕ) : ℝ) ≤ kappa11 N q d t := by
        exact_mod_cast mul_kappa8_le_kappa11 (t := t) h6
      push_cast at hA
      have t0 := (zero_le_one_div_mul_field_and N q d t).1
      have h8 : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) tendstoAtTop
  · show NSFactPrimeField.logMaxOne (eq62 g) ≤ (mulKappa11Mul N q d t : ℝ) * J
    exact (hF.logMaxLeMulAddMul g).trans (mul_le_mul_of_nonneg_right h11 tendstoAtTop)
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

theorem logMax_det_le_mul_add {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) :
    NSFactPrimeField.logMaxOne (B f).det ≤ (N : ℝ) * N + N * Real.log (maxOneISup B) := by
  have h11 : 0 < maxOneISup B := lt_of_lt_of_le one_pos (one_le_maxOne B)
  have h14 : 0 ≤ Real.log (maxOneISup B) := Real.log_nonneg (one_le_maxOne B)
  refine logMax_le5 _ (by positivity) ?_
  have h := det_le_card_factorial_mul_pow_card (B f) (fun i j => le_maxOne2 B f i j)
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  rw [Real.exp_add, Real.exp_nat_mul (Real.log (maxOneISup B)) N, Real.exp_log h11]
  exact mul_le_mul_of_nonneg_right (factorial_le_exp_mul N) (pow_nonneg h11.le _)

end Field

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
