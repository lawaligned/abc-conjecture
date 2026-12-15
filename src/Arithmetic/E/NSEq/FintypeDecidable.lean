import Arithmetic.E.NSEq.PowLeImpGlobalSystemImpGlobalSystem
import Arithmetic.CoreLib.NSAbsFinEq.NrmCombLeMulSumMulCard
import Arithmetic.ExplicitBounds.FinsetImpOne

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSEq14.Struct35
open CoreLib CoreLib.NSAbsFinEq CoreLib.NSAbsFinEq.NSEq21 MetricCone

private theorem pow_le_and_pow {J : ℝ} (tendstoAtTop : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ ExplicitBounds2.iccPowMul J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨h1, Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

private theorem zero_le_inv_pow_mul_pow_add (n k t J lam L pow2 card s P : ℝ) (hn : 0 ≤ n) (hnt : n ≤ t) (ht : 20 ≤ t) (tendstoAtTop : 20 ≤ J)
    (h6 : t ^ 7 ≤ J) (hL : 0 ≤ L) (h8 : L ≤ lam)
    (h9 : |pow2 - (1 - (1 / 2 : ℝ) ^ 2) / 2 * L ^ 2| ≤ 3 * (t⁻¹ ^ 2) * L ^ 2)
    (hc0 : 0 ≤ card) (hc : card ≤ 2 * t ^ 2) (h10 : 0 ≤ k) (hk : k ≤ J) (hs0 : 0 ≤ s) (hs : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * pow2) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ∧
    t⁻¹ ^ 2 * (n * pow2) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ≤ n * lam ^ 2 / (2 * t ^ 2) := by
  have t0 : 0 < t := by linarith
  have h11 : 0 < J := by linarith
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have zeroLt6 : 0 ≤ t⁻¹ ^ 2 := by positivity
  have h14 : t⁻¹ ^ 2 ≤ 1 / 400 := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have L2 : L ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hL h8 2
  rw [abs_le] at h9
  have h15 : t⁻¹ ^ 2 * L ^ 2 ≤ 1 / 400 * L ^ 2 := mul_le_mul_of_nonneg_right h14 (sq_nonneg L)
  have sqrtMulAdd : 0 ≤ pow2 := by nlinarith [sq_nonneg L]
  have h16 : pow2 ≤ 2 / 5 * lam ^ 2 := by nlinarith [sq_nonneg L]
  have h17 : 0 ≤ 2 + 2 * n + n * s := by positivity
  have hX : 2 + 2 * n + n * s ≤ 3 * t * J := by
    have : n * s ≤ t * J := mul_le_mul hnt hs hs0 t0.le
    nlinarith
  have h18 : card + 1 ≤ 3 * t ^ 2 := by nlinarith
  have hC : (card + 1) ^ 2 ≤ (3 * t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) h18 2
  set Q := 2 * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 with h19
  have h20 : 0 ≤ Q := by positivity
  have hQ : Q ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 := by
    have a1 : 2 * k ≤ 2 * J := by linarith
    have a2 : 2 * k * (2 + 2 * n + n * s) ≤ 2 * J * (3 * t * J) := mul_le_mul a1 hX h17 (by linarith)
    exact mul_le_mul a2 hC (by positivity) (by positivity)
  have h22 : (1080 : ℝ) ≤ J ^ 7 := by
    have : (20 : ℝ) ^ 7 ≤ J ^ 7 := pow_le_pow_left₀ (by norm_num) tendstoAtTop 7
    norm_num at this ⊢
    linarith
  have hQP : Q * (10 * t ^ 2) ≤ P := by
    have e1 : Q * (10 * t ^ 2) ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) :=
      mul_le_mul_of_nonneg_right hQ (by positivity)
    have e2 : 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) = 540 * t ^ 7 * J ^ 2 := by ring
    have h24 : 540 * t ^ 7 * J ^ 2 ≤ 540 * J * J ^ 2 := by
      have := mul_le_mul_of_nonneg_right h6 (sq_nonneg J)
      nlinarith
    have h25 : 540 * J * J ^ 2 ≤ J ^ 10 := by
      have : J ^ 10 = J ^ 7 * J ^ 3 := by ring
      rw [this]
      have h3 : 0 ≤ J ^ 3 := by positivity
      nlinarith
    linarith
  have h26 : 0 ≤ n * lam ^ 2 := by positivity
  have h27 : 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P = n * lam ^ 2 * (Q / P) := by
    rw [h19]; ring
  have h28 : Q / P ≤ 1 / (10 * t ^ 2) := by
    rw [div_le_div_iff₀ P0 (by positivity)]
    linarith
  have h29 : n * lam ^ 2 * (Q / P) ≤ n * lam ^ 2 * (1 / (10 * t ^ 2)) := mul_le_mul_of_nonneg_left h28 h26
  have T1 : t⁻¹ ^ 2 * (n * pow2) ≤ t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h16 hn) zeroLt6
  have hsum : t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) + n * lam ^ 2 * (1 / (10 * t ^ 2)) = n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  have h30 : 0 ≤ n * lam ^ 2 * (Q / P) := mul_nonneg h26 (div_nonneg h20 P0.le)
  rw [h27]
  constructor
  · have : 0 ≤ t⁻¹ ^ 2 * (n * pow2) := mul_nonneg zeroLt6 (mul_nonneg hn sqrtMulAdd)
    linarith
  · linarith

theorem fintypeDecidable46 : FintypeDecidableImpGlobalSystemDef := by
  intro x2 A d n W
  have hB := W.logLe
  have hT := W.leMemField
  have tendstoAtTop : (0 : ℝ) ≤ W.J := by linarith [hB.le12]
  have hη := zero_invPow_and_invPow_one hT.field167
  obtain ⟨𝒥, x3, -⟩ := hT.eq32
  have hl : ∀ x ∈ W.Λ, 0 < x ∧ ModP.upperEnd (invPow W.t) x ≤ ((fn289 W.b W.t : ℕ) : ℝ) := fun x hx =>
    ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans (by exact_mod_cast pow_le5)⟩
  refine ⟨?_, ?_⟩
  · intro P hP σ _ _ α γ a k x4 ha hk
    obtain ⟨hc, h1, h2⟩ := pow_le_and_pow tendstoAtTop hP
    obtain ⟨x5, hζ⟩ := x3 P h1 h2
    have h8 : 2 * k + 8 ≤ (P : ℕ) := hk.trans hc
    have key := x2 x4 a ha k (P : ℕ) (A.res P) (invPow W.t) W.Λ (𝒥 P h1 h2) ((fn289 W.b W.t : ℕ) : ℝ) x5 hη.1 hη.2
      hl h8
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    refine le_trans ?_ (key E N β χ s hE hN hβ hs)
    have hpos : (0 : ℝ) < (⌈W.J ^ 10⌉₊ : ℝ) := by
      have : (0 : ℝ) < W.J ^ 10 := by have := hB.le12; positivity
      exact this.trans_le (Nat.le_ceil _)
    have hnum : 0 ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((fn289 W.b W.t : ℕ) : ℝ) ^ 2 := by positivity
    have x6 : 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((fn289 W.b W.t : ℕ) : ℝ) ^ 2 / ((P : ℕ) : ℝ) ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) *
        (W.Λ.card + 1) ^ 2 * ((fn289 W.b W.t : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) :=
      div_le_div_of_nonneg_left hnum hpos (by exact_mod_cast hc)
    have e : W.mulPowAddMulAdd k (∑ q, (a q : ℝ)) = invPow W.t * (n * pow2 W.t W.Λ) + 2 * (n : ℝ) * k *
        (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 * ((fn289 W.b W.t : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) := rfl
    rw [e]
    exact sub_le_sub_left (add_le_add le_rfl x6) _
  · intro k s hk hs0 hs
    have ht : 11 * (n : ℝ) + 20 ≤ W.t := hB.leAndMul.2.1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h9 : (20 : ℝ) ≤ W.t := by linarith
    have h6 : W.t ^ 7 ≤ W.J :=
      le_trans (pow_le_pow_right₀ (by linarith) (by have := hB.le16; omega)) hB.powMulAddLe
    have hL : 0 < W.t ^ W.b := by positivity
    have hsq := aux362 (θ := 1 / 2) (by norm_num) (by norm_num) hη.1 hη.2 hL
    have hcard : (W.Λ.card : ℝ) ≤ 2 * W.t ^ 2 := hT.card
    have hP : W.J ^ 10 ≤ (⌈W.J ^ 10⌉₊ : ℝ) := Nat.le_ceil _
    have := zero_le_inv_pow_mul_pow_add n k W.t W.J ((fn289 W.b W.t : ℕ) : ℝ) (W.t ^ W.b) (pow2 W.t W.Λ) W.Λ.card s
      (⌈W.J ^ 10⌉₊ : ℝ) hn (by linarith) h9 hB.le12 h6 hL.le pow_le5 hsq (Nat.cast_nonneg _) hcard
      (Nat.cast_nonneg _) hk hs0 hs hP
    exact this

end Arithmetic2.E.NSEq14.Struct35
