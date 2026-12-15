import Arithmetic.E.Lifting.Lifts

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.Lifting
open CoreLib CoreLib.ModP CoreLib.JetTheory
open Arithmetic2.NSDef (Def2 fn284 invPow invPowDefDef fn75 of_abs_iff le204)
open Arithmetic2.E.NSIsUniformP (ExistsImpGeZero comb_unit_eq_gt_eq_gt_eq)

namespace DefGlobalImpLifts

theorem mul_log_add_pow {J t : ℝ} {n k : ℕ} (tendstoAtTop : 1 ≤ J) (hk : k ≤ n) (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
    5 * (2 * Real.log J + 4) ^ k ≤ √t :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Real.log_nonneg tendstoAtTop]) hk) (by norm_num)).trans h

theorem sqrt_le2 {t : ℝ} (ht : 1 ≤ t) : √t ≤ t := by
  have h1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  nlinarith [Real.mul_self_sqrt (show 0 ≤ t by linarith)]

theorem mul_mul_pow {t X : ℝ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) : (5 * X - 4) * invPowDiv t ≤ t⁻¹ ^ 5 := by
  have hs : 0 < √t := Real.sqrt_pos.2 (by linarith)
  have e : (5 * X - 4) * invPowDiv t = (5 * X - 4) / √t * t⁻¹ ^ 5 := by unfold invPowDiv; ring
  rw [e]
  exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) hs.le)

theorem mul_one_mul_le {t X l : ℝ} {b : ℕ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) (hl : 0 ≤ l) (hl' : l ≤ t ^ b)
    (hb : 1 ≤ b) : (2 * X - 1) * l ^ 256 ≤ t ^ (b * 530) := by
  have h1 : 2 * X - 1 ≤ t := by linarith [sqrt_le2 ht]
  calc (2 * X - 1) * l ^ 256 ≤ t * (t ^ b) ^ 256 :=
        mul_le_mul h1 (pow_le_pow_left₀ hl hl' 256) (by positivity) (by linarith)
    _ = t ^ (b * 256 + 1) := by rw [← pow_mul, pow_succ]; ring
    _ ≤ t ^ (b * 530) := pow_le_pow_right₀ ht (by omega)

end DefGlobalImpLifts

open DefGlobalImpLifts in
theorem defGlobal7 : DefGlobalImpLifts := by
  intro sizes A d h n J t hn hT tendstoAtTop x2
  have hb : 1 ≤ liftExp n ∧ (12 * 6 + 12) * (n + 1) + 9 ≤ liftExp n - 1 ∧
      ExplicitBounds2.maxDefMulPow 2000 n + 4 ≤ liftExp n - 1 ∧ 10 * ((n + 4) * 10 + 21) ≤ liftExp n * 530 := by
    unfold liftExp; omega
  have m₁ : n ≤ ExplicitBounds2.maxDefMulPow 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ ExplicitBounds2.maxDefMulPow 2000 n := le_max_right _ _
  have m₃ : 10 ≤ ExplicitBounds2.maxDefMulPow 2000 n := le_trans (le_max_right n 10) (le_max_left _ _)
  let K : Def2 := ⟨ExplicitBounds2.maxDefMulPow 2000 n, liftExp n - 1, 530, t, hb.2.2.1, le_rfl⟩
  have : NSDef.Pred12 (n : ℝ) := ⟨Nat.cast_le.2 m₁⟩
  have : NSDef.Pred12 ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 m₃⟩
  have : NSDef.Pred12 (2000 : ℝ) := ⟨by exact_mod_cast m₂⟩
  have all := of_abs_iff.1 ((Arithmetic2.NSDef.le_logDef_and_logDef_le_add_mul n (C₀ := 10) (by omega)).and (Arithmetic2.NSDef.aux494.and
    (Arithmetic2.NSDef.mul_lam_pow_le 2 1 (le204 (by norm_num)) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)))))
  have le2 : (7 : ℝ) ≤ t := (le204 (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have h6 : (7 : ℝ) ≤ J :=
    le2.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans tendstoAtTop)
  have h8 : Real.log J ≤ t := by
    have := mul_log_add_pow (k := 1) (by linarith) hn x2
    linarith [sqrt_le2 (show 1 ≤ t by linarith), Real.log_nonneg (show 1 ≤ J by linarith)]
  have ok : ∀ l : ℝ, t ^ liftExp n / 2 ≤ l → l ≤ t ^ liftExp n → Def2.IsValid ⟨J, l⟩ := fun l hl hl' => by
    have h9 : t ^ (liftExp n - 1) ≤ l :=
      calc t ^ (liftExp n - 1) = t ^ (liftExp n - 1) * 2 / 2 := by ring
        _ ≤ t ^ (liftExp n - 1) * t / 2 := by gcongr; linarith
        _ = t ^ liftExp n / 2 := by rw [← pow_succ, Nat.sub_add_cancel hb.1]
        _ ≤ l := hl
    refine ⟨hT, h9, ?_, h8⟩
    calc l ^ 530 ≤ (t ^ liftExp n) ^ 530 := pow_le_pow_left₀ (le_trans (by positivity) h9) hl' 530
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  have e_t : ∀ s : Sc, fn284 s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have h10 : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    comb_unit_eq_gt_eq_gt_eq (p := p) (A.res p) n _ Λ hη h10 (fun l hl => by
      obtain ⟨-, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (h6.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' x3 => ?_⟩
  have x4 := ok l (hΛ l l.2).1 (hΛ l l.2).2
  obtain ⟨⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logDefFilter ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (liftExp n * 530 : ℕ) := by exact_mod_cast hb.2.2.2
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  have hj : (j : ℕ) + 1 ≤ n := j.2
  have hdj := mul_log_add_pow (k := (j : ℕ) + 1) (by linarith) hj x2
  have adm : NSIsUniformP.Pred6 n 6 (⟨J, l⟩ : Sc) := ⟨hn, by norm_num, hb.2.1, x4⟩
  obtain ⟨y, hy, hl⟩ := sizes (K := K) (d := d) (C := 2000) (s := ⟨J, l⟩) (fun p => S p.1 p.2.1 p.2.2 l) h adm
    (fun p => hL p.1 p.2.1 p.2.2 l) x2 ((j : ℕ) + 1) hj z hz₀ hz' L x3
  have x5 := mul_mul_pow (show 1 ≤ t by linarith) hdj
  obtain ⟨fn136, x6, x7⟩ := hl.mono (arg33 := invPowDefDef ⟨J, l⟩ 5) (e' := invPowDefDef ⟨J, l⟩ 5) x5 x5
  refine ⟨y, fn136, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, x6, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 := mul_one_mul_le (b := liftExp n) (show 1 ≤ t by linarith) hdj (by linarith [k₁.trans k₂])
      (hΛ l l.2).2 hb.1
    simp only [Arithmetic2.NSDef.fn75, Arithmetic2.NSDef.invPow, e_t]
    push_cast at h1 ⊢
    linarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have h11 : DependsOn (fun ω => E ω ≠ zModDefOmega _ L ω) (I : Set CoordIdx) := fun ω ω' hω => by
      simp only [zModDefOmega, dependsOn_set_coordIdx_iff.2 hI hω, dependsOn_set_coordIdx_iff.2 hI' hω]
    have := x7 ⟨p, h₁, h₂⟩ hp E ⟨hE, (prOf_eq_prOf3 h11).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Arithmetic2.NSDef.invPowDefDef, e_t]; linarith)

end Arithmetic2.E.Lifting
