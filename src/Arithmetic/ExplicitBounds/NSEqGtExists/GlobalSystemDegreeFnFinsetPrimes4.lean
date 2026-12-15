import Arithmetic.ExplicitBounds.NSEqGtExists.SumMulEqMin
import Arithmetic.ExplicitBounds.OneLeAndFactOne
import Arithmetic.ExplicitBounds.FintypeImp3

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds2.NSEqGtExists

open CoreLib CoreLib.NSAbsFinEq MetricCone

private lemma pow_le_exp_mul2 {P : ℕ} (hP : 0 < P) (n : ℕ) {l : ℝ} (h : Real.log P ≤ l) :
    (P : ℝ) ^ n ≤ Real.exp (n * l) := by
  rw [← Real.exp_log (Nat.cast_pos.2 hP), ← Real.exp_nat_mul]
  gcongr

def GlobalSystemDegreeFnFinsetPrimes31 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (z : σ → ℝ) (π : ℝ),
    LocAndISupMapEqEq Z z π → EqGtExists S Z (π + ∑ α, 2 * Real.exp (n * S.field93 - z α)) 0

theorem globalSystem39 : GlobalSystemDegreeFnFinsetPrimes31 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, x3, x4, -⟩ := fintypeImp39
  intro A d n S σ _ _ Z z π eqGt5
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq : ∀ α : σ, 1 ≤ (fun _ => (P : ℕ) ^ n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  obtain ⟨E, hE⟩ := x4 _ Z _ eqGt5.1 (x3 Z z π eqGt5 _ hq)
  refine ⟨E, hE.1, hE.2.trans ?_⟩
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact pow_le_exp_mul2 P.2.pos n (S.memFieldLe P hP).2

def GlobalSystemDegreeFnFinsetPrimes12 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → omegaImpVariable) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    EqGtExists S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        EqGtExists S (updateEqGt Z α γ β χ) p (m + 2 * T)

theorem globalSystem70 : GlobalSystemDegreeFnFinsetPrimes12 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h6, -⟩ := fintypeImp39
  obtain ⟨-, -, -, -, -, -, -, x2, hAnd, -, -, -, -, x3, -⟩ := oneLe15
  intro A d n S σ _ _ Z p m α γ β χ T eqGt5 hαγ hβ hT
  refine x2 S _ _ _ _ (hAnd S _ _ _ _ eqGt5 (x3 S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, h6 _ Z E p α γ β χ hE hαγ hu⟩

def GlobalSystemDegreeFnFinsetPrimes6 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → omegaImpVariable) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    EqGtExists S Z p m →
        S.ExistsFinsetPrimesCardLe m'
        (fun P => Function.Surjective (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) →
    EqGtExists S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')

theorem globalSystem68 : GlobalSystemDegreeFnFinsetPrimes6 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, x3, -⟩ := fintypeImp39
  obtain ⟨-, -, -, -, -, -, -, x2, hAnd, -⟩ := oneLe15
  intro A d n S σ _ _ τ _ _ Z p m m' M eqGt5 hM
  refine x2 S _ _ _ _ (hAnd S _ _ _ _ eqGt5 hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  let Φ := (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom
  refine ⟨_, x3 _ Z E p _ Φ hE hs fun ω => ?_⟩
  funext β
  simp [Φ, Matrix.mulVec, dotProduct]

private lemma sum_mul_exp_mul {σ : Type} [Fintype σ] {n : ℕ} {J t : ℝ} {z : σ → ℝ}
    (tendstoAtTop : 20 ≤ J) (h6 : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t) (hz : ∀ α, t ^ 2 ≤ z α)
    (hcard : (Fintype.card σ : ℝ) ≤ J) :
    ∑ α, 2 * Real.exp (n * (11 * t) - z α) ≤ J⁻¹ := by
  have h8 : 0 < J := by linarith
  have h9 : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have arg18 (α : σ) : 2 * Real.exp (n * (11 * t) - z α) ≤ 2 * (J ^ 3)⁻¹ := by
    rw [← Real.exp_log (pow_pos h8 3), ← Real.exp_neg]
    gcongr
    rw [Real.log_pow]
    push_cast
    nlinarith [hz α, mul_nonneg (h9.trans h6) (by linarith : (0 : ℝ) ≤ t - 11 * n - 20)]
  calc ∑ α, 2 * Real.exp (n * (11 * t) - z α)
      ≤ Fintype.card σ * (2 * (J ^ 3)⁻¹) := by
        have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun α _ => arg18 α
        rwa [Finset.card_univ, nsmul_eq_mul] at h
    _ ≤ J * (2 * (J ^ 3)⁻¹) := by gcongr
    _ = 2 / J * J⁻¹ := by field_simp
    _ ≤ J⁻¹ := mul_le_of_le_one_left (by positivity) ((div_le_one h8).2 (by linarith))

def GlobalSystemDegreeFnFinsetPrimes33 : Prop :=
  ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → omegaImpVariable) (z : σ → ℝ) (π : ℝ),
    PowDivLe S b J t → LogLeAnd n b C S.field105 J t → LocAndISupMapEqEq Z z π → (∀ α, t
        ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J →
    EqGtExists S Z (π + J⁻¹) 0

theorem globalSystem101 : GlobalSystemDegreeFnFinsetPrimes33 := by
  intro A d n S σ _ _ b C J t Z z π hS logLe eqGt5 hz hcard
  have hsum := sum_mul_exp_mul logLe.le12 logLe.log_le logLe.leAndMul.2.1 hz hcard
  rw [← hS.field93] at hsum
  obtain ⟨B, hB, hE⟩ := globalSystem39 S Z z π eqGt5
  refine ⟨B, hB, fun P hP x3 => ?_⟩
  obtain ⟨E, hE⟩ := hE P hP x3
  exact ⟨E, hE.1, hE.2.trans (by linarith)⟩

end ExplicitBounds2.NSEqGtExists
