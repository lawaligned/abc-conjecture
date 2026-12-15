module

public import Arithmetic.CoreLib.ModP.AddOneDefBoxOmega
public import Arithmetic.CoreLib.ModP.StructMulLamMulOfExistsDependsOnRV
import Arithmetic.CoreLib.ModP.DistCondProjPermuteVariableZeroEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone NSIsValid

variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {Γ : Type} [W.IsDense]
theorem dist_le_mul_add_mul_sqrt_binEntropy [Fintype Γ] [AddCommGroup Γ] {δ τ : ℝ} {x : (Omega → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : IsUniformPairedImp δ x fun E => ϱ • ofRV W E) {E E' : Omega → Γ} (hE : IsUniform E) (i1 : IsUniform E')
    (hτ : prOf (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
  dist_le_mul_add2 hx h hE i1 hτ h2

private theorem sqrt_le_invPow_mul (c : ℝ) (b : ℕ) : ∀ᶠ s : Sc in abs5, ∀ x : ℝ,
    x ≤ c * s.t * s.invPowDefDef (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.invPowDefDef b * s.lam := by
  filter_upwards [mul_pow_mul_invPow_add_one_le c 1 (2 * b), zero_lt_invPow_and_antitone_invPow_and, le_lam 0] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show s.invPowDefDef b ^ 2 = s.invPowDefDef (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)

theorem dependsOnRV_paired_and_isUniform (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in abs5, ∀ (p : PrimeWindow C₀ s.J)
    (W : ModPSystem p.1) [W.IsDense] (T : TowerConstants2 W n s.lam s.invPow) (j : ℕ), j < n →
    ∀ B : Box (s.fn65 n C₀ (ex n j + 1)) (s.fn65 n C₀ (ex n j)), ∃ z : W.M.F, DependsOnRV (paired B.X B.Y) z ∧
      (∀ E, IsUniformEqGtAnd s E (toInt B.Y) → dist z (s.eq24 • ofRV W B.X ⊞₂ s.eq24 • T.G j E) ≤ 1) ∧
      (nrm (projAbsRenSmul (zeroEqGtEq (mulSubDiv s.invPow s.lam) B z)) ≤ s.invPowDefDef a * s.lam →
        Struct49 T j (s.invPowDefDef a' * s.lam) (existsRenPermute B.permuteVariableFact (condProj B.permuteVariableFact (zeroEqGtEq (mulSubDiv s.invPow s.lam) B z)))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, ?_⟩
  filter_upwards [le_one18 h₀, isValid_one_pow_lam n C₀, pow_of_abs n h₀, aux494, sqrt_le_invPow_mul 40 (a' + 1), mul_pow_mul_invPow_add_one_le 3 0 a',
    one_le_invPow_mul (a' + 1), one_le_invPow_mul (2 * (a' + 1) + 1 + 1)] with s hp ok sz ⟨ht, x2, _⟩ root last one one' p W _ T j hj B
  have hl : 0 < s.lam := by linarith
  have fn224 : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, x3, imp2, main⟩ := struct_mul_lam_mul_of_exists_dependsOnRV (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [fn224] at imp2 main
  refine ⟨z, x3, fun E hE => (imp2 E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * s.t * (s.invPowDefDef (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < s.t)])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
theorem dependsOnRV_paired_and_isUniform_of_exists_abs (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in abs5, ∀ (p : PrimeWindow C₀ s.J)
    (W : ModPSystem p.1) [W.IsDense] (T : TowerConstants2 W n s.lam s.invPow) (j : ℕ), j < n →
    ∀ (B : Box (s.fn65 n C₀ (ex n (j + 1) + 1)) (s.fn65 n C₀ 1)) (δ : ℝ) (yh), EqvEqGt T j δ yh →
    ∃ z : W.M.F, DependsOnRV (paired B.X B.Y) z ∧
      (∀ E₁ E₂, IsUniformEqGtAnd s E₁ (toInt B.X) → IsUniformEqGtAnd s E₂ (toInt B.Y) → dist z (yh E₁ ⊞₂ s.eq24 • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.invPowDefDef a * s.lam → nrm (projAbsRenSmul (zeroEqGtEq (mulSubDiv s.invPow s.lam) B z)) ≤ s.invPowDefDef a * s.lam →
        nrm (projAbsRenSmul (condProj B.permuteVariableFact (zeroEqGtEq (mulSubDiv s.invPow s.lam) B z))) ≤ s.invPowDefDef a * s.lam →
        ∀ E, IsUniformEqGtAnd s E (toInt B.permuteVariableFact) → dist (condProj B.permuteVariableFact (zeroEqGtEq (mulSubDiv s.invPow s.lam) B z)) (T.q j E) ≤ s.invPowDefDef a' * s.lam) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, ?_⟩
  filter_upwards [le_one18 h₀, isValid_one_pow_lam n C₀, pow_of_abs n h₀, aux494, sqrt_le_invPow_mul 320 b, sqrt_le_invPow_mul 572 c, mul_pow_mul_invPow_add_one_le 17 0 a',
    one_le_invPow_mul (2 * b + 1 + 1), zero_lt_invPow_and_antitone_invPow_and, le254 (2 * √(n + 1))] with
    s hp ok sz ⟨ht, x2, _⟩ root x4 last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  have hl : 0 < s.lam := by linarith
  have fn224 : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, x3, imp2, main⟩ := dist_condProj_permuteVariable_zeroEq (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, fn224] at imp2 main
  refine ⟨z, x3, fun E₁ E₂ h₁ h₂ => (imp2 E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := s.invPowDefDef (2 * b + 1 + 1) * s.lam with hx
  have filterEqAdd : x ≤ s.invPowDefDef b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have h6 : s.invPowDefDef b * s.lam ≤ s.invPowDefDef c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have h8 : s.invPowDefDef b * s.lam ≤ s.lam * s.t := by
    have : s.invPowDefDef b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * s.t * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := x4 (22 * (s.invPowDefDef b * s.lam) * (4 * (s.lam * s.t) + 22 * (s.invPowDefDef b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * (s.invPowDefDef b * s.lam)) (s.lam * s.t) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have h9 := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at h9
  linarith

end CoreLib.ModP
