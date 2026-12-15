import Arithmetic.ExplicitBounds.NSFactPrimeAnd.GlobalSystemFintypeDecidableEq5
import Arithmetic.ExplicitBounds.GlobalSystem
import Arithmetic.ExplicitBounds.FinsetImpOne

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds2.NSFactPrimeAnd

open CoreLib CoreLib.NSAbsFinEq MetricCone ExplicitBounds2.NSEqGtExists

variable {A : GlobalSystem} {σ : Type} [DecidableEq σ] {Z : σ → omegaImpVariable} {α γ : σ} {y : A.M.F}
  {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}

private theorem sum_eq_mul2 (d : DegreeFn A) (F : TranslationFinImp Z α γ y ρ k N H π') :
    ∑ v, d.D (F.fn159.z v) = k * d.D y := by
  have h v : d.D (F.fn159.z v) = d.D y := by
    have e := d.eqEq_eq5 (F.translation v)⁻¹ (F.fn159.fin v)
    rw [F.eqTranslationSmul] at e ⊢
    rw [show A.toFieldSystem.eqEq9 (F.translation v)⁻¹ (F.translation v • y) = y from
      inv_smul_smul (F.translation v) y] at e
    exact e.symm
  simp [h]

private theorem eqAdd_eq_mul (F : TranslationFinImp Z α γ y ρ k N H π') :
    (F.fn159.eq_add : ℝ) = k * ρ := by
  change ((∑ v, F.fn159.R v : ℕ) : ℝ) = _
  simp [F.eq74]

private theorem add_one_mul_max {s : ℤ × ℤ} {T : ℝ} (hs : s.2 ≠ 0)
    (hT : ht s + Real.log (H + 1) ≤ T) :
    ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| ≤ Real.exp T := by
  have hpos : (0 : ℝ) < (max s.1.natAbs s.2.natAbs : ℕ) := by
    exact_mod_cast lt_max_of_lt_right (Int.natAbs_pos.2 hs)
  calc ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| = Real.exp (ht s + Real.log (H + 1)) := by
        rw [Real.exp_add, Real.exp_log (by positivity), ht, Real.exp_log hpos]
        push_cast [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
        ring
    _ ≤ Real.exp T := Real.exp_le_exp.2 hT

def GlobalSystemFintypeDecidableEq7 : Prop :=
  ∀ {A : GlobalSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → omegaImpVariable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : TranslationFinImp Z α γ y ρ k N H π') {d : DegreeFn A} {n : ℕ}
        (S : FinsetPrimesMem d n) (s : ℤ × ℤ) (T : ℝ),
    F.Pred6 s → 2 * H < S.field75 → ht s + Real.log (H + 1) ≤ T →
    S.ExistsFinsetPrimesCardLe (4 * (k * ρ) * F.mulAddMul4 S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧
      (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.pushforwardEqRes P (F.oneNamespaceDefPred s))
          (frobLimitImageExtend (K := AlgebraicClosure (ZMod P)) P (fun v => algebraMapZModAlgebraicClosure (N v : ZMod P))
        (fun v => A.pushforwardEqRes P (F.fn159.z v)) (algebraMapZModAlgebraicClosure ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)

theorem globalSystem96 : GlobalSystemFintypeDecidableEq7 := by
  rintro A σ _ _ Z α γ y ρ k H N π' F d n S s T ⟨-, hs₂, elimEqGtNodeAbbrev⟩ hH hT
  obtain ⟨fn198, zero_le44, x2, field32⟩ := S.structField.goodReduction F.fn159
  have h6 := eqAdd_eq_mul F
  have hbound := add_one_mul_max hs₂ hT
  have h8 : |((s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    nlinarith [le_max_right |(s.1 : ℝ)| |(s.2 : ℝ)|, abs_nonneg (s.2 : ℝ)]
  have h9 v : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    have hN : |((N v : ℤ) : ℝ)| ≤ H := by exact_mod_cast F.abs_le v
    have h₁ := le_max_left |(s.1 : ℝ)| |(s.2 : ℝ)|
    have h₂ := le_max_right |(s.1 : ℝ)| |(s.2 : ℝ)|
    push_cast
    calc |(s.1 : ℝ) - N v * s.2| ≤ |(s.1 : ℝ)| + |((N v : ℤ) : ℝ)| * |(s.2 : ℝ)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| := by
          nlinarith [abs_nonneg ((N v : ℤ) : ℝ), abs_nonneg (s.2 : ℝ)]
      _ ≤ Real.exp T := hbound
  obtain ⟨B₁, hB₁, h₁⟩ := globalSystem79 S fn198 (2 * (k * ρ) * F.mulAddMul4 S) S.η zero_le44
    S.zeroLt9 fun t => (x2 t).trans_eq <| by
      rw [h6, sum_eq_mul2, F.eq69, TranslationFinImp.mulAddMul4]
  obtain ⟨B₂, hB₂, h₂⟩ := globalSystem38 S s.2 T hs₂ (by exact_mod_cast h8)
  obtain ⟨B₃, h10, h₃⟩ := globalSystem12 S Finset.univ (2 * T) _ fun v _ =>
    globalSystem38 S (s.1 - N v * s.2) T (sub_ne_zero.2 (elimEqGtNodeAbbrev v)) (by exact_mod_cast h9 v)
  refine ⟨B₁ ∪ B₂ ∪ B₃, ?_, fun P hP hB => ?_⟩
  · rw [Finset.card_univ, Fintype.card_fin] at h10
    have hcard : ((B₁ ∪ B₂ ∪ B₃).card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    calc ((B₁ ∪ B₂ ∪ B₃).card : ℝ)
        ≤ 2 * (2 * (k * ρ) * F.mulAddMul4 S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  simp only [Finset.mem_union, not_or] at hB
  obtain ⟨⟨hP₁, hP₂⟩, hP₃⟩ := hB
  have x3 := h₁ P hP hP₁
  obtain ⟨hdvd, -⟩ := h₂ P hP hP₂
  have hunit : ((s.2 : ℤ) : ZMod P) ≠ 0 := fun e =>
    hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  have h11 v : ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0 := fun e =>
    (h₃ P hP hP₃ v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  have hinj : Function.Injective fun v => (N v : ZMod P) := by
    intro v w e
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (N v) (N w) P).1 e
    have x4 := (S.memFieldLe P hP).1
    obtain ⟨a₁, a₂⟩ := abs_le.1 (F.abs_le v)
    obtain ⟨b₁, b₂⟩ := abs_le.1 (F.abs_le w)
    exact F.injective (Int.eq_of_sub_eq_zero
      (Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩))).symm
  have imp2 := NSStruct3.dist_pushforwardEq_oneNamespace_frobLimit F.fn159 F.fieldEq P (b := 4 * (k * ρ) * S.η)
    (fun E' x5 hoff => ((field32 P E' x5).2 s hoff).trans <| by rw [h6]; gcongr) hinj hunit
    h11
  exact ⟨hdvd, hinj, h11, Real.le_sqrt_of_sq_le imp2⟩

end ExplicitBounds2.NSFactPrimeAnd
