import Arithmetic.ExplicitBounds.NSEqGtExists.SumMulEqMin
import Arithmetic.CoreLib.NSAbsFinEq.ZModPowEqZMod
import Arithmetic.CoreLib.NSAbsFinEq.NrmPowDivSub
import Arithmetic.ExplicitBounds.FintypeDecidable2
import Arithmetic.ExplicitBounds.FintypeImp

noncomputable section

namespace ExplicitBounds2.NSFactPrimeAnd

open CoreLib CoreLib.NSAbsFinEq MetricCone ExplicitBounds2.NSEqGtExists

variable {A : GlobalSystem} {σ : Type} [Fintype σ] [DecidableEq σ]

structure TranslationFinImp (Z : σ → omegaImpVariable) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ)
    (π' : ℝ) where
  translation : Fin k → RenamingGroup
  eqZeroImp : ∀ v, N v = 0 → translation v = 1
  predPermuteDefTranslation : ∀ v, Pred48 (permuteDefUpdateEq (translation v) Z) (updateEqGt Z α γ 1 (N v)) π'
  fn159 : GlobalSystem.Data2FinImpMatrixFin A k
  fieldEq : ∀ v, fn159.field40 v = NSStruct3.fn144 (N v)
  eqTranslationSmul : ∀ v, fn159.z v = translation v • y
  eq74 : ∀ v, fn159.R v = ρ
  eq69 : fn159.H = H
  injective : Function.Injective N
  abs_le : ∀ v, |N v| ≤ H

namespace TranslationFinImp

variable {Z : σ → omegaImpVariable} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : TranslationFinImp Z α γ y ρ k N H π')

def oneNamespaceDefPred (s : ℤ × ℤ) : A.M.F := F.fn159.eq20 (oneNamespaceGlobalSystem s)

def Pred6 (_F : TranslationFinImp Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop :=
  IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2

def mulAddMul4 (_F : TranslationFinImp Z α γ y ρ k N H π') {d : DegreeFn A} {n : ℕ} (S : FinsetPrimesMem d n) :
    ℝ :=
  k * d.D y + S.field105 * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))

end TranslationFinImp

omit [Fintype σ] in
private lemma updateEq_one_zero_eq2 (Z : σ → omegaImpVariable) (α γ : σ) : updateEqGt Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h
    simp [updateEqGt]
  · simp [updateEqGt, Function.update_of_ne h]

def GlobalSystemFintypeDecidableEqImpFin : Prop :=
  ∀ {A : GlobalSystem} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → omegaImpVariable) (z : σ → ℝ) (α γ : σ)
      (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ),
    LocAndISupMapEqEq Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.RangeStepFinite y →
        ProjLine.IntegralIn y ρ →
    Nonempty (TranslationFinImp Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))

theorem globalSystem51 : GlobalSystemFintypeDecidableEqImpFin := by
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle _ hfin hint
  classical
  have key : ∀ v, ∃ g : RenamingGroup, (N v = 0 → g = 1) ∧
      Pred48 (permuteDefUpdateEq g Z) (updateEqGt Z α γ 1 (N v)) (2 * π + 2 * H * Real.exp (z γ - z
          α)) := by
    intro v
    obtain ⟨g, hg⟩ := fintypeImp31 Z _ z π _ hC
        (fintypeDecidable20 Z z π hC α γ hαγ (N v))
    have h6 : |(N v : ℝ)| ≤ H := by exact_mod_cast hle v
    have hoff : Pred48 (permuteDefUpdateEq g Z) (updateEqGt Z α γ 1 (N v)) (2 * π + 2 * H * Real.exp (z γ
        - z α)) :=
      le_trans hg (by nlinarith [mul_le_mul_of_nonneg_right h6 (Real.exp_pos (z γ - z α)).le])
    by_cases h : N v = 0
    · refine ⟨1, fun _ => rfl, ?_⟩
      rw [h, updateEq_one_zero_eq2]
      change prOf (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
      simpa [prOf] using le_trans MeasureTheory.measureReal_nonneg hoff
    · exact ⟨g, fun h' => absurd h' h, hoff⟩
  choose g hg1 hg using key
  let E : GlobalSystem.Data2FinImpMatrixFin A k :=
    { g := fun v => castMat ℚ (NSStruct3.fn144 (N v))
      det := fun v => by simp [castMat, Matrix.det_fin_two]
      field16 := fun v w hvw e => hvw (hinj (by simpa [castMat] using e.symm))
      z := fun v => g v • y
      R := fun _ => ρ
      int := fun v => NSAbsDivLam.integralIn_eqEq (A := A.toFieldSystem) hint (g v)
      field40 := fun v => NSStruct3.fn144 (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => hfin.eqEq9 (g v)
      H := H
      bound := fun v => by
        unfold supEqGtOneNatAbs
        refine Finset.sup_le fun p _ => ?_
        have h1 := abs_le.1 (hle v)
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [NSStruct3.fn144] <;> omega }
  exact ⟨⟨g, hg1, hg, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, hinj, hle⟩⟩

def GlobalSystemFintypeDecidableEq5 : Prop :=
  ∀ {A : GlobalSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → omegaImpVariable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : TranslationFinImp Z α γ y ρ k N H π') (s : ℤ × ℤ), F.Pred6 s →
        F.fn159.Pred49 (oneNamespaceGlobalSystem s)

theorem globalSystem55 : GlobalSystemFintypeDecidableEq5 := by
  rintro A σ _ _ Z α γ y ρ k H N π' F s ⟨-, h2, hN⟩
  refine ⟨fun e => h2 (by simpa [oneNamespaceGlobalSystem] using congrArg Prod.snd e), fun v => ?_⟩
  have hg : F.fn159.g v = castMat ℚ (NSStruct3.fn144 (N v)) := by
    rw [F.fn159.cast v, F.fieldEq v]
  change F.fn159.mulSum v ((s.1 : ℚ), (s.2 : ℚ)) ≠ 0
  rw [NSStruct3.mulSum_eq_sub_mul F.fn159.toData2 hg s.1 s.2]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))

end ExplicitBounds2.NSFactPrimeAnd
