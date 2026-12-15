import Arithmetic.ExplicitBounds.ZeroZero.EqGtLevelZeroAnd

open scoped NNReal
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2
open Arithmetic2.G (Struct4 bool)

section Sec68
variable {B σ : Type} [Fintype B] [DecidableEq σ]

private theorem eqGt_addSum_eq2 (top bot : B → σ) {c : B → ℤ}
    (Z : σ → omegaImpVariable) (hc : ∀ β, c β = 0) : eqGtDef (addSumEq top bot c) Z = Z := by
  funext α ω
  simp [eqGtDef, addSumEq, hc]

private theorem eqGt_addSum_eq {top bot : B → σ} (hs : InjectiveAndNe top bot)
    (c : B → ℤ) (Z : σ → omegaImpVariable) (β : B) :
    eqGtDef (addSumEq top bot c) Z (bot β) = Z (bot β) := by
  funext ω
  simp [eqGtDef, addSumEq, hs.2]

private theorem eqGt_addSum_eq_gt [DecidableEq B] {top bot : B → σ}
    (hs : InjectiveAndNe top bot) (c : B → ℤ) (Z : σ → omegaImpVariable) {b : B} {s : Finset B}
    (hb : b ∉ s) :
    eqGtDef (addSumEq top bot fun β => if β ∈ insert b s then c β else 0) Z =
      updateEqGt (eqGtDef (addSumEq top bot fun β => if β ∈ s then c β else 0) Z)
        (top b) (bot b) 1 (c b) := by
  funext α ω
  rw [updateEqGt, eqGt_addSum_eq hs]
  by_cases hα : α = top b
  · subst hα
    simp only [Function.update_self, eqGtDef, addSumEq, hs.1.eq_iff]
    simp [hb]
  · simp only [Function.update_of_ne hα, eqGtDef, addSumEq]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · simp [hβ, show β ≠ b by rintro rfl; exact hα hβ.symm]
    · simp [hβ]

end Sec68

namespace LevelDefImp
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {K : LevelDefImp d n}

theorem LeZeroLt.pred_permuteDef_eqGt_addSum (h : K.LeZeroLt) {σ : Type} [Fintype σ] [DecidableEq σ]
    {B : Type} [Fintype B] {top bot : B → σ} (c : B → ℤ) {Z : σ → omegaImpVariable} {z : σ → ℝ}
    (hs : InjectiveAndNe top bot) (hB : Fintype.card B ≤ K.Q) (eqGt5 : LocAndISupMapEqEq Z z 0)
    (hc : ∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.field79) ≤ Real.exp (z (top β))) :
    ∃ g : RenamingGroup, Pred48 (permuteDefUpdateEq g Z) (eqGtDef (addSumEq top bot c) Z) (K.π / 4) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, x2, x3⟩ := fintypeImp39
  set ε := 2 * Real.exp (-K.field79)
  have hε : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ ε := fun β => by
    rw [show z (bot β) - z (top β) = z (bot β) + K.field79 + (-K.field79 - z (top β)) by ring,
      Real.exp_add]
    calc 2 * |(c β : ℝ)| * (Real.exp (z (bot β) + K.field79) * Real.exp (-K.field79 - z (top β)))
        = 2 * (|(c β : ℝ)| * Real.exp (z (bot β) + K.field79)) *
            Real.exp (-K.field79 - z (top β)) := by ring
      _ ≤ 2 * Real.exp (z (top β)) * Real.exp (-K.field79 - z (top β)) := by gcongr; exact hc β
      _ = ε := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have key : ∀ s : Finset B,
      LocAndISupMapEqEq (eqGtDef (addSumEq top bot fun β => if β ∈ s then c β else 0) Z) z
        (s.card * ε) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [eqGt_addSum_eq2] using eqGt5
    | insert b s hb ih =>
      rw [eqGt_addSum_eq_gt hs c Z hb, Finset.card_insert_of_notMem hb]
      have h := x2 _ z _ ih (top b) (bot b) (hs.2 b b) (c b)
      exact ⟨h.1, h.2.trans (by push_cast; linarith [hε b])⟩
  obtain ⟨g, hg⟩ := x3 Z _ z 0 _ eqGt5 (by simpa using key Finset.univ)
  refine ⟨g, hg.trans ?_⟩
  have hQ : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := h.mul_pow_le_pow2 (by norm_num)
  have hcard : (Fintype.card B : ℝ) ≤ K.Q := by exact_mod_cast hB
  have he : 0 < Real.exp (-K.field79) := Real.exp_pos _
  nlinarith [h.zeroLtAnd.2.1, mul_le_mul_of_nonneg_right hcard he.le,
    mul_le_mul_of_nonneg_right hQ he.le]

theorem andLevel_eqGt_addSum_iff {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type}
    [Fintype B] {top bot : B → σ} (c : B → ℤ) (Z : σ → omegaImpVariable) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i m : ℕ) (hs : InjectiveAndNe top bot)
    (hc : ∀ β, c β = 0 ∨
      ∀ l, fn162 (fun j => a (top β, j)) l ≤ fn162 (fun j => a (bot β, j)) l) :
    K.AndLevelMul (eqGtDef (addSumEq top bot c) Z) a y e i m ↔ K.AndLevelMul Z a y e i m := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, x2, -⟩ :=
    NSEqGtExists.globalSystem107
  refine and_congr_right' ?_
  have key : ∀ s : Finset B, NSEqGtExists.Pred52 K.level
      (eqGtDef (addSumEq top bot fun β => if β ∈ s then c β else 0) Z) a y e (i * K.π)
        (m * K.μ) ↔ NSEqGtExists.Pred52 K.level Z a y e (i * K.π) (m * K.μ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [eqGt_addSum_eq2]
    | insert b s hb ih =>
      rw [eqGt_addSum_eq_gt hs c Z hb, ← ih]
      rcases hc b with h0 | hl
      · simp [h0, updateEqGt]
      · have h := x2 K.level
          (eqGtDef (addSumEq top bot fun β => if β ∈ s then c β else 0) Z) a y e (i * K.π)
          (m * K.μ) (top b) (bot b) 1 (c b) 0 (hs.2 b b) one_ne_zero (by simp) hl
        simp only [mul_zero, add_zero] at h
        exact ⟨h.2, h.1⟩
  simpa using key Finset.univ

theorem andLevel_absEq_smul_iff {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (F : bool dep → omegaImpVariable) (z : ι → ℤ) (s t : Struct4 dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F)
    (e : ℝ)
    (i m : ℕ) (hst : ∀ β, s β ≤ t β ∨ z (G.Struct4.eq38 β) = 0) :
    K.AndLevelMul (G.absEqGt dep z F) (ξ • G.wt dep s t) y e i m ↔
      K.AndLevelMul F (ξ • G.wt dep s t) y e i m := by
  have hfr : G.absEqGt dep z F =
      eqGtDef (addSumEq (fun β : Struct4 dep => ((β, false) : bool dep)) (fun β => (β, true))
        fun β => z (G.Struct4.eq38 β)) F := by
    funext x ω
    rcases x with ⟨β, _ | _⟩ <;> simp [G.absEqGt, eqGtDef, addSumEq]
  rw [hfr]
  refine andLevel_eqGt_addSum_iff _ F _ y e i m
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩ fun β => ?_
  refine (hst β).symm.imp id fun h l => Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt]
  split_ifs <;> simp_all [mul_le_mul_of_nonneg_left h ξ.2]

end LevelDefImp

end ExplicitBounds2.ZeroZero2
