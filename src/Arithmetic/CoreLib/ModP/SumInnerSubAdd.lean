module

public import Arithmetic.CoreLib.ModP.TheoremOnePointZMod
public import Arithmetic.CoreLib.ModP.CompatEqFieldDefFact

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSMemIcoOne
open MetricCone Convexity VecImpCovec
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} {X : VecImpCovec a} (B : MeasureFinIsFiniteMeasureSuppIco X)

def absExistsImpGe : Set (M.F × M.F) :=
  {g | ∃ δ : ImpGeZeroDivMeasurable (p := p), (∃ s t, s ≠ t ∧ g = ((B.field44 δ).fn203 s, (B.field44 δ).fn203 t)) ∨
    (∃ s, g = ((B.field44 δ).F (fn241 s), (B.field44 δ).H (absInftyEqGtCoordFn s))) ∨ g = ((B.field44 δ).V, (B.field44 δ).V')}
theorem field_mem_absExists (δ) {s t} (h : s ≠ t) : ((B.field44 δ).fn203 s, (B.field44 δ).fn203 t) ∈ absExistsImpGe B := ⟨δ, .inl ⟨s, t, h, rfl⟩⟩
theorem field_absInfty_mem_absExists (δ s) : ((B.field44 δ).F (fn241 s), (B.field44 δ).H (absInftyEqGtCoordFn s)) ∈ absExistsImpGe B :=
  ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩
theorem mem_absExists5 (δ) : ((B.field44 δ).V, (B.field44 δ).V') ∈ absExistsImpGe B := ⟨δ, .inr (.inr rfl)⟩
theorem opposite_one : ∀ g ∈ absExistsImpGe B, RFiltration.Opposite g.1 g.2 := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  exacts [opposite13 _ h, aux482 _ (isFinCovec_absInfty s) (absInfty_ne_zero3 s), opposite7 _]
theorem pred_field_absInfty_field (δ ψ s) :
    RFiltration.Pred64 ((B.field44 δ).F (fn241 s)) ((B.field44 δ).H (absInftyEqGtCoordFn s)) ((B.field44 ψ).F (absInftyEqGtOne s)) :=
  (B.zeroAnd11 ψ δ).pred44 (isFinCovec_absInfty s) (absInfty_ne_zero3 s) (absInfty_ne_zero2 s) (.inl (absInfty_eq_zero s))
theorem pred_one_field (ψ) : ∀ g ∈ absExistsImpGe B, RFiltration.Pred64 g.1 g.2 (B.field44 ψ).V := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (pred_and_pred2 (opposite13 _ h) (opposite7 _) ((B.zeroAnd11 δ ψ).pred_and_pred_absInfty s).1 ((B.zeroAnd11 δ ψ).pred_and_pred_absInfty t).1).1
  · rw [eq494 _ s]
    exact pred83 (aux482 _ (isFinCovec_absInfty s) (absInfty_ne_zero3 s)) (pred_field_absInfty_field B δ ψ s)
      ((B.zeroAnd11 ψ δ).pred44 (isFinCovec_absInfty s) (absInfty_ne_zero3 s) (ne_zero42 s) (.inr ⟨1, by simp⟩))
  · have h₀ := ((B.zeroAnd11 ψ δ).pred_and_pred_absInfty ((0 : ZMod p) : OnePoint (ZMod p))).2.1
    rw [absInfty_zero_zMod_onePoint_zMod_eq_zero] at h₀
    exact pred83 (opposite7 _) h₀ ((B.zeroAnd11 ψ δ).pred_and_pred_absInfty OnePoint.infty).2.1

def Struct36 (z : OnePoint (ZMod p) → M.F) : Prop :=
  ∀ δ s, inner_ (z s) ((B.field44 δ).F (fn241 s)) = 0 ∧ inner_ (z s) ((B.field44 δ).H (absInftyEqGtCoordFn s)) = 0
variable {B} {z : OnePoint (ZMod p) → M.F}
theorem Struct36.pred5 (hz : Struct36 B z) (δ s) :
    RFiltration.Pred64 ((B.field44 δ).F (fn241 s)) ((B.field44 δ).H (absInftyEqGtCoordFn s)) (z s) :=
  ((opposite_one B _ (field_absInfty_mem_absExists B δ s)).eq_pred_iff _).2 (by rw [(hz δ s).1, (hz δ s).2, add_zero])
theorem Struct36.inner__eq_inner_17 (hz : Struct36 B z) (σ : Struct43 (absExistsImpGe B)) (ψ s) :
    inner_ (σ.d.unit2 (z s)) (σ.d.unit2 (B.field44 ψ).V) = inner_ (σ.d.unit2 (z s)) (σ.d.unit2 ((B.field44 ψ).F (absInftyEqGtOne s))) := by
  have opposite2 := σ.opposite2 _ (field_absInfty_mem_absExists B ψ s)
  have h₁ := pred_unit_and_inner_ σ.d opposite2 (hz.pred5 ψ s)
  have h₂ := pred_unit_and_inner_ σ.d opposite2 (pred_field_absInfty_field B ψ ψ s)
  rw [eq494 _ s, (σ.unit_eq_unit8 (field_absInfty_mem_absExists B ψ s) (pred_field_absInfty_field B ψ ψ s)).1,
    Struct39.inner__add_inner__inner_ opposite2 ((opposite2.eq_pred_iff _).1 h₂.1) ((opposite2.eq_pred_iff _).1 h₁.1), h₁.2.1, (hz ψ s).1, add_zero]
theorem Struct36.inner__unit_field_div (hz : Struct36 B z) (σ : Struct43 (absExistsImpGe B)) (ψ s) :
    inner_ (σ.d.unit2 (z s)) (σ.d.unit2 (B.field44 ψ).V) / 2 ≤ inner_ (σ.d.unit2 (z s)) (σ.d.unit2 ((B.field44 ψ).fn203 s)) := by
  have h₁ := inner__add_inner__inner_ (σ.d.unit2 (z s)) (σ.d.unit2 ((B.field44 ψ).F (absInftyEqGtOne s))) (σ.d.unit2 ((B.field44 ψ).H (absInftyEqGtCoordFn s)))
  have h₂ := inner__le_inner__unit3 σ.d (z s) ((B.field44 ψ).H (absInftyEqGtCoordFn s))
  rw [hz.inner__eq_inner_17, fn203, unit_smul_eq_smul3, (σ.unit_eq_unit8 (field_absInfty_mem_absExists B ψ s) (pred_field_absInfty_field B ψ ψ s)).2, inner__smul_eq_mul_inner_2]
  rw [(hz ψ s).2] at h₂
  push_cast
  linarith

def sumInner_Theorem (z : OnePoint (ZMod p) → M.F) (σ : Struct43 (absExistsImpGe B)) (ψ : ImpGeZeroDivMeasurable (p := p)) : ℝ :=
  ∑ s, inner_ (σ.d.unit2 (z s)) (σ.d.unit2 (B.field44 ψ).V)
theorem card_onePoint_zMod_eq_add_one : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
  have h : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [h, Fintype.card_option, ZMod.card, Nat.cast_succ]

theorem eq_gt_div_ge_zero_add_one [IsAlgClosed K] (hM : M.totalOf = 1) (σ : Struct43 (absExistsImpGe B)) {u} (hu : (B.field44 u).NrmStarOne) :
    fn233 (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.unit2 ((B.field44 u).fn203 s)) = 0 := by
  have hn : ∀ s, nrm ((B.field44 u).fn203 s) = nrm ((B.field44 u).fn203 OnePoint.infty) := fun s => by
    rw [← sq_eq_sq₀ (zero_le_nrm _) (zero_le_nrm _), nrm_pow_eq_nrm_pow_div, nrm_pow_eq_nrm_pow_div]
  have h₁ : (p - 1) * nrm ((B.field44 u).fn203 OnePoint.infty) = fn233 (B.field44 u).fn203 := by
    rw [← show nrm _ = _ from hu, VecImpCovec.star, fn233]
    simp only [_root_.one_smul]
  exact eq_gt_div_ge ((totalOf_eq_totalOf2 σ.d).trans hM) (fun s => σ.d.unit2 ((B.field44 u).fn203 s))
    (fun s t h => σ.opposite2 ((B.field44 u).fn203 s, (B.field44 u).fn203 t) (field_mem_absExists B u h))
    (fun s => (nrm_unit_eq_nrm3 σ.d _).trans (hn s)) (h₁.trans_le (le_eq_gt_unit hM σ.d (B.field44 u).fn203))

theorem Struct36.pow_le_add_one [IsAlgClosed K] (hM : M.totalOf = 1) (hz : Struct36 B z) (σ : Struct43 (absExistsImpGe B)) {u}
    (hu : (B.field44 u).NrmStarOne) :
    fn233 z ^ 2 ≤ (p + 1) * ∑ s, nrm (z s) ^ 2 - 2 * sumInner_Theorem z σ u + 2 * nrm ((B.field44 u).f 0) ^ 2 := by
  have hk : (0 : ℝ) < p + 1 := by positivity
  set L : OnePoint (ZMod p) → σ.N.F := fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.unit2 ((B.field44 u).fn203 s) with hL
  have h₁ : fn233 z ≤ ∑ s, dist (σ.d.unit2 (z s)) (L s) := by
    have h := le_add_sum_dist ((totalOf_eq_totalOf2 σ.d).trans hM) (fun s => σ.d.unit2 (z s)) L
    rw [hL, eq_gt_div_ge_zero_add_one hM σ hu, zero_add] at h
    exact (le_eq_gt_unit hM σ.d z).trans h
  have h₂ : ∀ s, (p + 1) * dist (σ.d.unit2 (z s)) (L s) ^ 2 ≤ (p + 1) * nrm (z s) ^ 2 -
      2 * inner_ (σ.d.unit2 (z s)) (σ.d.unit2 (B.field44 u).V) + 2 * nrm ((B.field44 u).f 0) ^ 2 / (p + 1) := fun s => by
    have h := hz.inner__unit_field_div σ u s
    rw [dist_pow_eq_pow_add, hL, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_2, nrm_unit_eq_nrm3, nrm_unit_eq_nrm3, mul_pow, nrm_pow_eq_nrm_pow_div]
    push_cast
    have e : ∀ n f i : ℝ, (p + 1 : ℝ) * (n + (2 / (p + 1)) ^ 2 * (f / 2) - 2 * (2 / (p + 1) * i)) =
        (p + 1) * n - 4 * i + 2 * f / (p + 1) := fun n f i => by field_simp; ring
    rw [e]
    linarith
  have h₃ := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s => dist (σ.d.unit2 (z s)) (L s))
  rw [Finset.card_univ, card_onePoint_zMod_eq_add_one, Finset.mul_sum] at h₃
  have h₄ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h₂ s
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (2 : ℝ), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_onePoint_zMod_eq_add_one, mul_div_cancel₀ _ hk.ne', ← Finset.mul_sum _ (fun s => nrm (z s) ^ 2)] at h₄
  exact ((pow_le_pow_left₀ (zero_le_nrm _) h₁ 2).trans h₃).trans h₄

def sumInnerSubAdd (z : OnePoint (ZMod p) → M.F) (c : ImpGeZeroDivMeasurable (p := p)) (σ : Struct43 (absExistsImpGe B)) (ψ : ImpGeZeroDivMeasurable (p := p)) : ℝ :=
  sumInner_Theorem z σ ψ - (p + 1) * eq63 (B.field44 ψ) (B.field44 c)
variable {c : ImpGeZeroDivMeasurable (p := p)}
theorem sumInner_smul_eq_mul (σ : Struct43 (absExistsImpGe B)) (t : ℝ≥0) (ψ) : sumInnerSubAdd z c σ (ψ.smul t) = t * sumInnerSubAdd z c σ ψ := by
  have h := B.smul t ψ (ψ.smul t) fun _ => rfl
  simp only [sumInnerSubAdd, sumInner_Theorem, eq63, eq398 h, smul_eq_smul31, unit_smul_eq_smul3, inner__smul_eq_mul_inner_2, h.1]
  rw [← Finset.mul_sum, f, smul_eq_smul12, inner__smul_eq_mul_inner_]
  ring
def subLe (B : MeasureFinIsFiniteMeasureSuppIco X) (z : OnePoint (ZMod p) → M.F) (c : ImpGeZeroDivMeasurable (p := p)) : ℝ :=
  2 * ∑ s, nrm (z s) + (p + 1) * nrm ((B.field44 c).f 0)
theorem zero_le_subLe : 0 ≤ subLe B z c :=
  add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => zero_le_nrm _))
    (mul_nonneg (by positivity) (zero_le_nrm _))
theorem sumInner_le_sumInner_add (σ : Struct43 (absExistsImpGe B)) (ψ ψ') :
    sumInnerSubAdd z c σ ψ ≤ sumInnerSubAdd z c σ ψ' + subLe B z c * dist ((B.field44 ψ).f 0) ((B.field44 ψ').f 0) := by
  set ρ := dist ((B.field44 ψ).f 0) ((B.field44 ψ').f 0) with hρ
  have h₁ : ∀ s, inner_ (σ.d.unit2 (z s)) (σ.d.unit2 (B.field44 ψ).V) ≤
      inner_ (σ.d.unit2 (z s)) (σ.d.unit2 (B.field44 ψ').V) + nrm (z s) * (2 * ρ) := fun s => by
    have h := inner__sub_inner__le_nrm_mul_dist (σ.d.unit2 (z s)) (σ.d.unit2 (B.field44 ψ).V) (σ.d.unit2 (B.field44 ψ').V)
    have h' := (lipschitzWith_one_unit2 σ.d).dist_le_mul (B.field44 ψ).V (B.field44 ψ').V
    rw [NNReal.coe_one, one_mul] at h'
    rw [nrm_unit_eq_nrm3] at h
    linarith [mul_le_mul_of_nonneg_left (h'.trans (dist_le_mul4 (B.zeroAnd11 ψ ψ'))) (zero_le_nrm (z s))]
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h₁ s
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h₂
  have h₃ := inner__sub_inner__le_nrm_mul_dist ((B.field44 c).f 0) ((B.field44 ψ').f 0) ((B.field44 ψ).f 0)
  rw [dist_comm, ← hρ, inner__eq_inner_, inner__eq_inner_ ((B.field44 c).f 0)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show (0 : ℝ) ≤ p + 1 by positivity)
  simp only [sumInnerSubAdd, sumInner_Theorem, subLe, eq63]
  linarith

def Pred66 (B : MeasureFinIsFiniteMeasureSuppIco X) (z : OnePoint (ZMod p) → M.F) (c ψ : ImpGeZeroDivMeasurable (p := p)) (C : ℝ) : Prop :=
  ∀ σ : Struct43 (absExistsImpGe B), sumInnerSubAdd z c σ ψ ≤ C
theorem Pred66.add_le_pow_add_one2 {x2 ψ₁ ψ C} (h : Pred66 B z c x2 C) (hs : Eq4 (B.field44 x2) (B.field44 ψ₁) (B.field44 ψ))
    (σ : Struct43 (absExistsImpGe B)) : sumInnerSubAdd z c σ ψ ≤ C + sumInnerSubAdd z c σ ψ₁ := by
  obtain ⟨τ, hle, heq, x3⟩ := σ.inner__unit_le_inner__unit_and_inner_ (pred_one_field B ψ₁)
  have h₁ : sumInner_Theorem z σ ψ ≤ sumInner_Theorem z τ ψ := Finset.sum_le_sum fun s _ => hle (z s) (B.field44 ψ).V
  have h₂ : sumInner_Theorem z τ ψ₁ = sumInner_Theorem z σ ψ₁ := Finset.sum_congr rfl fun s _ => heq (z s)
  have h₃ : sumInner_Theorem z τ ψ = sumInner_Theorem z τ x2 + sumInner_Theorem z τ ψ₁ := by
    have hk := pred_one_field B x2 _ (mem_absExists5 B ψ₁)
    dsimp only at hk
    rw [sumInner_Theorem, sumInner_Theorem, sumInner_Theorem, ← Finset.sum_add_distrib, eq396 hs, (τ.unit_eq_unit8 (mem_absExists5 B ψ₁) hk).1]
    exact Finset.sum_congr rfl fun s _ => x3 (z s) (B.field44 x2).V
  have h₄ := h τ
  rw [sumInnerSubAdd] at h₄
  rw [sumInnerSubAdd, sumInnerSubAdd, hs.eq63 (B.zeroAnd11 x2 c) (B.zeroAnd11 ψ₁ c)]
  linarith
theorem Pred66.add {x2 ψ₁ ψ C₀ C₁} (h₀ : Pred66 B z c x2 C₀) (h₁ : Pred66 B z c ψ₁ C₁)
    (hs : Eq4 (B.field44 x2) (B.field44 ψ₁) (B.field44 ψ)) : Pred66 B z c ψ (C₀ + C₁) :=
  fun σ => (h₀.add_le_pow_add_one2 hs σ).trans (by linarith [h₁ σ])
theorem Pred66.aux361 {ψ ψ' C ρ} (h : Pred66 B z c ψ' C) (hρ : dist ((B.field44 ψ).f 0) ((B.field44 ψ').f 0) ≤ ρ) :
    Pred66 B z c ψ (C + subLe B z c * ρ) :=
  fun σ => (sumInner_le_sumInner_add σ ψ ψ').trans (add_le_add (h σ) (mul_le_mul_of_nonneg_left hρ zero_le_subLe))

end CoreLib.ModP.NSMemIcoOne
