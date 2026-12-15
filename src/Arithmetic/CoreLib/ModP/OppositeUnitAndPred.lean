module

public import Arithmetic.CoreLib.ModP.InnerEqMulFinrank
public import Arithmetic.CoreLib.ModP.Eqv2

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace CoreLib.ModP.Top
open MetricCone
variable {K : Type} [Field K] {M N : FinSystem.{0} K} {c : FinSystem.FintypeSubImp M N} {V' : N.F}

section Shift
variable {V : M.F} (h : FinSystem.OppositeInner_Eq c V V')
include h
theorem inner__unit_eq_sub (x : M.F) : inner_ (c.unit2 x) V' = -inner_ x V := by
  linarith [(h.opposite2.eq_pred_iff _).1 (h.pred5 x), h.inner__eq x]
theorem inner__eq2 (x y : M.F) : inner_ (c.unit2 x) (c.unit2 y ⊞₂ V') = inner_ (c.unit2 x) (c.unit2 y) - inner_ x V := by
  rw [h.opposite2.symm.inner__add_inner__inner_ (h.pred5 y).symm (h.pred5 x).symm, inner__unit_eq_sub h, sub_eq_add_neg]
theorem nrm_eq_nrm8 : nrm V' = nrm V := (nrm_eq_nrm_and h.opposite2).1.trans (nrm_unit_eq_nrm3 c V)
theorem inner__eq_inner__inner_ (x y : M.F) :
    inner_ (c.unit2 x ⊞₂ V') (c.unit2 y ⊞₂ V') = inner_ (c.unit2 x) (c.unit2 y) - inner_ x V - inner_ y V + nrm V ^ 2 := by
  have low := h.opposite2.symm.pred83 (h.pred5 x).symm h.opposite2.symm.pred87
  rw [h.opposite2.symm.inner__add_inner__inner_ (h.pred5 y).symm low, inner__eq_inner_, inner__eq2 h, inner__eq_inner_ _ V', eq70, inner__eq_nrm_pow_add_inner_, nrm_eq_nrm8 h,
    inner__eq_inner_ V', inner__unit_eq_sub h, inner__eq_inner_]
  ring
theorem opposite_unit_and_pred {n n' x : M.F} (ho : RFiltration.Opposite n n') (hV : RFiltration.Pred64 n n' V) (hx : RFiltration.Pred64 n n' x) :
    RFiltration.Opposite (c.unit2 n) (c.unit2 n') ∧ RFiltration.Pred64 (c.unit2 n) (c.unit2 n') (c.unit2 x ⊞₂ V') := by
  obtain ⟨opposite2, -, aux25⟩ := opposite_unit_and_pred_unit_and_pred h ho hV
  exact ⟨opposite2, opposite2.pred83 (pred_unit_and_inner_ c opposite2 hx).1 aux25⟩
end Shift

variable {p : ℕ} [Fact p.Prime] {a : SysAction (GLfin p) M} {Q : Zero2 a} (hQ : Q.Pred62) {E B B' C : Struct14 p}
  [FiniteDimensional (ZMod p) E] (h : FinSystem.OppositeInner_Eq c (fn149 Q E) V') {u v : Vec p} {φ ψ : Covec p}
include hQ h

theorem nrm_eq (le : B ≤ E) :
    nrm (c.unit2 (fn149 Q B) ⊞₂ V') ^ 2 = fn148 Q * (finrank (ZMod p) E - finrank (ZMod p) B) := by
  have := finiteDimensional_of_le le
  rw [← inner__eq_nrm_pow2, inner__eq_inner__inner_ h, inner__eq_nrm_pow2, nrm_unit_eq_nrm3, nrm_pow_eq_mul hQ, nrm_pow_eq_mul hQ, inner__eq_mul_finrank hQ le]
  ring
theorem mul_finrank_zMod_sub (le : B ≤ E) (le' : B' ≤ E) (hC : C ≤ B) (hC' : C ≤ B') :
    fn148 Q * (finrank (ZMod p) C - finrank (ZMod p) B - finrank (ZMod p) B' + finrank (ZMod p) E) ≤
      inner_ (c.unit2 (fn149 Q B) ⊞₂ V') (c.unit2 (fn149 Q B') ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have := finiteDimensional_of_le le'
  rw [inner__eq_inner__inner_ h, nrm_pow_eq_mul hQ, inner__eq_mul_finrank hQ le, inner__eq_mul_finrank hQ le']
  linarith [mul_finrank_zMod_le hQ hC hC', inner__le_inner__unit3 c (fn149 Q B) (fn149 Q B')]
theorem zero_le_inner__unit2 (le : B ≤ E) (hu : u ∈ B) (u0 : u ≠ 0) : 0 ≤ inner_ (c.unit2 (Q.F u)) (c.unit2 (fn149 Q B) ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have sub : fn215 u ≤ B := (span_singleton_le_iff_mem _ _).2 hu
  rw [inner__eq2 h, ← eq472 hQ u0, inner__eq_mul_finrank hQ (sub.trans le), ← inner__eq_mul_finrank hQ sub]
  exact sub_nonneg.2 (inner__le_inner__unit3 c _ _)
theorem opposite_unit (hu : u ∈ E) (hφ : φ u ≠ 0) :
    RFiltration.Opposite (c.unit2 (Q.F u)) (c.unit2 (fn149 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') := by
  have out : u ∉ E ⊓ LinearMap.ker φ := fun h => hφ h.2
  have sum : Q.F u ⊞₂ fn149 Q (E ⊓ LinearMap.ker φ) = fn149 Q E := by rw [← eq505 hQ out, ker_eq hu hφ]
  have h6 : c.unit2 (fn149 Q E) = c.unit2 (Q.F u) ⊞₂ c.unit2 (fn149 Q (E ⊓ LinearMap.ker φ)) := by
    have u0 := ne_zero31 out
    have sub : fn215 u ≤ E := (span_singleton_le_iff_mem _ _).2 hu
    rw [← sum]
    refine RFiltration.pushforward_eq_pushforward3 _ _ _ (h.eq497 ?_)
    rw [sum, ← eq472 hQ u0, inner__eq_nrm_pow2, inner__eq_inner_ _ (fn149 Q (fn215 u)), inner__eq_inner_ (fn149 Q E), nrm_pow_eq_mul hQ,
      inner__eq_mul_finrank hQ sub, inner__eq_mul_finrank hQ inf_le_left, finrank_span_singleton u0, finrank_zMod_eq_finrank_zMod_ker_add hu hφ]
    push_cast
    ring
  rw [RFiltration.Opposite, ← h.opposite2.symm.eq463 (h.pred5 _).symm (h.pred5 _).symm, ← h6]
  exact h.opposite2
theorem inner__unit_eq_zero_and_inner__unit (hu : u ∈ E) (fn94 : v ∈ E) (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    inner_ (c.unit2 (Q.F u)) (c.unit2 (Q.F v)) = 0 ∧
      inner_ (c.unit2 (Q.F u)) (c.unit2 (fn149 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 := by
  have h₂ := (opposite_unit hQ h fn94 h₁).inner__inner__le (c.unit2 (Q.F u))
  have h₃ := zero_le_inner__unit2 hQ h (B := E ⊓ LinearMap.ker ψ) inf_le_left ⟨hu, h₀⟩ u0
  have h₄ := (zero_le_inner_ Q u0 fun e => h₁ (by rw [e, map_zero])).trans (inner__le_inner__unit3 c _ (Q.F v))
  constructor <;> linarith
theorem inner__eq_zero_eq_unit (hu : u ∈ E) (fn94 : v ∈ E) (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    inner_ (c.unit2 (fn149 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') (c.unit2 (fn149 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 ∧
      (c.unit2 (fn149 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') ⊞₂ (c.unit2 (fn149 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') =
        c.unit2 (fn149 Q (E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ V' := by
  have d₁ := finrank_zMod_eq_finrank_zMod_ker_add hu hφ
  have d₂ := finrank_zMod_eq_finrank_zMod_ker_add fn94 h₁
  have d₃ := finrank_zMod_eq_finrank_zMod_ker_add (B := E ⊓ LinearMap.ker ψ) ⟨hu, h₀⟩ hφ
  have l₁ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E ⊓ LinearMap.ker φ := inf_le_inf_right _ inf_le_left
  have l₂ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E ⊓ LinearMap.ker ψ := inf_le_left
  have l₃ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E := l₂.trans inf_le_left
  have ge := mul_finrank_zMod_sub hQ h inf_le_left inf_le_left l₁ l₂
  have le := (opposite_unit hQ h hu hφ).inner__inner__le (c.unit2 (fn149 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V')
  rw [inner__eq_inner_, (inner__unit_eq_zero_and_inner__unit hQ h hu fn94 (fun e => hφ (by rw [e, map_zero])) h₀ h₁).2, zero_add, inner__eq_inner_] at le
  have n₁ := nrm_eq hQ h (B := E ⊓ LinearMap.ker φ) inf_le_left
  have n₂ := nrm_eq hQ h (B := E ⊓ LinearMap.ker ψ) inf_le_left
  have n₃ := nrm_eq hQ h l₃
  have p₁ := mul_finrank_zMod_sub hQ h l₃ inf_le_left le_rfl l₁
  have p₂ := mul_finrank_zMod_sub hQ h l₃ inf_le_left le_rfl l₂
  generalize (finrank (ZMod p) E : ℝ) = m at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker φ) : ℝ) = m₁ at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker ψ) : ℝ) = m₂ at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ) : ℝ) = m₃ at *
  obtain rfl : m₁ = m₂ := by linarith
  subst d₁ d₃
  have zero := le_antisymm le (by linarith)
  refine ⟨zero, (eq298 (le_of_sq_le_sq ?_ (zero_le_nrm _)) ?_).symm⟩ <;> rw [nrm_pow_eq_nrm_pow_add_nrm (_ ⊞₂ V'), zero] <;> linarith

end CoreLib.ModP.Top
