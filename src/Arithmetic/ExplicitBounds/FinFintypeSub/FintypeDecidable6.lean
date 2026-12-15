import Arithmetic.ExplicitBounds.FinFintypeSub.FintypeDecidableEqStruct

section

noncomputable section
namespace ExplicitBounds2.NS393.FinFintypeSub

namespace FintypeDecidableEqMatrix

def eqGt15 {σ : Type} {s' r' : ℕ} (A : Matrix (Fin s') σ ℚ) (ν : Matrix (Fin r') σ ℚ) :
    Fin s' ⊕ Fin r' → σ → ℚ :=
  Sum.elim (fun a => A a) (fun b => ν b)

theorem span_range_eqGt_eq {σ : Type} [Fintype σ] {s' r' : ℕ} (A : Matrix (Fin s') σ ℚ)
    (ν : Matrix (Fin r') σ ℚ) (h : ∀ z : σ → ℚ, ∃ y y', z =
        Matrix.vecMul y A + Matrix.vecMul y' ν) :
    Submodule.span ℚ (Set.range (eqGt15 A ν)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨y, y', rfl⟩ := h z
  refine Submodule.add_mem _ ?_ ?_
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr b, rfl⟩)

end FintypeDecidableEqMatrix

open FintypeDecidableEqMatrix in
theorem fintypeDecidable24 : FintypeDecidableEqMatrix := by
  intro σ _ _ s' r' A ν h
  obtain ⟨κ, a, -, h6, hli⟩ := exists_linearIndependent' ℚ (eqGt15 A ν)
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range (eqGt15 A ν ∘ a)) := by
    rw [h6, span_range_eqGt_eq A ν h]
  let e : σ ≃ κ := (Pi.basisFun ℚ σ).indexEquiv (Module.Basis.mk hli htop)
  refine ⟨a ∘ e, ?_⟩
  have hcol : LinearIndependent ℚ
      (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col := by
    have : (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col =
        (eqGt15 A ν ∘ a) ∘ e := by
      funext j i
      simp only [Matrix.col_apply, Matrix.of_apply, Function.comp_apply, eqGt15]
      cases a (e j) <;> rfl
    rw [this]
    exact hli.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_cols_iff_isUnit.1 hcol) |>.ne_zero

end ExplicitBounds2.NS393.FinFintypeSub
