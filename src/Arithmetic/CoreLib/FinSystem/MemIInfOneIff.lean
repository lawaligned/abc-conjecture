module

public import Arithmetic.CoreLib.FinSystem.EqDimOf
public import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u
open LatticeSystem LatticeSystem.Sub

namespace FinSystem
variable {R : Type} [CommRing R] {M : FinSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem dimOf_eq_pullback_eq_dimOf (e : κ ≃ ι) (X : M.Sub κ) : dimOf (M := M) (X.pullback (selMat R e)) = dimOf X := by
  rw [dimOf_eq_dimOf_map (selMat R e)]
  have h₁ : (X.pullback (selMat R e)).map (selMat R e) = X := eq213 fun y => by
    simp only [mem_map_selMat_one, mem_pullback_selMat_one]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂ : X.pullback (selMat R e) ⊓ LatticeSystem.Sub.pullback (selMat R e) ⊥ = ⊥ := bot_unique fun x hx => mem_bot_sub_one_iff_eq_zero.2 <| by
    have : x ∘ e = 0 := mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_selMat_one.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, dimOf_bot_sub_eq, add_zero]

omit [Fintype κ] in
theorem mem_iInf_one_iff [Finite κ] {S : κ → M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j

theorem dimOf_eq_map_eq_dimOf {t : Matrix κ ι R} (h : LatticeSystem.Sub.pullback (M := M.toLatticeSystem) t ⊥ = ⊥) (A : M.Sub ι) :
    dimOf (M := M) (A.map t) = dimOf A := by
  rw [dimOf_eq_dimOf_map t A, h, inf_bot_eq, dimOf_bot_sub_eq, add_zero]

end FinSystem
end CoreLib
