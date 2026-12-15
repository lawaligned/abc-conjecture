module

public import Arithmetic.CoreLib.LatticeSystem.IInfOneComap
public import Arithmetic.CoreLib.LatticeSystem.MapEnd
import Arithmetic.CoreLib.NSMemOneIff.Lemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace LatticeSystem
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem Struct70.eq_eq6 {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {A : M.Sub ι} (h : Struct70 𝒰 ι A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.piProd U ⊓ Sub.pullback k ⊥).map p := (NSMemOneIff.pred21 h).fin
end LatticeSystem
theorem LatticeSystem.Hom.aux70 {R : Type} [CommRing R] {M N P : LatticeSystem.{u} R} (φ : M.Hom N) (ψ : M.Hom P)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hk : ∀ ι [Fintype ι] A B, φ.app ι A = φ.app ι B → ψ.app ι A = ψ.app ι B) :
    ∃ χ : N.Hom P, ∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A := by
  have descend : ∀ ι [Fintype ι], ∃ χ : N.Sub ι → P.Sub ι, ∀ A, χ (φ.app ι A) = ψ.app ι A := fun ι _ =>
    ⟨fun B => ψ.app ι (Function.surjInv (hs ι) B), fun A => hk ι _ _ (Function.surjInv_eq _ _)⟩
  choose χ hχ using descend
  refine ⟨⟨fun ι _ => ⟨⟨⟨χ ι, (hs ι).forall₂.2 fun A B => ?_⟩, (hs ι).forall₂.2 fun A B => ?_⟩, ?_, ?_⟩,
    fun t => (hs _).forall.2 fun A => ?_, fun t => (hs _).forall.2 fun A => ?_⟩, hχ⟩
  · rw [← φ.appEqApp2, hχ, hχ, hχ, ψ.appEqApp2]
  · change χ ι _ = χ ι _ ⊓ χ ι _
    rw [← φ.app_eq_app, hχ, hχ, hχ, ψ.app_eq_app]
  · change χ ι _ = _
    rw [← φ.app_top_eq_top, hχ, ψ.app_top_eq_top]
  · change χ ι _ = _
    rw [← φ.appBotEqBot, hχ, ψ.appBotEqBot]
  · change χ _ _ = (χ _ _).map t
    rw [← φ.fintypeMatrix2, hχ, hχ, ψ.fintypeMatrix2]
  · change χ _ _ = (χ _ _).pullback t
    rw [← φ.fintypeMatrix3, hχ, hχ, ψ.fintypeMatrix3]

end CoreLib
