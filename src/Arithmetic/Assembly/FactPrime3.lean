import Arithmetic.Assembly.FactPrimeFintype

namespace Arithmetic2.Assembly
open CoreLib CoreLib.FinSystem

theorem factPrime83 : FactPrimeFintype8 := by
  intro p _ B _ _ j Ω N κ η r X P G τ L S S' hS
  have hrel : ∀ A A' : N.Sub Unit, ModularVal.rel A A' = dimOf A - dimOf (A ⊓ A') := fun _ _ => rfl
  have h6 : ∀ A A' : Ω.Sub Unit, ModularVal.rel A A' = dimOf A - dimOf (A ⊓ A') := fun _ _ => rfl
  have e1 := L.length S
  rw [inf_eq_left.2 hS] at e1
  refine ⟨fun h0 x2 hS' => ?_, fun hle => ?_⟩
  · have e2 := L.length S'
    have h8 := L.length (S ⊔ S')
    have h9 := L.length (S ⊓ S')
    rw [inf_eq_right.2 h0] at e1
    rw [inf_eq_left.2 hS', inf_eq_right.2 x2] at e2
    rw [inf_eq_left.2 (sup_le hS hS'), inf_eq_right.2 (h0.trans le_sup_left)] at h8
    rw [inf_eq_left.2 (inf_le_left.trans hS), inf_eq_right.2 (le_inf h0 x2)] at h9
    simp only [Set.mem_Icc] at e1 e2 h8 h9
    have hinf : L.lift (S ⊓ S') = L.lift S ⊓ L.lift S' := L.lift_inf S S' x2
    have hsup : L.lift S ⊔ L.lift S' ≤ L.lift (S ⊔ S') :=
      sup_le (L.mono le_sup_left) (L.mono le_sup_right)
    have m1 := dimOf_add_dimOf_eq_dimOf_add_dimOf S S'
    have h10 := dimOf_add_dimOf_eq_dimOf_add_dimOf (L.lift S) (L.lift S')
    rw [← hinf] at h10
    refine ⟨?_, ?_⟩
    · rw [h6, hrel, ← hinf, abs_le]
      constructor <;> linarith
    · rw [hrel, inf_eq_right.2 hsup]
      linarith
  · have e2 := L.length S'
    rw [inf_eq_left.2 (hle.trans hS)] at e2
    simp only [Set.mem_Icc] at e1 e2
    have hK : dimOf (S' ⊓ X.fn272 P) ≤ dimOf (S ⊓ X.fn272 P) := strictMono_dimOf_sub_imp.monotone (inf_le_inf_right _ hle)
    linarith

end Arithmetic2.Assembly
