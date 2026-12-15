import Arithmetic.E.Lifting.Lifts
import Arithmetic.CoreLib.ModP.IsUniformFinEqGtPDigitCompOne
import Arithmetic.CoreLib.ModP.IsUniformTruncModComp

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.Lifting
open CoreLib CoreLib.ModP MetricCone CoreLib.ModP.NSAux15

namespace FactPrimeNeZero28
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ}

theorem aux29 (h : Struct39 p η l) (L : Zero4 D η l) (j : ℕ) :
    Le ((L.G j).up (j + 1)) (L.G (j + 1)) ∧ EqvIsUniformImp (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) ∧
      Le (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E := by
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hb := FinSystemVecNe.Lift.box (O := O) h hG hG' (O.lift_one_zero_add h hG)
  exact ⟨(O.lift_one_zero_add h hG).mono h hG hG' le_rfl fun _ _ => zero_le, hb.eqvIsEqvIsEqvIs,
    hb.mono h hG hb le_rfl fun _ _ => le_rfl⟩

end FactPrimeNeZero28

theorem factPrime55 : FactPrimeNeZero28 := by
  intro p _ _ field54 n j η l S h ⟨D, L, hL⟩ hj
  have hj' : j + 1 ≤ n := Nat.succ_le_of_lt hj
  obtain ⟨le, eqvIsEqvIsEqvIs, flat⟩ := FactPrimeNeZero28.aux29 h L j
  have key : (L.G j).up n = ((L.G j).up (j + 1)).up n := (eq313 j.le_succ hj' (L.G j)).symm
  rw [hL j, hL (j + 1), key]
  refine ⟨le_pow5 hj' le, ?_, ?_⟩
  · exact eqvIs6 (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' eqvIsEqvIsEqvIs
  · exact le_pow5 (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E)
      (y := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' flat

end Arithmetic2.E.Lifting
