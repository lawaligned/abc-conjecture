import Arithmetic.E.NSIsUniformP.EqCastSuccAdd
import Arithmetic.CoreLib.ModP.TruncModEqTruncModIff

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p}

private theorem isUniform_pDigit_zero_comp_and_isUniform_divZ {j : ℕ} {L : Omega → ZMod (p ^ (j + 1))} (hL : IsUniform L) :
    IsUniform (pDigit p 0 ∘ L) ∧ IsUniform (divZModPow p j ∘ L) ∧ Indep (pDigit p 0 ∘ L) (divZModPow p j ∘ L) :=
  isUniform_paired_iff_isUniform.1 (NSAux16.isUniform_comp hL (bijective_zMod_pow_add_one_eq_gt j))

private theorem ofRV_eq_ofRV_pDigit {j : ℕ} {L : Omega → ZMod (p ^ (j + 1))} (hL : IsUniform L) :
    ofRV W L = ofRV W (pDigit p 0 ∘ L) ⊞₂ ofRV W (divZModPow p j ∘ L) := by
  rw [← (ofRV_paired_eq_ofRV (isUniform_pDigit_zero_comp_and_isUniform_divZ hL).2.2).1]
  exact ofRV_eq_ofRV3 (fun _ _ e => (bijective_zMod_pow_add_one_eq_gt j).1 e) fun _ _ e => by simp only [paired, Function.comp, e]

private theorem aux_eq_ofRV {D : ImpGeZeroImpOmega W} {η l : ℝ} (L : Zero4 D η l) :
    ∀ j (E : Omega → ZMod (p ^ j)), IsUniform E → aux33 L j j E = ofRV W E
  | 0, E, _ => by
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    rw [show aux33 L 0 0 = L.G 0 from rfl, L.zero]
    exact ((ofRV_eq_ofRV3 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (ofRV_eq_gt_eq ())).symm
  | j + 1, E, hE => by
    rw [ofRV_eq_ofRV_pDigit hE, ← aux_eq_ofRV L j _ (isUniform_pDigit_zero_comp_and_isUniform_divZ hE).2.1]
    rfl

theorem factPrime33 : FactPrimeNeZero24 := by
  intro p _ _ W _ j l η D L E hE
  exact aux_eq_ofRV L j E hE

end Arithmetic2.E.NSIsUniformP
