module
public import Arithmetic.CoreLib.JetTheory.AdmissibleWtAndNotMem
public import Arithmetic.CoreLib.ModP.IsUniformPairedEqGtAddMul
import Arithmetic.CoreLib.JetTheory.NonemptyImpGe

@[expose] public section
open scoped NNReal
noncomputable section
namespace CoreLib.JetTheory
open MetricCone ModP
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p}

structure ImpImp4 (D : ImpGeZeroImpOmega W) where
  Z : (ℝ → ℝ≥0) → ∀ j, OmegaImpZMod W j
  le20 : 7 ≤ p
  zero : ∀ γ E, AdmissibleWtAndNot_mem p γ → IsUniform E → Z γ 0 E = 0
  eqvIsEqvIsEqvIs : ∀ γ j, AdmissibleWtAndNot_mem p γ → EqvIsUniformImp (Z γ j)
  unit : ∀ γ j (β : (ZMod (p ^ j))ˣ) E, AdmissibleWtAndNot_mem p γ → IsUniform E → Z γ j (fun ω => β * E ω) = Z γ j E
  sh : ∀ γ (n j j' : ℕ) (i : Fin 2), AdmissibleWtAndNot_mem p γ → j ≤ n → j' ≤ n → j ≤ j' + i →
    NSGeneralPosition2.Struct49 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((Z γ j).up n) ((Z γ j').up n)
  imp2 : ∀ γ j E, AdmissibleWtAndNot_mem p γ → IsUniform E → Eq7 (bigSumRangeEq2 W j E) (Z γ j E) (fn244 D j (fun _ => γ) E)
  gram : ∀ γ γ' (n j j' : ℕ) E, AdmissibleWtAndNot_mem p γ → AdmissibleWtAndNot_mem p γ' → j ≤ n → j' ≤ n → IsUniform E →
    inner_ ((Z γ j).up n E) ((Z γ' j').up n E) = (min j j' : ℕ) * integralMulRestrictIco p γ γ'
  mass : ∀ γ j E, AdmissibleWtAndNot_mem p γ → IsUniform E → inner_ (ofRV W E) (Z γ j E) = j * integralRestrictIcoDef p γ
  link : ∀ η l, ModP.Struct39 p η l → window η l ⊆ iooDivDef p → ∀ (L : Zero4 D η l) j E, IsUniform E → Z (windowInd η l) j E = L.G j E

abbrev ImpImp4.G {D : ImpGeZeroImpOmega W} (S : ImpImp4 D) (γ : ℝ → ℝ≥0) (n j : ℕ) : OmegaImpZMod W n := (S.Z γ j).up n

variable [W.IsDense] {D : ImpGeZeroImpOmega W}

theorem aux304 (D : ImpGeZeroImpOmega W) (hp : 7 ≤ p) : Nonempty (ImpImp4 D) := by
  classical
  let A := fun γ (h : AdmissibleWtAndNot_mem p γ) => (NSGeneralPosition.nonempty_impGe D hp h).some
  let Z : (ℝ → ℝ≥0) → ∀ j, OmegaImpZMod W j := fun γ => if h : AdmissibleWtAndNot_mem p γ then (A γ h).Z else fun _ _ => 0
  have eq : ∀ {γ} (h : AdmissibleWtAndNot_mem p γ), Z γ = (A γ h).Z := fun h => dite_eq_left h
  exact ⟨{
    Z := Z
    le20 := hp
    zero γ E h hE := eq h ▸ (A γ h).trivObj hE
    eqvIsEqvIsEqvIs γ j h := eq h ▸ (A γ h).eqvIsEqvIsEqvIs j
    unit γ j β E h hE := eq h ▸ (A γ h).twistBy β hE
    sh γ n j j' i h := eq h ▸ (A γ h).fn210 i
    imp2 γ j E h hE := eq h ▸ (A γ h).imp2 hE
    gram γ γ' n j j' E h h' hj hj' hE := by
      rw [eq h, eq h']
      exact (A γ h).eqMin (A γ' h') hj hj' hE
    mass γ j E h hE := eq h ▸ (A γ h).totalOf hE
    link η l h hI L j E hE := eq (admissibleWt_windowInd3 hI) ▸ (A _ (admissibleWt_windowInd3 hI)).eq338 (NSGeneralPosition.windowInd2 h hI L) hE }⟩

end CoreLib.JetTheory
