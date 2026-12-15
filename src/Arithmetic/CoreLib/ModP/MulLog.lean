module

public import Arithmetic.CoreLib.ModP.CombFintypeImp
public import Arithmetic.CoreLib.ModP.ToInt
import Arithmetic.CoreLib.ModP.Tower
import Arithmetic.CoreLib.ModP.OmegaImpZero
import Arithmetic.CoreLib.ModP.MulLogAddOne

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone
variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n C₀ : ℕ}

private theorem invPow_le_invPow_and {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in abs5,
    s.invPowDefDef a ≤ s.invPowDefDef a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [zero_lt_invPow_and_antitone_invPow_and, aux494] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

private theorem OmegaImpPredImpAbs.mono {j a a' c c' : ℕ} (h : OmegaImpPredImpAbs d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') : OmegaImpPredImpAbs d n C₀ j a' c' := by
  filter_upwards [h, invPow_le_invPow_and ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

private theorem ExistsIsRatLam.mono {j a c c' : ℕ} (h : ExistsIsRatLam d n C₀ j a c) (hc : c ≤ c') : ExistsIsRatLam d n C₀ j a c' := by
  filter_upwards [h, invPow_le_invPow_and (le_refl a) hc] with s H m 𝒮
  obtain ⟨l, y, hy, hl⟩ := H 𝒮
  exact ⟨l, y, hy.mono le_rfl m.2, hl⟩

private theorem MulLogDefLeImpLe.mono {C₁ : ℝ} {j a c c' : ℕ} (h : MulLogDefLeImpLe d n C₀ C₁ j a c) (hc : c ≤ c') : MulLogDefLeImpLe d n C₀ C₁ j a c' := by
  filter_upwards [h, invPow_le_invPow_and (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

private theorem omegaImp (hA : Struct65 d C) (h₀ : 10 ≤ C₀) : ∀ j ≤ n, ∀ a, ∃ c, OmegaImpPredImpAbs d n C₀ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, omegaImp_zero hA h₀ a⟩
  | succ j ih =>
    intro hj a₅
    obtain ⟨a₄, h₅⟩ := omegaImp_add_one_of_exists_struct hA h₀ hj a₅
    obtain ⟨a₃, h₄⟩ := struct_of_exists_existsIs hA h₀ hj a₄
    obtain ⟨a₂, h₃⟩ := existsIs_of_exists_struct hA h₀ hj a₃
    obtain ⟨a₁, h₂⟩ := struct_of_exists_omegaImp hA h₀ hj a₂
    obtain ⟨c, hc⟩ := ih (Nat.le_of_lt hj) (max a₁ a₃)
    obtain ⟨c₂, k₂⟩ := h₂ c
    obtain ⟨c₃, k₃⟩ := h₃ c₂
    obtain ⟨c₄, k₄⟩ := h₄ (max c c₃)
    obtain ⟨h6, h8⟩ := h₅ c₄
    exact ⟨h6, h8 (k₄ ((k₃ (k₂ (hc.mono (le_max_left _ _) le_rfl))).mono (le_max_right _ _))
      (hc.mono (le_max_right _ _) (le_max_left _ _)))⟩

private theorem mulLog (hA : Struct65 d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∀ j ≤ n, ∀ a, ∃ c, MulLogDefLeImpLe d n C₀ C₁ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, mulLog_zero hA h₀ C₁ a⟩
  | succ j ih =>
    intro hj a'
    obtain ⟨a, h⟩ := mulLog_add_one hA h₀ C₁ hj a'
    obtain ⟨c₁, h₁⟩ := omegaImp hA h₀ (j + 1) hj a
    obtain ⟨c₂, h₂⟩ := ih (Nat.le_of_lt hj) a
    obtain ⟨c, hc⟩ := h (max c₁ c₂)
    exact ⟨c, hc (h₁.mono le_rfl (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩

private theorem predImp_eq_gt_add (hA : Struct65 d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∃ c : ℕ, ∀ᶠ s : Sc in abs5, ∀ j : Fin n,
    ∀ (𝒮 : fn2 A n C₀ s) (z : ℝ), 10 * s.logDefFilter n C₀ ≤ z → z ≤ C₁ * s.J →
      PredImpExistsIsRatAdd d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.invPowDefDef 5) (s.fn75 * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  choose c hc using fun j : Fin n => mulLog hA h₀ C₁ (j + 1) j.2 5
  exact ⟨Finset.univ.sup c, eventually_all.2 fun j => (hc j).mono (Finset.le_sup (Finset.mem_univ j))⟩

end CoreLib.ModP
