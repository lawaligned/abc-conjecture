module

public import Arithmetic.CoreLib.ProjLine.TheoremImpStep

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone
namespace ProjLine.NSStruct6
variable {K : Type} [Field K] {M : FinSystem.{0} K}

def fn130 (δ θ : ℝ) (R : ℕ) (a : ℝ) : ℝ := (⌊max (-R : ℝ) (min R (a / δ + θ))⌋ : ℤ)

variable {δ θ : ℝ} {R : ℕ}

theorem le_iff_le_sub (hδ : 0 < δ) {m : ℤ} {a : ℝ} : m ≤ fn130 δ θ R a ↔ m ≤ -(R : ℤ) ∨ (m ≤ R ∧ (m - θ) * δ ≤ a) := by
  rw [fn130, Int.cast_le, Int.le_floor, le_max_iff, le_min_iff, ← sub_le_iff_le_add, le_div_iff₀ hδ]
  norm_cast

theorem monotone14 (hδ : 0 < δ) : Monotone (fn130 δ θ R) := fun a b h => by
  unfold fn130
  gcongr

theorem abs_le2 (a : ℝ) : |fn130 δ θ R a| ≤ R := by
  have hR : (-R : ℝ) ≤ R := neg_le_self R.cast_nonneg
  refine abs_le.2 ⟨?_, (Int.floor_le _).trans (max_le hR (min_le_left _ _))⟩
  have : -(R : ℤ) ≤ ⌊max (-R : ℝ) (min R (a / δ + θ))⌋ := Int.le_floor.2 (by push_cast; exact le_max_left _ _)
  rw [fn130]
  exact_mod_cast this

theorem struct37 (hδ : 0 < δ) : RFiltration.Struct34 (fn130 δ θ R) :=
  ⟨monotone14 hδ, R, fun a => (abs_le2 a).trans (le_mul_of_one_le_right R.cast_nonneg (by simp))⟩

theorem struct_eq_gt_sub2 (hδ : 0 < δ) : RFiltration.Struct34 fun a => -fn130 δ θ R (-a) :=
  ⟨fun _ _ h => neg_le_neg (monotone14 hδ (neg_le_neg h)), R, fun a => by
    rw [abs_neg]
    exact (abs_le2 _).trans (le_mul_of_one_le_right R.cast_nonneg (by simp))⟩

theorem comp_eq_inv_smul {δ : ℝ≥0} (hδ : (0 : ℝ) < δ) (n : M.F) :
    RFiltration.comp (fn130 δ θ R) (struct37 hδ) n = fn54 R ((δ⁻¹ • n).aux30 θ) := by
  ext1
  funext a
  have ceil : ∀ b, a ≤ fn130 δ θ R b ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ fn130 δ θ R b := fun b => by
    rw [fn130, Int.cast_le, Int.ceil_le]
  have ne : δ⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_pos.1 hδ).ne'
  simp only [RFiltration.comp_step_eq_iSup, fn54, RFiltration.aux_step_eq_step_add_mul_sub, RFiltration.aux_step_eq_le, RFiltration.aux_step_eq_step_sub, RFiltration.smul_step_step ne, sub_zero,
    div_one, one_mul, zero_add, Set.mem_ofPred_eq, ceil, le_iff_le_sub hδ, NNReal.coe_natCast, NNReal.coe_inv,
    div_inv_eq_mul]
  norm_cast
  split_ifs with low high
  · simp only [low, true_or, iSup_pos, n.top]
  · simp only [low, high, false_or, true_and]
    exact le_antisymm (iSup₂_le fun _ hb => n.anti hb) (le_iSup₂_of_le _ le_rfl le_rfl)
  · simp only [low, high, false_and, or_false, iSup_false, iSup_bot]

theorem comp_structEq_eq_step (hδ : 0 < δ) (n' : M.F) {m : ℤ} (low : -(R : ℤ) < m) (high : m ≤ R) :
    (RFiltration.comp _ (struct_eq_gt_sub2 (θ := θ) (R := R) hδ) n').step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have cut : ∀ b : ℝ, 1 - (m : ℝ) ≤ -fn130 δ θ R (-b) ↔ b > -((m - θ) * δ) := fun b => by
    have lt : 1 - (m : ℝ) ≤ -fn130 δ θ R (-b) ↔ ¬ m ≤ fn130 δ θ R (-b) := by
      rw [fn130]
      norm_cast
      omega
    rw [lt, le_iff_le_sub hδ, or_iff_right low.not_ge, and_iff_right high, not_le, gt_iff_lt, neg_lt]
  simp only [RFiltration.comp_step_eq_iSup, Set.mem_ofPred_eq, cut]

end ProjLine.NSStruct6
end CoreLib
