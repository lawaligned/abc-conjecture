module

public import Arithmetic.CoreLib.Networks.EqOptionExistsMemAbbrev
public import Arithmetic.CoreLib.Networks.FintypeImp
import Arithmetic.CoreLib.Networks.RowAddMulAdd

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks
open NSAlong2
set_option linter.unusedSectionVars false

variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (c : LabelledNetwork A) (n : ℕ) {δ h R : ℝ}

theorem eqBool_field_le_add (hδ : 0 ≤ δ) (hh : 0 ≤ h) : (eqBoolFin c n δ h).field23 ≤ δ + h + c.field23 := by
  have h0 := c.zero_le_field2
  refine Real.iSup_le ?_ (by positivity)
  rintro ((_ | _) | p)
  · exact norm_zero.trans_le (by positivity)
  · exact (norm_zero_plane_norm_eq hh).trans_le (by linarith)
  · refine (norm_sub_le (c.d p.2) !₂[0, δ]).trans ?_
    linarith [c.norm_le_field p.2, norm_zero_plane_norm_eq hδ]

theorem paired_eqBool_ne_zero (hc : ∃ ω, c.T ω ≠ 0) {u : LabelledNetwork A} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (paired s (eqBoolFin c n δ h) u).T ≠ 0 := sym_ne_zero n 0 0 hc hu

private theorem mul_log_add_one_le_mul_log (hR : c.field23 ≤ R) : Real.pi * R * Real.log (n + 1) ≤ 7 * R * Real.log (n + 1) :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) (c.zero_le_field2.trans hR))
    (Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg))

theorem eqBool_mul_le_mul (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (eqBoolFin c n δ h).mul2 F ≤ h * Real.log (n + 1) + h * Real.log (Fintype.card A) +
      n * ((paired (δ + h) (LabelledNetwork.eqEq8 A) c).fn243 F + (δ + h) * Real.log (Fintype.card A)) := by
  have _ := hδ
  have hu : ∃ ω, ((LabelledNetwork.eqEq8 A).shift !₂[0, δ]).T ω ≠ 0 := eqEq_ne_zero3
  have hd : dist (!₂[0, δ + h] : Plane) !₂[0, δ] = h := by
    rw [dist_eq_norm, ← zero_plane_add_zero, add_sub_cancel_left, norm_zero_plane_norm_eq hh]
  have h6 : eqGt24 (δ + h) (LabelledNetwork.eqEq8 A) ((LabelledNetwork.eqEq8 A).shift !₂[0, δ]) =
      (eqGt24 h (LabelledNetwork.eqEq8 A) (LabelledNetwork.eqEq8 A)).shift !₂[0, δ] := by
    refine eqField_eq_eqField (eqGt24 h (LabelledNetwork.eqEq8 A) (LabelledNetwork.eqEq8 A)) (funext ?_) rfl rfl
    rintro (v | v)
    · change (0 : Plane) + !₂[0, δ + h] = 0 + !₂[0, h] + !₂[0, δ]
      rw [add_assoc, zero_plane_add_zero, add_comm h]
    · rfl
  have h₀ := paired_add_mul_log F 0 (eqBoolFin c n δ h) (LabelledNetwork.eqEq8 A)
  have h₁ := sym_le_sym_add_dist_mul_log F n (δ + h) !₂[0, δ + h] hc hu !₂[0, δ]
  have h₂ := sym_zero_le_eqGt F n (δ + h) hc hu
  have h8 : (eqGt24 0 (eqBoolFin c n δ h) (LabelledNetwork.eqEq8 A)).T ≠ 0 := sym_ne_zero n 0 0 hc eqEq_ne_zero3
  rw [← eqGt_zero_eqBool_shift, Network.shift_eq3 F _ h8, hd] at h₁
  rw [h6, Network.shift_eq3 F _ (eqGt_eqEq_ne_zero h eqEq_ne_zero3), eqGt_eqEq_eq_mul F hh] at h₂
  rw [paired_add_mul_log, LabelledNetwork.mul2]
  linarith

open Classical in
theorem eqGt_add_unit_eq (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.field23 ≤ R) :
    (eqGt20 (δ + h) (fun _ : Unit => LabelledNetwork.piProd fun _ : Fin (n + 1) => LabelledNetwork.eqEq8 A)
        (fun i : Fin (n + 1) => LabelledNetwork.piProd fun p => if p = i then LabelledNetwork.eqEq8 A else c) fun _ _ => 1).fn243 F +
      (δ + h) * (n + 1) * Real.log (Fintype.card A) ≤
    (paired δ (eqBoolFin c n δ h) (LabelledNetwork.eqEq8 A)).fn243 F + δ * Real.log (Fintype.card A) +
      (δ + 7 * R) * Real.log (n + 1) := by
  have _ := hh
  have h₁ := row_add_mul_add F n (δ + h) hc hR
  have h₂ := sym_le_sym_add_dist_mul_log F n (δ + h) !₂[0, δ] hc eqEq_ne_zero3 0
  rw [dist_zero_right, norm_zero_plane_norm_eq hδ] at h₂
  rw [paired_add_mul_log, eqGt_eqBool_eq_sym]
  refine h₁.trans ?_
  linarith [mul_log_add_one_le_mul_log c n hR]

theorem paired_eqBool_rescaleBy_div (hδ : 0 < δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.field23 ≤ R) :
    (paired δ (eqBoolFin c n δ h) (c.rescaleBy (h / (δ + h)))).fn243 F + δ * Real.log (Fintype.card A) ≤
      h / (δ + h) * ((n + 1) * ((paired (δ + h) (LabelledNetwork.eqEq8 A) c).fn243 F + (δ + h) * Real.log (Fintype.card A)) +
        7 * R * Real.log (n + 1)) +
      δ / (δ + h) * (n * ((paired (δ + h) (LabelledNetwork.eqEq8 A) c).fn243 F + (δ + h) * Real.log (Fintype.card A)) +
        ((paired (δ + h) (LabelledNetwork.eqEq8 A) (c.rescaleBy 0)).fn243 F + (δ + h) * Real.log (Fintype.card A))) := by
  have hl : 0 < δ + h := add_pos_of_pos_of_nonneg hδ hh
  have hs : 0 ≤ h / (δ + h) := div_nonneg hh hl.le
  have ht : 0 ≤ δ / (δ + h) := div_nonneg hδ.le hl.le
  have h₁ := sym_rescaleBy_zero_mul F n (δ + h) hc hs ht (by rw [← add_div, add_comm h, div_self hl.ne'])
  have hA := (sym_zero_le_add F n (δ + h) hc hR).trans (add_le_add_right (mul_log_add_one_le_mul_log c n hR) _)
  have hB := (sym_zero_le_eqGt F n (δ + h) (u := c.rescaleBy 0) hc hc).trans_eq (add_comm ..)
  rw [div_mul_cancel₀ _ hl.ne'] at h₁
  rw [paired_add_mul_log, paired_add_mul_log, paired_add_mul_log, eqGt_eqBool_eq_sym]
  exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left hA hs) (mul_le_mul_of_nonneg_left hB ht))

end CoreLib.Networks
