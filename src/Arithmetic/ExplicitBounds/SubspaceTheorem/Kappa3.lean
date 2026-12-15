import Arithmetic.ExplicitBounds.SubspaceTheorem.ImpFieldNumberImp
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
def kappa39 (f3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ f4 C₇ : ℕ → ℕ → ℕ → ℕ) (f5 : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun n d t => kappa38 (kappa37 f3 C₃ f4) C₃ C₇ (fun _ _ _ => 0) f5 n (n + 1) d t

theorem leImp_kappaKappa_powMul {f3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ f4 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {f5 : ℕ
    → ℕ}
    (hH : LeImpField f3) (hG : ImpLeImpImp4) (hE : ImpFieldNumberImp5)
    (h1 : FieldNumberFieldFin3) (h3 : FieldNumberFieldFinrank21 C₃) (he : FieldNumberFieldFinrank15 f4) (hcb :
        CommRingMatrixFin) (hdm : FieldAbsoluteValueMatrix2)
    (hdu : FieldAbsoluteValueAdd) (hw : FieldNumberFieldLt) (h7 : FieldNumberFieldFinrank13 C₇) (f6 :
        FieldNumberFieldFin12) (hn : FieldNumberFieldSubmoduleFinImp)
    (hs : FieldNumberFieldFinrank6 Cₛ) (hp : FieldNumberFieldFinrank11
        f5) : LeImpFieldNumber (kappa38Kappa37Def f3 C₃ f4 C₇ Cₛ f5) powMulAddOneDef :=
  hE _ C₃ C₇ Cₛ f5 h1 h3 h7 f6 hn hs hp (hG f3 C₃ f4 hH h3 he hcb hdm hdu hw)

theorem leImp_eq_gt_max {A : ℕ → ℕ → ℕ → ℕ → ℕ} {B : ℕ → ℕ} (h : LeImpFieldNumber A B)
    (hF : FieldNumberFieldFinImpNe) : LeImpFieldNumber3 fun n R d t => max (A n R d t) (B n) := by
  intro n R d t hn K _ _ hd L x hx hy hA T x2 x3 x4
  beta_reduce at hy hA
  have hD0 : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := (hF.2.2.2.2.2.2.1 K n R L ∅).1
  have h6 : 0 ≤ listHeight2 L := (hF.2.2.2.2.2.2.1 K n R L ∅).2.2.1
  have h8 : ((A n R d t : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) :
      ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have h9 : ((B n : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) :
      ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hB0 : (0 : ℝ) ≤ (B n : ℝ) := Nat.cast_nonneg _
  have hh : 1 + listHeight2 L ≤ oneAddListHeight2_2 L := by unfold oneAddListHeight2_2; linarith
  have h10 : 0 ≤ oneAddListHeight2_2 L := by linarith
  refine h n R d t hn K hd L x hx (fun y hy0 x5 => hy y hy0 ?_) ?_ T x2 x3 x4
  · calc affineHeight2 y ≤ (B n : ℝ) * (1 + listHeight2 L) := x5
      _ ≤ ((max (A n R d t) (B n) : ℕ) : ℝ) * oneAddListHeight2_2 L :=
        mul_le_mul h9 hh (by linarith) (hB0.trans h9)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h8 h10) hA

theorem leImp_eq_gt_max_kappaKappa_powMul {f3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ f4 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {f5 : ℕ → ℕ}
    (hH : LeImpField f3) (hG : ImpLeImpImp4) (hE : ImpFieldNumberImp5)
    (h1 : FieldNumberFieldFin3) (h3 : FieldNumberFieldFinrank21 C₃) (he : FieldNumberFieldFinrank15 f4) (hcb :
        CommRingMatrixFin) (hdm : FieldAbsoluteValueMatrix2)
    (hdu : FieldAbsoluteValueAdd) (hw : FieldNumberFieldLt) (h7 : FieldNumberFieldFinrank13 C₇) (f6 :
        FieldNumberFieldFin12) (hn : FieldNumberFieldSubmoduleFinImp)
    (hs : FieldNumberFieldFinrank6 Cₛ) (hp : FieldNumberFieldFinrank11 f5) (hF : FieldNumberFieldFinImpNe) :
    LeImpFieldNumber3 fun n R d t => max (kappa38Kappa37Def f3 C₃ f4 C₇ Cₛ f5 n R d t) (powMulAddOneDef n) :=
  leImp_eq_gt_max
    (leImp_kappaKappa_powMul hH hG hE h1 h3 he hcb hdm hdu hw h7 f6 hn hs hp) hF

theorem leImp_kappa39 {f3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ f4 C₇ : ℕ → ℕ → ℕ → ℕ} {f5 : ℕ → ℕ}
    (hH : LeImpField f3) (hG : ImpLeImpImp4) (hE : ImpFieldNumberImp2)
    (h1 : FieldNumberFieldFin3) (h3 : FieldNumberFieldFinrank21 C₃) (he : FieldNumberFieldFinrank15 f4) (hcb :
        CommRingMatrixFin) (hdm : FieldAbsoluteValueMatrix2)
    (hdu : FieldAbsoluteValueAdd) (hw : FieldNumberFieldLt) (h7 : FieldNumberFieldFinrank13 C₇) (hp :
        FieldNumberFieldFinrank11 f5)
    (hsub : FieldNumberFieldSubmodule) : LeImpDef (kappa39 f3 C₃ f4 C₇ f5) :=
  hE _ C₃ C₇ f5 h1 h3 h7 hp (hG f3 C₃ f4 hH h3 he hcb hdm hdu hw) hsub

end ExplicitBounds2.SubspaceTheorem2
