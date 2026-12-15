module

public import Arithmetic.CoreLib.Networks.Network

@[expose] public section

noncomputable section
namespace CoreLib.Networks.NSAuxEq

variable {C R A B : Type}

theorem sub_eq5 (a : Tag C) : a.sub6.sub6 = a := by simp [Tag.sub6]

theorem eq484 (r : FintypeImpTagNamespace C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) : r.aux27.aux27.N b a m = r.N b a m := by
  rw [FintypeImpMatrix.eq_sub_comp_sub_comp_transpose, FintypeImpMatrix.eq_sub_comp_sub_comp_transpose, Matrix.transpose_transpose]
  congr 1 <;> funext _ <;> exact sub_eq5 _

theorem fintypeImp34 {r : FintypeImpTagNamespace C R} {τ t₀ : R} (h : r.FintypeImpTag4 τ t₀) : r.aux27.FintypeImpTag3 τ t₀ := by
  intro ι κ _ _ b a m c
  rw [FintypeImpMatrix.eq_sub_comp_sub_comp_transpose, FintypeImpMatrix.eq_sub_comp_sub_comp_transpose]
  convert h (Tag.sub6 ∘ a) (Tag.sub6 ∘ b) m.transpose (-c) using 2 <;> funext o <;> cases o <;> rfl

theorem aux_eq13 (e : LabelledNetwork A) (c : ℝ) : (e.up c).aux27 = e.aux27.up c := rfl

theorem rescaleBy_eq_rescaleBy_mul2 (e : LabelledNetwork A) (c t : ℝ) : (e.up c).rescaleBy t = (e.rescaleBy t).up (t * c) := by
  simp only [LabelledNetwork.up, LabelledNetwork.rescaleBy, mul_add]
  rfl

theorem rescaleBy_eq_rescaleBy_mul (e : LabelledNetwork A) (s t : ℝ) : (e.rescaleBy s).rescaleBy t = e.rescaleBy (t * s) := by
  simp only [LabelledNetwork.rescaleBy, smul_smul, mul_assoc]

theorem mul_rescaleBy_eq_rescaleBy_mul_rescaleBy (e : LabelledNetwork A) (f : LabelledNetwork B) (t : ℝ) : (e.mul f).rescaleBy t = (e.rescaleBy t).mul (f.rescaleBy t) := by
  simp only [LabelledNetwork.rescaleBy, LabelledNetwork.mul, mul_add]
  congr 1 <;> funext l <;> cases l <;> rfl

theorem mul_eq_mul_add2 (e : LabelledNetwork A) (f : LabelledNetwork B) (c d : ℝ) : (e.up c).mul (f.up d) = (e.mul f).up (c + d) := by
  simp only [LabelledNetwork.up, LabelledNetwork.mul]
  congr 1
  ring

end CoreLib.Networks.NSAuxEq
