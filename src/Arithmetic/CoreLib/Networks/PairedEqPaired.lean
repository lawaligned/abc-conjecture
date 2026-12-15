module

public import Arithmetic.CoreLib.Networks.FintypeImp
public import Arithmetic.CoreLib.Networks.RescaleByOneDiv

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSAux5

variable {A B ι κ : Type} {F F' : Flat} {s G : ℝ}

theorem zeroSub_eq (p : Plane) : zeroSubOne (zeroSubOne p) = p := by
  ext i
  fin_cases i <;> simp [zeroSubOne]

theorem zeroSub_smul_eq_smul (t : ℝ) (p : Plane) : zeroSubOne (t • p) = t • zeroSubOne p := by
  ext i
  fin_cases i <;> simp [zeroSubOne]

theorem aux_eq8 (e : LabelledNetwork A) : e.aux27.aux27 = e :=
  congrArg (fun d => { e with d := d }) (funext fun l => zeroSub_eq (e.d l))

theorem rescaleBy_aux_eq_rescaleBy (e : LabelledNetwork A) (t : ℝ) : (e.rescaleBy t).aux27 = e.aux27.rescaleBy t :=
  congrArg (fun d => { e.rescaleBy t with d := d }) (funext fun l => zeroSub_smul_eq_smul t (e.d l))

theorem mul_aux_eq_mul (e : LabelledNetwork A) (f : LabelledNetwork B) : (e.mul f).aux27 = e.aux27.mul f.aux27 := by
  have hd : (e.mul f).aux27.d = (e.aux27.mul f.aux27).d := by
    funext l
    rcases l with l | l <;> rfl
  exact congrArg (fun d => { e.mul f with d := d }) hd

theorem zero_eq13 (e : LabelledNetwork A) : e.up 0 = e := congrArg (fun w => { e with field7 := w }) (add_zero e.field7)

theorem eqv10 (e : LabelledNetwork A) : e.Eqv e := ⟨LabelledNetwork.Eq16.aux37 e, LabelledNetwork.Eq16.aux37 e⟩

theorem eqv4 {e e' : LabelledNetwork A} (h : e.Eqv e') : e'.Eqv e := ⟨h.2, h.1⟩

theorem eqv3 {e e' e'' : LabelledNetwork A} (h : e.Eqv e') (h' : e'.Eqv e'') : e.Eqv e'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

theorem eqv8 {e e' : LabelledNetwork A} (h : e.Eqv e') (c : ℝ) : (e.up c).Eqv (e'.up c) := ⟨h.1.up le_rfl, h.2.up le_rfl⟩

theorem eqv_aux2 {e e' : LabelledNetwork A} (h : e.Eqv e') : e.aux27.Eqv e'.aux27 := ⟨h.1.aux27, h.2.aux27⟩

theorem mul_eqv_mul {e e' : LabelledNetwork A} {f f' : LabelledNetwork B} (h : e.Eqv e') (h' : f.Eqv f') : (e.mul f).Eqv (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem eqvEq3 {e : LabelledNetwork A} (h : e.EqvEqEqLabelledNetwork) : e.aux27.EqvEqEqLabelledNetwork := eqv3 (eqv_aux2 h) LabelledNetwork.eqEq_eqvEq

theorem paired_eq_paired (hG : 0 < G) {t t' u u' : LabelledNetwork A} (ht : t.Eqv t') (hu : u.Eqv u') :
    (paired s t u).ex F G = (paired s t' u').ex F G :=
  le_antisymm ((paired2 ht.1 hu.1).le257 F hG) ((paired2 ht.2 hu.2).le257 F hG)

theorem eqGt_eq_eqGt6 (hG : 0 < G) {b b' : κ → LabelledNetwork A} {a a' : ι → LabelledNetwork A} (hb : ∀ k, (b k).Eqv (b' k))
    (ha : ∀ i, (a i).Eqv (a' i)) (m : Matrix κ ι ℚ) : (eqGt20 s b a m).ex F G = (eqGt20 s b' a' m).ex F G :=
  le_antisymm ((eqGt38 (fun k => (hb k).1) (fun i => (ha i).1) m).le257 F hG)
    ((eqGt38 (fun k => (hb k).2) (fun i => (ha i).2) m).le257 F hG)

theorem paired_aux_eq_paired (hm : StructPlaneEq F F') (t u : LabelledNetwork A) : (paired s t u.aux27).ex F G = (paired s u t.aux27).ex F' G := by
  rw [← eqGt_unit_eq_gt, ← eqGt_unit_eq_gt, eqGt_eq_eqGt_eq_gt_aux_eq hm, Matrix.transpose_one]
  simp only [aux_eq8]

theorem paired_le_paired_eqEq (hG : 0 < G) {τ : LabelledNetwork A} (hτ : τ.mul2 F ≤ 0) (u : LabelledNetwork A) :
    (paired s τ u).ex F G ≤ (paired s (LabelledNetwork.eqEq8 A) u).ex F G := by
  have h6 : ((paired 0 τ (LabelledNetwork.eqEq8 A)).shift !₂[0, s]).ex F G ≤ 1 := by
    unfold Network.ex
    split_ifs with h
    · exact zero_le_one
    · rw [Network.shift_eq3 F (paired 0 τ (LabelledNetwork.eqEq8 A)) h]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hτ hG.le)
  refine ((paired_eqEq_mul_paired s τ u).le257 F hG).trans ?_
  rw [Network.mul_eq_mul7]
  exact mul_le_of_le_one_right (Network.zero_le14 F G _) h6

theorem tendsto_filter2 {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) :
    Tendsto Prod.snd (fn213 𝒟 𝒱 : Filter (D × S)) 𝒱 :=
  fun _ hp => filter_iff_filter.2 (Eventually.of_forall fun _ => hp)

theorem hyperfilterDef_filter_le_atTop2 : (hyperfilterDefFinsetBit : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

variable {C R : Type} (r : FintypeImpTagNamespace C R)

theorem oneOne_zero_eq_oneOne (c : C) (k : R) : r.aux27.one_one ⟨c, 0⟩ ⟨k, 0⟩ = r.one_one ⟨k, 0⟩ ⟨c, 0⟩ := by
  simp only [FintypeImpMatrix.one_one, FintypeImpMatrix.eq_sub_comp_sub_comp_transpose, Matrix.transpose_one, Function.comp_def, Tag.sub6, neg_zero]

end CoreLib.Networks.NSAux5
