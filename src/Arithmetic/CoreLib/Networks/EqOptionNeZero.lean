module

public import Arithmetic.CoreLib.Networks.EqOptionTrivObjEqvEq
public import Arithmetic.CoreLib.Networks.UnitEqGtPiProdFin

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSAddOneMul2

variable {F : Flat} {I : Finset BitIdx} {x : VarPath BitIdx} {j : ℕ}

theorem nonempty_cMFieldProperties (I : Finset BitIdx) : ∀ᶠ j in (hyperfilterDefFinsetBit : Filter ℕ), Nonempty (CMFieldProperties I j) :=
  ((eventually_ge_atTop #I).mono fun _ => CMFieldProperties.nonempty6).filter_mono Nat.hyperfilter_le_atTop

theorem eqOption_ne_zero [Nonempty (CMFieldProperties I j)] (x : VarPath BitIdx) : ∃ ω, (eqOptionExistsMemAbbrev I j x).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty (CMFieldProperties I j)›
  refine ⟨ω, fun h => ?_⟩
  have h1 : (eqOptionExistsMemAbbrev I j x).T ω (Option.rec ω fun e => ω.fn225 (x e)) = 0 := congrFun h _
  simp [eqOptionExistsMemAbbrev, eqOptionEqRecCMFieldProperties] at h1

theorem tendsto_eq_gt_eqOption_rescaleBy_field_atTop (I : Finset BitIdx) (x : VarPath BitIdx) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun j => ((eqOptionExistsMemAbbrev I j x).rescaleBy a).field23) atTop (𝓝 0) := by
  simpa only [LabelledNetwork.rescaleBy_field_eq_mul _ ha, mul_zero] using (tendsto_eq_gt_eqOption_field_atTop_zero I x).const_mul a

theorem tendsto_eq_gt_paired2 (hF : F.Pred35) (hx : x.IsTame) (fn94 : OneGeZero F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    Tendsto (fun j => (paired s (LabelledNetwork.eqEq8 _) ((eqOptionExistsMemAbbrev I j x).rescaleBy (s * a))).ex F s) hyperfilterDefFinsetBit
      (𝓝 (Real.exp (a ^ 2 * field41 I x ^ 2 / 2))) := by
  refine (fn94.one a ha).congr fun j => ?_
  have h := Network.rescaleBy_mul_eq F (G := 1) hF (paired 1 (LabelledNetwork.eqEq8 _) ((eqOptionExistsMemAbbrev I j x).rescaleBy a)) hs
  rw [← paired_mul_rescaleBy_eq, eqEq_rescaleBy_eq_eqEq2, rescaleBy_eq_rescaleBy_mul, mul_one] at h
  rw [h]
  exact le_antisymm (Network.Eq16.le257 F (paired2 (LabelledNetwork.Eq16.aux37 _) (eqOption_aux_eqv_eqOption_rescaleBy hx ha).1) one_pos)
    (Network.Eq16.le257 F (paired2 (LabelledNetwork.Eq16.aux37 _) (eqOption_aux_eqv_eqOption_rescaleBy hx ha).2) one_pos)

theorem tendsto_eq_gt_paired_eqEq_eqOption_rescaleBy (hF : F.Pred35) (hx : x.IsTame) (fn94 : OneGeZero F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    Tendsto (fun j => (paired s (LabelledNetwork.eqEq8 _) ((eqOptionExistsMemAbbrev I j x).rescaleBy (s * a))).fn243 F) hyperfilterDefFinsetBit
      (𝓝 (s * (a ^ 2 * field41 I x ^ 2 / 2))) := by
  have h := ((tendsto_eq_gt_paired2 hF hx fn94 hs ha).log (Real.exp_pos _).ne').const_mul s
  rw [Real.log_exp] at h
  refine h.congr' ((nonempty_cMFieldProperties I).mono fun j hj => ?_)
  beta_reduce
  rw [eq_exp_div2 F (paired_eqEq_ne_zero s (by exact eqOption_ne_zero x)), Real.log_exp, mul_div_cancel₀ _ hs.ne']

theorem tendsto_eq_gt_unitEq_eqOption_rescaleBy_mul (hF : F.Pred35) (hx : x.IsTame) (fn94 : OneGeZero F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (β : ℝ) : Tendsto (fun j => (unitEqGt s ((eqOptionExistsMemAbbrev I j x).rescaleBy (s * a)) (s * β)).ex F s) hyperfilterDefFinsetBit
      (𝓝 (integralExpMax (a * field41 I x) β 0)) := by
  refine (fn94.two a ha β).congr fun j => ?_
  have h := eqGt_mul_eq_gt F hF hs 1 1 (fun _ : Unit => LabelledNetwork.eqEq8 _)
    (fun o : Bool => if o then ((eqOptionExistsMemAbbrev I j x).rescaleBy a).up β else LabelledNetwork.eqEq8 _) fun _ _ => 1
  simp only [apply_ite (LabelledNetwork.rescaleBy · s), eqEq_rescaleBy_eq_eqEq2, rescaleBy_eq_rescaleBy_mul3, rescaleBy_eq_rescaleBy_mul, mul_one] at h
  rw [unitEqGt, h]
  refine le_antisymm (Network.Eq16.le257 F (eqGt38 (fun _ => LabelledNetwork.Eq16.aux37 _) (fun o => ?_) _) one_pos)
    (Network.Eq16.le257 F (eqGt38 (fun _ => LabelledNetwork.Eq16.aux37 _) (fun o => ?_) _) one_pos)
  · cases o
    · exact LabelledNetwork.Eq16.aux37 _
    · exact (eqOption_aux_eqv_eqOption_rescaleBy hx ha).1.up le_rfl
  · cases o
    · exact LabelledNetwork.Eq16.aux37 _
    · exact (eqOption_aux_eqv_eqOption_rescaleBy hx ha).2.up le_rfl

end CoreLib.Networks.NSAddOneMul2
