module

public import Arithmetic.CoreLib.ModP.FintypeSubApp
public import Arithmetic.CoreLib.RFiltration.StepLeStepAdd
public import Arithmetic.CoreLib.RFiltration.DistAuxEqAbs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSEq10
open MetricCone Convexity

section Lattice
variable {L : Type*} [ValLattice L]

def StepEqTopOrStep (z b : RFiltration L) : Prop := ∀ a, z.step a = ⊤ ∨ z.step a = ⊥ ∨ ∃ t, z.step a = b.step t

theorem stepEq_aux (A : ℝ≥0) (x : RFiltration L) : StepEqTopOrStep (x.aux11 A) x := fun a => by
  rw [RFiltration.aux_step_eq_le]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨a, rfl⟩), .inr (.inl rfl)]

theorem StepEqTopOrStep.pred5 {z b n n' : RFiltration L} (h : StepEqTopOrStep z b) (hn : RFiltration.Opposite n n') (hb : RFiltration.Pred64 n n' b) :
    RFiltration.Pred64 n n' z := fun a => by
  rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [hn.pred_bot_and_pred_top_and_supClosed.2.1, hn.pred_bot_and_pred_top_and_supClosed.1, hb t]

theorem pred15 {z z' : RFiltration L} (h : RFiltration.Opposite z z') {A : L}
    (hA : ∀ a, A ≤ z.step a ∨ z.step a ≤ A) : RFiltration.Pred37 z z' A := by
  refine (h.pred_iff2 A).2 fun a ha => ?_
  rcases hA a with le | le
  · rw [inf_eq_left.2 le, sup_eq_left.2 inf_le_left]
  · rw [inf_eq_right.2 le, inf_comm A, ← sup_inf_assoc_of_le _ le, (h.isCompl5 ha).sup_eq_top, top_inf_eq]

theorem step_add_le_step_and_step_le {x : RFiltration L} {B : ℝ} (hx : RFiltration.Eq5 x B) (y : RFiltration L) (s : ℝ) :
    y.step (s + B) ≤ (x ⊞₂ y).step s ∧ (x ⊞₂ y).step s ≤ y.step (s - B) := by
  constructor
  · have := RFiltration.step_le_step_add x y (-B) (s + B)
    rwa [hx.low _ le_rfl, top_inf_eq, show -B + (s + B) = s by ring] at this
  · refine RFiltration.step_le_step3 (z := y.aux30 B) (fun a b => ?_) s
    rcases le_or_gt a B with le | lt
    · exact inf_le_right.trans (y.anti (by linarith))
    · rw [hx.high a lt, bot_inf_eq]
      exact bot_le

theorem eq501 {z z' w : RFiltration L} (h : RFiltration.Opposite z z') (hw : RFiltration.Opposite z w) (hk : RFiltration.Pred64 z z' w) : w = z' :=
  h.aux340 hk h.pred81 ((eq70 _ _).trans (hw.trans ((eq70 _ _).trans h).symm))

theorem dist_eq_dist7 {b b' z z' : RFiltration L} (hb : RFiltration.Opposite b b') (hz : RFiltration.Opposite z z') (h : RFiltration.Pred64 b b' z')
    (h' : RFiltration.Pred64 z z' b) : dist z' b' = dist z b := by
  have h₁ := (hb.eq_pred_iff _).1 h
  have h₂ := (hz.eq_pred_iff _).1 h'
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_pow_eq_pow_add, dist_pow_eq_pow_add, (nrm_eq_nrm_and hb).1, (nrm_eq_nrm_and hz).1, inner__eq_inner_ z b]
  rw [inner__eq_inner_ b z'] at h₂
  linarith

theorem smul_aux_mul_eq_smul_aux {k : ℝ≥0} (hk : k ≠ 0) (A : ℝ≥0) (x : RFiltration L) : (k • x).aux11 (k * A) = k • x.aux11 A := by
  have pos : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
  ext a
  rw [RFiltration.smul_step_step hk, RFiltration.aux_step_eq_le, RFiltration.aux_step_eq_le, RFiltration.smul_step_step hk]
  exact if_congr (by rw [div_le_iff₀' pos, NNReal.coe_mul, mul_neg]) rfl
    (if_congr (by rw [div_le_iff₀' pos, NNReal.coe_mul]) rfl rfl)
end Lattice

variable {K : Type} [Field K] {M N : FinSystem.{0} K}

theorem StepEqTopOrStep.inner__unit_eq_inner_8 (d : FinSystem.FintypeSubImp M N) {x b z : M.F} (h : StepEqTopOrStep z b)
    (hx : inner_ (d.unit2 x) (d.unit2 b) ≤ inner_ x b) : inner_ (d.unit2 x) (d.unit2 z) = inner_ x z := by
  have law : RFiltration.joint (d.unit2 x) (d.unit2 b) = RFiltration.joint x b := RFiltration.joint_pushforward_eq_joint _ _ _ hx
  have h6 : RFiltration.joint (d.unit2 x) (d.unit2 z) = RFiltration.joint x z := RFiltration.joint_eq _ _ fun s t => by
    rw [RFiltration.joint_real_ici_eq_step, d.step_eq_step13, d.step_eq_step13]
    rcases h t with e | e | ⟨r, e⟩ <;> rw [e]
    · rw [d.top_eq, inf_top_eq, inf_top_eq]
      exact (d.dimOfEqDimOf Unit _).symm
    · rw [d.bot_eq_bot, inf_bot_eq, inf_bot_eq, ValLattice.val_bot, ValLattice.val_bot]
    · rw [← RFiltration.joint_real_ici_eq_step, ← law, RFiltration.joint_real_ici_eq_step, d.step_eq_step13, d.step_eq_step13]
  rw [RFiltration.inner__eq, RFiltration.inner__eq, h6]

theorem StepEqTopOrStep.eq54 (d : FinSystem.FintypeSubImp M N) {b z : M.F} (h : StepEqTopOrStep z b) : StepEqTopOrStep (d.unit2 z) (d.unit2 b) := fun a => by
  rw [d.step_eq_step13]
  rcases h a with e | e | ⟨r, e⟩ <;> rw [e]
  exacts [.inl (d.top_eq Unit), .inr (.inl d.bot_eq_bot), .inr (.inr ⟨r, rfl⟩)]

theorem opposite_unit4 (d : FinSystem.FintypeSubImp M N) {x x' : M.F} (h : RFiltration.Opposite x x') (e : inner_ (d.unit2 x) (d.unit2 x') ≤ inner_ x x') :
    RFiltration.Opposite (d.unit2 x) (d.unit2 x') :=
  eq_zero49 (by rw [d.nrm_unit_eq_nrm4, d.nrm_unit_eq_nrm4, (nrm_eq_nrm_and h).1]) (by rw [d.nrm_unit_eq_nrm4, ← (nrm_eq_nrm_and h).2.1]; exact e)

section Eq8
variable {c : FinSystem.FintypeSubImp M N} {V : M.F} {V' : N.F} (h : FinSystem.OppositeInner_Eq c V V')
include h

theorem opposite_unit_and_pred_unit_and_pred {x x' : M.F} (ho : RFiltration.Opposite x x') (hk : RFiltration.Pred64 x x' V) : RFiltration.Opposite (c.unit2 x) (c.unit2 x') ∧
    RFiltration.Pred64 (c.unit2 x) (c.unit2 x') (c.unit2 V) ∧ RFiltration.Pred64 (c.unit2 x) (c.unit2 x') V' := by
  have zero : x ⊞₂ x' = 0 := ho
  have opposite2 : RFiltration.Opposite (c.unit2 x) (c.unit2 x') :=
    c.opposite_unit2 ho (h.eq497 (by rw [zero, inner__zero_eq_zero3, (ho.eq_pred_iff _).1 hk]))
  have aux25 := (pred_unit_and_inner_ c opposite2 hk).1
  refine ⟨opposite2, aux25, (opposite2.eq_pred_iff _).2 ?_⟩
  have h₁ := (h.opposite2.eq_pred_iff _).1 (h.pred5 x)
  have h₂ := (h.opposite2.eq_pred_iff _).1 (h.pred5 x')
  have h₃ := (opposite2.eq_pred_iff _).1 aux25
  rw [inner__eq_inner_ V', inner__eq_inner_ V']
  rw [inner__eq_inner_ (c.unit2 V), inner__eq_inner_ (c.unit2 V)] at h₃
  linarith

theorem unit_eq5 {W : M.F} (ho : RFiltration.Opposite V W) : c.unit2 W = V' :=
  eq501 h.opposite2 (opposite_unit_and_pred_unit_and_pred h ho ho.pred87).1 (h.pred5 W)
end Eq8

end CoreLib.ModP.NSEq10
