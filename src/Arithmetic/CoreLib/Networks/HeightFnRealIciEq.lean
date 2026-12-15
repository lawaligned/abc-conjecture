module

public import Arithmetic.CoreLib.Networks.RelSupEqGtZeroAddZero
public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports
public import Arithmetic.CoreLib.ModularVal.SpreadEqAddSub
public import Arithmetic.CoreLib.RFiltration.StepLeStep

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks.NSAntiAntitoneEq

section len
variable {M : LatticeSystemStrictFintypeSubRel.{0} ℚ}

theorem rel_add_rel_eq_rel_add_rel {A B K : M.toLatticeSystem.Sub Unit} (hA : K ≤ A) (hB : K ≤ B) :
    M.rel (A ⊔ B) K + M.rel (A ⊓ B) K = M.rel A K + M.rel B K := by
  rw [M.rel_add hB le_sup_right, M.rel_add (le_inf hA hB) (inf_le_left : A ⊓ B ≤ A), M.rel_eq_rel8, M.fintypeSubRelEqRel]
  ring

theorem rel_le_rel_add_rel5 (A B S : M.toLatticeSystem.Sub Unit) : M.rel (A ⊔ B) S ≤ M.rel A S + M.rel B S := by
  refine (M.rel_le_rel_add_rel _ (S ⊔ B) _).trans (add_le_add (M.rel_le_rel4 A S B) ?_)
  rw [M.rel_eq_rel11]

variable {A B S T : M.toLatticeSystem.Sub Unit} (W : Zero3 M A B)

theorem field131 (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.N.rel (W.read Unit S) (W.read Unit T) = M.rel S T :=
  W.field131 Unit S T (by rwa [LatticeSystem.Sub.pow_unit_eq2]) (by rwa [LatticeSystem.Sub.pow_unit_eq2]) (by rwa [LatticeSystem.Sub.pow_unit_eq2])
    (by rwa [LatticeSystem.Sub.pow_unit_eq2])

theorem field130 (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.read Unit (S ⊓ T) = W.read Unit S ⊓ W.read Unit T :=
  W.field130 Unit S T (by rwa [LatticeSystem.Sub.pow_unit_eq2]) (by rwa [LatticeSystem.Sub.pow_unit_eq2]) (by rwa [LatticeSystem.Sub.pow_unit_eq2])
    (by rwa [LatticeSystem.Sub.pow_unit_eq2])

theorem read_unit_eq_rel (hS : B ≤ S) (hS' : S ≤ A) : val (W.read Unit S) = (M.rel S B).toReal := by
  have bot : W.read Unit B = ⊥ := by simpa only [LatticeSystem.Sub.pow_unit_eq2] using W.fintypeReadPowEqBot Unit
  rw [FinSystem.eq_dimOf, FinSystem.dimOf, ← bot, field131 W hS hS' le_rfl (hS.trans hS')]

theorem totalOf_sub_unit_eq (h : B ≤ A) : totalOf (W.N.Sub Unit) = (M.rel A B).toReal := by
  have top : W.read Unit A = ⊤ := by simpa only [LatticeSystem.Sub.pow_unit_eq2] using W.fintypeReadPow Unit
  rw [totalOf, ← top, read_unit_eq_rel W h le_rfl]

theorem le125 (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A)
    (h : W.read Unit S ≤ W.read Unit T) : S ≤ T :=
  M.strict (by rw [← field131 W hS hS' hT hT', W.N.rel2 h])

end len

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : FintypeImpTagNamespace E E}

section order
variable (ρ : ZeroImpSubUnitImp r)

theorem zero_le21 (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.eq7 e b a :=
  (ρ.isGLB_abs_exists_ge_zero_eq_sub _ _ _ _).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

theorem zero_le_smul_sub (e : E) (b c : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ρ.eq7 e b ⟨0, c⟩ ≤ ρ.U ⟨y • e, c - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa [fn201] using (ρ.isGLB_abs_exists_ge_zero_eq_sub ⟨0, 0⟩ (fn201 0 e) c b).1 ⟨y, hy, rfl⟩

theorem zero_le_zero6 (e : E) (b c : ℝ) : ρ.eq7 e b ⟨0, c⟩ ≤ ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using zero_le_smul_sub ρ e b c le_rfl

theorem zero_add_le_zero (e : E) (b c : ℝ) : ρ.eq7 e b ⟨0, c + b⟩ ≤ ρ.U ⟨e, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using zero_le_smul_sub ρ e b (c + b) zero_le_one

theorem zero_le_zero7 (e : E) {b b' c c' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) : ρ.eq7 e b ⟨0, c⟩ ≤ ρ.eq7 e b' ⟨0, c'⟩ :=
  ρ.zero_le_zero8 _ _ hc hb

theorem eq_smul_eq_smul_eq (e : E) {y : ℝ} (hy : 0 < y) (b c : ℝ) : ρ.eq7 (y • e) (y * b) ⟨0, c⟩ = ρ.eq7 e b ⟨0, c⟩ := by
  refine (ρ.isGLB_abs_exists_ge_zero_eq_sub _ _ _ _).unique ?_
  convert ρ.isGLB_abs_exists_ge_zero_eq_sub ⟨0, 0⟩ (fn201 0 e) c b using 1
  ext A
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z * y, mul_nonneg hz hy.le, by simp only [fn201, smul_smul, mul_assoc]⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z / y, div_nonneg hz hy.le, ?_⟩
    simp only [fn201, smul_smul, ← mul_assoc, div_mul_cancel₀ z hy.ne']

def theorem3 (e : E) (b : ℝ) : ℝ := (ρ.M.rel (ρ.eq7 e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal

theorem zero_le_theorem (e : E) (b : ℝ) : 0 ≤ theorem3 ρ e b := ENNReal.toReal_nonneg

abbrev zero2 : Type 1 := Zero3 ρ.M (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)

end order

variable (h : FintypeImpTagImpTag r) (ρ : ZeroImpSubUnitImp r)
include h

theorem rel_zero_eq_ofReal_exp_add_norm (ξ : E) (c : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (Real.exp (c + ‖ξ‖ ^ 2 / 2)) := by
  rw [ρ.M.rel_eq_rel8, ρ.rel_eq2, h.oneOne_eq2, sub_zero, sub_zero]

theorem rel_zero_eq_one : ρ.M.rel (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = 1 := by simp [rel_zero_eq_ofReal_exp_add_norm h]

theorem nonempty_zero : Nonempty (zero2 ρ) := aux440 _ _ _ le_sup_right (by simp [rel_zero_eq_one h])

theorem rel_ne8 (e : E) (b c : ℝ) : ρ.M.rel (ρ.eq7 e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [rel_zero_eq_ofReal_exp_add_norm h]; exact ENNReal.ofReal_ne_top) (ρ.M.rel_le_rel7 (zero_le_zero6 ρ e b c) _)

theorem ofReal_theorem_eq_rel (e : E) (b : ℝ) : ENNReal.ofReal (theorem3 ρ e b) = ρ.M.rel (ρ.eq7 e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) :=
  ENNReal.ofReal_toReal (rel_ne8 h ρ e b 0)

theorem antitone_theorem (e : E) : Antitone (theorem3 ρ e) := fun _ _ hb =>
  ENNReal.toReal_mono (rel_ne8 h ρ e _ 0) (ρ.M.rel_le_rel7 (zero_le_zero7 ρ e le_rfl hb) _)

theorem theorem_le_one (e : E) (b : ℝ) : theorem3 ρ e b ≤ 1 := by
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← rel_zero_eq_one h ρ]
  exact ρ.M.rel_le_rel7 (zero_le_zero6 ρ _ _ _) _

theorem mul_le2 (e : E) (b : ℝ) : theorem3 ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b) := by
  have := ρ.M.rel_le_rel7 (zero_add_le_zero ρ e b (-b)) (ρ.K ⟨0, 0⟩)
  rw [neg_add_cancel, rel_zero_eq_ofReal_exp_add_norm h, add_comm, Real.exp_add] at this
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) this

private theorem theorem_add_theorem_eq (e : E) (b b' : ℝ) : theorem3 ρ e b + theorem3 ρ (-e) b' =
    (ρ.M.rel (ρ.eq7 e b ⟨0, 0⟩ ⊔ ρ.eq7 (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) +
      ρ.M.rel (ρ.eq7 e b ⟨0, 0⟩ ⊓ ρ.eq7 (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal := by
  rw [rel_add_rel_eq_rel_add_rel (zero_le21 ρ _ _ _) (zero_le21 ρ _ _ _),
    ENNReal.toReal_add (rel_ne8 h ρ _ _ _) (rel_ne8 h ρ _ _ _), theorem3, theorem3]

theorem one_le_theorem_add (e : E) (b : ℝ) : 1 ≤ theorem3 ρ e b + theorem3 ρ (-e) (-b) := by
  rw [theorem_add_theorem_eq h, h.eq404, rel_zero_eq_one h, ENNReal.toReal_add ENNReal.one_ne_top
    (ne_top_of_le_ne_top (rel_ne8 h ρ _ _ _) (ρ.M.rel_le_rel7 inf_le_left _))]
  simp

theorem theorem_add_theorem_sub (e : E) {b b' : ℝ} (hb : b' < b) : theorem3 ρ e b + theorem3 ρ (-e) (-b') ≤ 1 := by
  have indep : ρ.eq7 e b ⟨0, 0⟩ ⊓ ρ.eq7 (-e) (-b') ⟨0, 0⟩ ≤ ρ.K ⟨0, 0⟩ := by
    simpa using h.sup_eq_gt_sup ρ e hb (fun _ : Unit => ⟨0, 0⟩) (fun _ : Unit => ⟨0, 0⟩)
  rw [theorem_add_theorem_eq h, ρ.M.rel2 indep, add_zero]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← rel_zero_eq_one h ρ]
  exact ρ.M.rel_le_rel7 (sup_le (zero_le_zero6 ρ _ _ _) (zero_le_zero6 ρ _ _ _)) _

theorem one_sub_theorem_le (e : E) (b : ℝ) : 1 - theorem3 ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp b := by
  have h₁ := one_le_theorem_add h ρ e b
  have h₂ := mul_le2 h ρ (-e) (-b)
  rw [norm_neg, neg_neg] at h₂
  linarith

variable {ρ} (W : zero2 ρ)

theorem totalOf_sub_unit_eq_one : totalOf (W.N.Sub Unit) = 1 := by rw [totalOf_sub_unit_eq W le_sup_right, rel_zero_eq_one h, ENNReal.toReal_one]

omit h in
theorem read_unit_zero_eq_theorem (e : E) (b : ℝ) : val (W.read Unit (ρ.eq7 e b ⟨0, 0⟩)) = theorem3 ρ e b :=
  read_unit_eq_rel W (zero_le21 ρ _ _ _) (zero_le_zero6 ρ _ _ _)

omit h in
private theorem antitone_eq_gt_read (e : E) : Antitone fun b => W.read Unit (ρ.eq7 e b ⟨0, 0⟩) :=
  fun _ _ hb => (W.read Unit).mono (zero_le_zero7 ρ e le_rfl hb)

private theorem read_unit_zero_eq (e : E) (b : ℝ) :
    W.read Unit (ρ.eq7 e b ⟨0, 0⟩) = ⨅ b' ∈ Iio b, W.read Unit (ρ.eq7 e b' ⟨0, 0⟩) := by
  refine le_antisymm (le_iInf₂ fun b' hb => antitone_eq_gt_read W e (le_of_lt hb)) ?_
  obtain ⟨S, hS, hS', eq⟩ := W.surj Unit (⨅ b' ∈ Iio b, W.read Unit (ρ.eq7 e b' ⟨0, 0⟩))
  rw [LatticeSystem.Sub.pow_unit_eq2] at hS hS'
  refine eq ▸ (W.read Unit).mono ((ρ.isGLB_abs_exists_lt_eq_zero h.struct _ _ _ _).2 ?_)
  rintro _ ⟨b', hb, rfl⟩
  exact le125 W hS hS' (zero_le21 ρ e b' ⟨0, 0⟩) (zero_le_zero6 ρ _ _ _) (eq ▸ iInf₂_le b' hb)

private theorem iSup_read_unit_zero (e : E) : ⨆ b, W.read Unit (ρ.eq7 e b ⟨0, 0⟩) = ⊤ := by
  refine ValLattice.eq_top8 ?_
  have lim : Tendsto (fun b => 1 - Real.exp (‖e‖ ^ 2 / 2) * Real.exp b) atBot (𝓝 1) := by
    simpa using (Real.tendsto_exp_atBot.const_mul (Real.exp (‖e‖ ^ 2 / 2))).const_sub 1
  rw [totalOf_sub_unit_eq_one h]
  refine le_of_tendsto' lim fun b => le_trans ?_ (ModularVal.le212 (le_iSup _ b))
  rw [read_unit_zero_eq_theorem]
  linarith [one_sub_theorem_le h ρ e b]

private theorem iInf_read_unit_zero (e : E) : ⨅ b, W.read Unit (ρ.eq7 e b ⟨0, 0⟩) = ⊥ := by
  refine ValLattice.eq_bot10 ?_
  have lim : Tendsto (fun b => Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp (‖e‖ ^ 2 / 2))
  refine ge_of_tendsto' lim fun b => le_trans (ModularVal.le212 (iInf_le _ b)) ?_
  rw [read_unit_zero_eq_theorem]
  exact mul_le2 h ρ e b

omit h in
private theorem integrableOn_eq_gt_mul_exp_sub_ioi (C : ℝ) : IntegrableOn (fun a : ℝ => a * (C * Real.exp (-a))) (Ioi 0) := by
  have := (Real.GammaIntegral_convergent (s := 2) two_pos).const_mul C
  refine IntegrableOn.congr_fun this (fun a _ => ?_) measurableSet_Ioi
  norm_num
  ring

private theorem integrableOn_eq_gt_mul_theorem_ioi_zero (e : E) : IntegrableOn (fun a => a * theorem3 ρ e a) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_eq_gt_mul_exp_sub_ioi (Real.exp (‖e‖ ^ 2 / 2)))
    (measurable_id.mul (antitone_theorem h ρ e).measurable).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (zero_le_theorem ρ e a))]
  exact mul_le_mul_of_nonneg_left (mul_le2 h ρ e a) (le_of_lt ha)

private theorem integrableOn_eq_gt_mul_one_sub_theorem (e : E) : IntegrableOn (fun a => a * (1 - theorem3 ρ e a)) (Iio 0) := by
  have int : IntegrableOn (fun a : ℝ => -a * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp a)) (Iio 0) := by
    simpa using (integrableOn_eq_gt_mul_exp_sub_ioi (Real.exp (‖e‖ ^ 2 / 2))).comp_neg
  refine Integrable.mono' int
    (measurable_id.mul ((antitone_theorem h ρ e).measurable.const_sub 1)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
  rw [norm_mul, Real.norm_of_nonpos (le_of_lt ha), Real.norm_of_nonneg (sub_nonneg.2 (theorem_le_one h ρ e a))]
  exact mul_le_mul_of_nonneg_left (one_sub_theorem_le h ρ e a) (neg_nonneg.2 (le_of_lt ha))

theorem antiAntitone_eq_gt2 (e : E) : AntiAntitoneStep fun b => W.read Unit (ρ.eq7 e b ⟨0, 0⟩) where
  anti := antitone_eq_gt_read W e
  left := read_unit_zero_eq h W e
  top := iSup_read_unit_zero h W e
  bot := iInf_read_unit_zero h W e
  integrableOnEqGtMulStep := by simpa only [read_unit_zero_eq_theorem] using integrableOn_eq_gt_mul_theorem_ioi_zero h e
  integrableOnEqGtMulTotalOf := by simpa only [read_unit_zero_eq_theorem, totalOf_sub_unit_eq_one h] using integrableOn_eq_gt_mul_one_sub_theorem h e

def heightFn (e : E) : RFiltration (W.N.Sub Unit) := RFiltration.ofData _ (antiAntitone_eq_gt2 h W e)

theorem heightFn_step_eq_read (e : E) (b : ℝ) : (heightFn h W e).step b = W.read Unit (ρ.eq7 e b ⟨0, 0⟩) := rfl

theorem heightFn_real_ici_eq (e : E) (b : ℝ) : (heightFn h W e).lawOn.real (Ici b) = theorem3 ρ e b := by
  rw [RFiltration.real_ici_eq_step, heightFn_step_eq_read, read_unit_zero_eq_theorem]

instance (e : E) : IsProbabilityMeasure (heightFn h W e).lawOn :=
  isProbabilityMeasure_iff_real.2 (by rw [RFiltration.real_univ_eq_totalOf, totalOf_sub_unit_eq_one h])

instance (ξ η : E) : IsProbabilityMeasure (RFiltration.joint (heightFn h W ξ) (heightFn h W η)) :=
  isProbabilityMeasure_iff_real.2 (by rw [RFiltration.joint_real_univ_eq, totalOf_sub_unit_eq_one h])

end CoreLib.Networks.NSAntiAntitoneEq
