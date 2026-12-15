module

public import Arithmetic.CoreLib.RFiltration.IntegralOneMulJointTheorem

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace RFiltration.NSAuxAverageEq
variable {L : Type*} [ValLattice L]

theorem step_le_aux_step (x y : RFiltration L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (aux16 x y).step (a + b) := by
  rw [eq277]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem sum_le7 {x y z : RFiltration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) : aux16 x y ≤ z := fun c => by
  rw [eq277, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem aux_le_aux3 {x x' y y' : RFiltration L} (h : x ≤ x') (h' : y ≤ y') : aux16 x y ≤ aux16 x' y' :=
  sum_le7 fun a b => (inf_le_inf (h a) (h' b)).trans (step_le_aux_step x' y' a b)

theorem aux_const_eq_aux (x : RFiltration L) (c : ℝ) : aux16 x (const c) = x.aux30 c := by
  refine le_antisymm (sum_le7 fun a b => ?_) fun a => ?_
  · rcases le_or_gt b c with h | h
    · exact inf_le_left.trans (x.anti (by linarith))
    · rw [const_rFiltration_step_eq h, inf_bot_eq]; exact bot_le
  · have := step_le_aux_step x (const c) (a - c) c
    rwa [const_rFiltration_step_eq_top le_rfl, inf_top_eq, sub_add_cancel] at this

theorem aux_le_aux6 (x y : RFiltration L) (c : ℝ) : aux16 (x.aux30 c) y ≤ (aux16 x y).aux30 c :=
  sum_le7 fun a b => by
    rw [aux_step_eq_step_sub, aux_step_eq_step_sub, ← sub_add_eq_add_sub]
    exact step_le_aux_step x y (a - c) b

theorem aux_eq_aux5 (x y : RFiltration L) (c : ℝ) : aux16 (x.aux30 c) y = (aux16 x y).aux30 c := by
  refine le_antisymm (aux_le_aux6 x y c) fun a => ?_
  have := aux_le_aux6 (x.aux30 c) y (-c) (a - c)
  rwa [aux_eq_aux_add, add_neg_cancel, aux_zero_eq2, aux_step_eq_step_sub, sub_neg_eq_add, sub_add_cancel] at this

section Comp
variable {φ : ℝ → ℝ} (h : Struct34 φ) (x : RFiltration L) {a : ℝ}

theorem step_le_comp_step {b : ℝ} (hb : a ≤ φ b) : x.step b ≤ (comp φ h x).step a :=
  le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb

theorem comp_step_eq_step {c : ℝ} (hc : ∀ b, a ≤ φ b ↔ c ≤ b) : (comp φ h x).step a = x.step c :=
  le_antisymm (iSup₂_le fun b hb => x.anti ((hc b).1 hb)) (step_le_comp_step h x ((hc c).2 le_rfl))

theorem comp_step_eq_top (ha : ∀ b, a ≤ φ b) : (comp φ h x).step a = ⊤ :=
  top_le_iff.1 (x.top ▸ iSup_le fun b => step_le_comp_step h x (ha b))

theorem comp_step_eq_bot (ha : ∀ b, φ b < a) : (comp φ h x).step a = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun b hb => absurd hb (ha b).not_ge)

theorem comp_step_le {S T : L} (hS : ∀ b, a ≤ φ b → x.step b ⊓ S ≤ T) : (comp φ h x).step a ⊓ S ≤ T := by
  rw [comp_step_eq_iSup, iSup_subtype']
  rcases isEmpty_or_nonempty {b // b ∈ {b | a ≤ φ b}} with he | h6
  · simp
  · have dir : Directed (· ≤ ·) fun b : {b // b ∈ {b | a ≤ φ b}} => x.step b :=
      (x.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [inf_comm, ValLattice.iSup_eq_iSup3 dir]
    exact iSup_le fun b => (inf_comm S _).trans_le (hS b b.2)

end Comp

theorem comp_eq3 (h : Struct34 id) (x : RFiltration L) : comp id h x = x := by
  ext a; exact comp_step_eq_step h x fun _ => Iff.rfl

theorem rescaleBy_eq_comp (t : ℝ≥0) (h : Struct34 fun a => t * a) (x : RFiltration L) : rescaleBy t x = comp _ h x := by
  ext a
  rcases eq_or_ne t 0 with rfl | ht
  · rw [rescaleBy_step_eq_zero, ite_eq_left rfl]
    rcases le_or_gt a 0 with ha | ha
    · rw [const_rFiltration_step_eq_top ha, comp_step_eq_top h x fun b => by simpa using ha]
    · rw [const_rFiltration_step_eq ha, comp_step_eq_bot h x fun b => by simpa using ha]
  · have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [rescaleBy_step_eq_step ht, comp_step_eq_step h x fun b => (div_le_iff₀' pos).symm]

theorem aux_eq_comp2 (A : ℝ≥0) (h : Struct34 fun a => max (-A) (min A a)) (x : RFiltration L) : aux11 A x = comp _ h x := by
  ext a
  rw [aux_step_eq_le]
  split_ifs with h₁ h₂
  · rw [comp_step_eq_top h x fun b => h₁.trans (le_max_left _ _)]
  · rw [comp_step_eq_step h x (c := a) fun b => by simp [h₁, h₂]]
  · rw [comp_step_eq_bot h x fun b =>
      max_lt (not_le.1 h₁) ((min_le_left _ _).trans_lt (not_le.1 h₂))]

theorem aux_eq_comp {δ θ : ℝ} (hδ : 0 < δ) (h : Struct34 fun a => θ + δ * ⌊(a - θ) / δ⌋) (x : RFiltration L) :
    aux26 δ θ hδ x = comp _ h x := by
  ext a
  rw [aux_step_eq_step_add_mul_sub, comp_step_eq_step h x fun b => ?_]
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ, le_sub_iff_add_le']

theorem one_le_add {x y : RFiltration L} {δ : ℝ} (h : x ≤ y.aux30 δ) : ∀ᵐ p ∂joint x y, p.1 ≤ p.2 + δ := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂joint x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a - δ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      joint_real_ici_univ, joint_real_ici_eq_step, ← aux_step_eq_step_sub, inf_eq_left.2 (h a), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge (sub_le_iff_le_add.1 hmem.2)⟩

theorem integrable_eq_gt_one_joint (x y : RFiltration L) : Integrable (fun p : ℝ × ℝ => p.1) (joint x y) :=
  (memLp_eq_gt_one x y).integrable one_le_two

theorem integrable_eq_gt_joint (x y : RFiltration L) : Integrable (fun p : ℝ × ℝ => p.2) (joint x y) :=
  (memLp_eq_gt_joint x y).integrable one_le_two

theorem average_eq_integral_one_joint (x y : RFiltration L) : x.average = ∫ p, p.1 ∂joint x y := by
  rw [average, ← joint_map_eq_lawOn2 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem average_eq_integral_joint (x y : RFiltration L) : y.average = ∫ p, p.2 ∂joint x y := by
  rw [average, ← joint_map_eq_lawOn x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem eq465 {x y : RFiltration L} (h : x ≤ y) (hm : y.average ≤ x.average) : x = y := by
  have le : ∀ᵐ p ∂joint x y, p.1 ≤ p.2 := by
    simpa using one_le_add (δ := 0) (by rwa [aux_zero_eq2])
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[joint x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (integrable_eq_gt_one_joint x y) (integrable_eq_gt_joint x y) le]
    refine le_antisymm (integral_mono_ae (integrable_eq_gt_one_joint x y) (integrable_eq_gt_joint x y) le) ?_
    rwa [← average_eq_integral_one_joint, ← average_eq_integral_joint]
  have field133 : x.lawOn = y.lawOn := by
    rw [← joint_map_eq_lawOn2 x y, ← joint_map_eq_lawOn x y]
    exact Measure.map_congr eq
  ext a
  exact ModularVal.eq179 (h a) (by rw [← real_ici_eq_step, ← real_ici_eq_step, field133])

theorem aux_average_eq_average_add_average (x y : RFiltration L) : (aux16 x y).average = x.average + y.average := by
  rw [average, aux_lawOn_eq_joint_map_eq_gt, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_eq_gt_one_joint x y) (integrable_eq_gt_joint x y), ← average_eq_integral_one_joint, ← average_eq_integral_joint]

theorem comp_lawOn_eq_map {φ : ℝ → ℝ} (h : Struct34 φ) (x : RFiltration L) : (comp φ h x).lawOn = x.lawOn.map φ := by
  have m := h.mono.measurable
  rw [lawOn, joint_comp_eq_joint_map_eq_gt, lawOn, Measure.map_map measurable_fst (by fun_prop), Measure.map_map m measurable_fst]
  rfl

theorem integrable5 {φ : ℝ → ℝ} (h : Struct34 φ) (x : RFiltration L) : Integrable φ x.lawOn := by
  have := (memLp_lawOn (comp φ h x)).integrable one_le_two
  rw [comp_lawOn_eq_map] at this
  exact this.comp_measurable h.mono.measurable

theorem eq123 {φ : ℝ → ℝ} (h : Struct34 φ) (x : RFiltration L) : (comp φ h x).average = ∫ a, φ a ∂x.lawOn := by
  rw [average, comp_lawOn_eq_map, integral_map h.mono.measurable.aemeasurable (by fun_prop)]

theorem aux_comp_aux_comp (φ ψ : ℝ → ℝ) (hφ : Struct34 φ) (hψ : Struct34 ψ) (h : Struct34 (φ + ψ)) (V x : RFiltration L) :
    aux16 (comp φ hφ V) (aux16 (comp ψ hψ V) x) = aux16 (comp (φ + ψ) h V) x := by
  refine (eq465 (sum_le7 fun u v => comp_step_le h V fun b hb => ?_) (le_of_eq ?_)).symm
  · calc V.step b ⊓ x.step v = V.step b ⊓ (V.step b ⊓ x.step v) := by rw [← inf_assoc, inf_idem]
      _ ≤ (comp φ hφ V).step (φ b) ⊓ ((comp ψ hψ V).step (ψ b) ⊓ x.step v) :=
        inf_le_inf (step_le_comp_step hφ V le_rfl) (inf_le_inf_right _ (step_le_comp_step  hψ V le_rfl))
      _ ≤ (comp φ hφ V).step (φ b) ⊓ (aux16 (comp ψ hψ V) x).step (ψ b + v) := inf_le_inf_left _ (step_le_aux_step ..)
      _ ≤ (aux16 (comp φ hφ V) (aux16 (comp ψ hψ V) x)).step (φ b + (ψ b + v)) := step_le_aux_step ..
      _ ≤ (aux16 (comp φ hφ V) (aux16 (comp ψ hψ V) x)).step (u + v) :=
        RFiltration.anti _ (by rw [Pi.add_apply] at hb; linarith)
  · simp only [aux_average_eq_average_add_average, eq123, Pi.add_apply]
    rw [integral_add (integrable5 hφ V) (integrable5 hψ V), add_assoc]

theorem aux_comp_eq_comp (φ ψ : ℝ → ℝ) (hφ : Struct34 φ) (hψ : Struct34 ψ) (h : Struct34 (φ + ψ)) (x : RFiltration L) :
    aux16 (comp φ hφ x) (comp ψ hψ x) = comp (φ + ψ) h x := by
  simpa only [aux_const_eq_aux, aux_zero_eq2] using aux_comp_aux_comp φ ψ hφ hψ h x (const 0)

end RFiltration.NSAuxAverageEq
end CoreLib
