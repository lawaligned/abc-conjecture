module

public import Arithmetic.CoreLib.Networks.HeightFnRealIciEq

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks.NSAntiAntitoneEq

def fn73 (c b x : ℝ) : ℝ≥0∞ := if b ≤ x then ENNReal.ofReal (Real.exp c) else 0

def fn196 (φ : ℝ → ℝ) (B : Finset ℝ) (x : ℝ) : ℝ≥0∞ := B.sup fun b => fn73 (φ b) b x

section fn196
variable {φ : ℝ → ℝ}

theorem measurable4 (c b : ℝ) : Measurable (fn73 c b) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem integral_eq_ofReal_exp (μ : Measure ℝ) (c b : ℝ) :
    ∫⁻ x, fn73 c b x ∂μ = ENNReal.ofReal (Real.exp c) * μ (Ici b) := by
  rw [← lintegral_indicator_const measurableSet_Ici]
  rfl

theorem insert_eq2 (b : ℝ) (B : Finset ℝ) (x : ℝ) : fn196 φ (insert b B) x = fn73 (φ b) b x ⊔ fn196 φ B x :=
  Finset.sup_insert

theorem measurable5 (B : Finset ℝ) : Measurable (fn196 φ B) := by
  induction B using Finset.induction_on with
  | empty => exact measurable_const
  | insert b B _ ih => exact funext (insert_eq2 b B) ▸ (measurable4 _ _).sup ih

theorem le73 (hφ : Monotone φ) (B : Finset ℝ) (x : ℝ) : fn196 φ B x ≤ ENNReal.ofReal (Real.exp (φ x)) :=
  Finset.sup_le fun b _ => by
    unfold fn73
    split_ifs with hb
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb))
    · exact zero_le

theorem eq221 (hφ : Monotone φ) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B) (last : ∀ c ∈ B, c ≤ b')
    (hb : b' ≤ b) (x : ℝ) : fn73 (φ b) b x ⊓ fn196 φ B x = fn73 (φ b') b x := by
  by_cases hx : b ≤ x
  · have top : fn196 φ B x = ENNReal.ofReal (Real.exp (φ b')) := by
      refine le_antisymm (Finset.sup_le fun c hc => ?_) (Finset.le_sup_of_le hb' (ite_eq_left (hb.trans hx)).ge)
      rw [fn73, ite_eq_left (((last c hc).trans hb).trans hx)]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ (last c hc)))
    rw [top, fn73, fn73, ite_eq_left hx, ite_eq_left hx,
      inf_eq_right.2 (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb)))]
  · simp [fn73, hx]

theorem integral_ofReal_exp_le (hφ : Continuous φ) (μ : Measure ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ ≤ ⨆ t : Finset ℚ, ∫⁻ x, fn196 φ (t.image (↑)) x ∂μ := by
  have mono : Monotone fun t : Finset ℚ => fn196 φ (t.image (↑)) :=
    fun _ _ hst _ => Finset.sup_mono (Finset.image_subset_image hst)
  rw [← lintegral_iSup_directed_of_measurable (fun _ => measurable5 _) mono.directed_le]
  refine lintegral_mono fun x => ?_
  obtain ⟨u, -, lt, lim⟩ := Real.exists_seq_rat_strictMono_tendsto x
  have cont : Continuous fun y => ENNReal.ofReal (Real.exp (φ y)) := ENNReal.continuous_ofReal.comp (by fun_prop)
  refine le_of_tendsto' ((cont.tendsto x).comp lim) fun n => le_iSup_of_le {u n} ?_
  simp [fn196, fn73, (lt n).le]

end fn196

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : FintypeImpTagNamespace E E}

def supEqGtZeroTheorem (ρ : ZeroImpSubUnitImp r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.Sub Unit :=
  (B.sup fun b => ρ.eq7 e b ⟨0, φ b⟩) ⊔ ρ.K ⟨0, 0⟩

theorem supEq_insert_eq_zero (ρ : ZeroImpSubUnitImp r) (e : E) (φ : ℝ → ℝ) (b : ℝ) (B : Finset ℝ) :
    supEqGtZeroTheorem ρ e φ (insert b B) = ρ.eq7 e b ⟨0, φ b⟩ ⊔ supEqGtZeroTheorem ρ e φ B := by
  rw [supEqGtZeroTheorem, Finset.sup_insert, sup_assoc, supEqGtZeroTheorem]

theorem zero_le_supEq (ρ : ZeroImpSubUnitImp r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.K ⟨0, 0⟩ ≤ supEqGtZeroTheorem ρ e φ B := le_sup_right

theorem zero_le_supEq2 (ρ : ZeroImpSubUnitImp r) (e : E) (φ : ℝ → ℝ) {b : ℝ} {B : Finset ℝ} (hb : b ∈ B) :
    ρ.eq7 e b ⟨0, φ b⟩ ≤ supEqGtZeroTheorem ρ e φ B :=
  le_sup_of_le_left (Finset.le_sup (f := fun b => ρ.eq7 e b ⟨0, φ b⟩) hb)

variable (h : FintypeImpTagImpTag r) {ρ : ZeroImpSubUnitImp r} (W : zero2 ρ) {φ : ℝ → ℝ}
include h

theorem rel_zero_eq_integral_heightFn_lawOn (e : E) (b c : ℝ) :
    ρ.M.rel (ρ.eq7 e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) = ∫⁻ x, fn73 c b x ∂(heightFn h W e).lawOn := by
  rw [integral_eq_ofReal_exp, h.rel_zero_eq_ofReal, ← ofReal_theorem_eq_rel h, ← heightFn_real_ici_eq h W, ofReal_measureReal]

theorem zero_supEq_eq_zero (hφ : Monotone φ) (e : E) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B) (last : ∀ c ∈ B, c ≤ b')
    (hb : b' ≤ b) : ρ.eq7 e b ⟨0, φ b⟩ ⊓ supEqGtZeroTheorem ρ e φ B = ρ.eq7 e b ⟨0, φ b'⟩ := by
  refine le_antisymm (le_trans (inf_le_inf_left _ ?_) (h.zero_le57 ρ e b _ ⟨0, φ b'⟩))
    (le_inf (zero_le_zero7 ρ e (hφ hb) le_rfl) ((zero_le_zero7 ρ e le_rfl hb).trans (zero_le_supEq2 ρ e φ hb')))
  refine sup_le (Finset.sup_le fun c hc => (zero_le_zero7 ρ e (hφ (last c hc)) le_rfl).trans ?_) le_sup_right
  exact zero_le_zero6 ρ e c _

theorem rel_supEq_zero_eq (hφ : Monotone φ) (e : E) (B : Finset ℝ) :
    ρ.M.rel (supEqGtZeroTheorem ρ e φ B) (ρ.K ⟨0, 0⟩) = ∫⁻ x, fn196 φ B x ∂(heightFn h W e).lawOn := by
  induction B using Finset.induction_on_max with
  | empty => simp [supEqGtZeroTheorem, fn196, ρ.M.rel_eq_zero2]
  | insert b B hB ih =>
    rcases B.eq_empty_or_nonempty with rfl | ne
    · simp [supEqGtZeroTheorem, fn196, ρ.M.rel_eq_rel8, rel_zero_eq_integral_heightFn_lawOn h W]
    have hb' := B.max'_mem ne
    have addMul_mul_add_one := rel_add_rel_eq_rel_add_rel (zero_le21 ρ e b ⟨0, φ b⟩) (zero_le_supEq ρ e φ B)
    rw [← supEq_insert_eq_zero, zero_supEq_eq_zero h hφ e hb' B.le_max' (hB _ hb').le, ih, rel_zero_eq_integral_heightFn_lawOn h W e b (φ b),
      ← lintegral_add_left (measurable4 _ _)] at addMul_mul_add_one
    refine (ENNReal.add_left_inj (rel_ne8 h ρ e b (φ (B.max' ne)))).1 (addMul_mul_add_one.trans ?_)
    rw [rel_zero_eq_integral_heightFn_lawOn h W, ← lintegral_add_left (measurable5 _)]
    refine lintegral_congr fun x => ?_
    rw [insert_eq2, ← eq221 hφ hb' B.le_max' (hB _ hb').le, max_add_min]

theorem rel_zero_eq_integral (hφ : Monotone φ) (hφ' : Continuous φ) (e : E) {T : ρ.Sub Unit} (hK : ρ.K ⟨0, 0⟩ ≤ T)
    (below : ∀ b, ρ.eq7 e b ⟨0, φ b⟩ ≤ T) (span : ∀ ε > (0 : ℝ≥0∞), ∃ B, ρ.M.rel T (supEqGtZeroTheorem ρ e φ B) ≤ ε) :
    ρ.M.rel T (ρ.K ⟨0, 0⟩) = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂(heightFn h W e).lawOn := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) ?_
  · obtain ⟨B, hB⟩ := span ε (by exact_mod_cast hε)
    refine (ρ.M.rel_le_rel_add_rel T (supEqGtZeroTheorem ρ e φ B) _).trans ?_
    rw [add_comm, rel_supEq_zero_eq h W hφ]
    exact add_le_add (lintegral_mono (le73 hφ B)) hB
  · refine (integral_ofReal_exp_le hφ' _).trans (iSup_le fun t => ?_)
    rw [← rel_supEq_zero_eq h W hφ]
    exact ρ.M.rel_le_rel7 (sup_le (Finset.sup_le fun b _ => below b) hK) _

theorem integral_ofReal_exp_heightFn (e : E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(heightFn h W e).lawOn = ENNReal.ofReal (Real.exp (‖e‖ ^ 2 / 2)) := by
  have := rel_zero_eq_integral h W (φ := fun b => 0 + b) (fun _ _ hb => by simpa using hb) (by fun_prop) e
    le_sup_right (fun b => zero_add_le_zero ρ e b 0) fun ε hε => by
      obtain ⟨B, hB⟩ := h.rel_sup_eq_gt_zero_add_zero ρ e 0 hε
      refine ⟨B, le_trans ?_ hB⟩
      simpa only [supEqGtZeroTheorem, sup_assoc, sup_idem] using
        ρ.M.rel_le_rel4 (ρ.U ⟨e, 0⟩) (supEqGtZeroTheorem ρ e (fun b => 0 + b) B) (ρ.K ⟨0, 0⟩)
  simpa only [rel_zero_eq_ofReal_exp_add_norm h, zero_add] using this.symm

theorem rel_zero_le (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ b, ρ.M.rel (ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.eq7 e b ⟨0, c⟩) ≤ ε := by
  have lim : Tendsto (fun b => ENNReal.ofReal (Real.exp c * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp b))) atBot (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      ((Real.tendsto_exp_atBot.const_mul (Real.exp (‖e‖ ^ 2 / 2))).const_mul (Real.exp c))
  obtain ⟨b, hb⟩ := (lim.eventually (ge_mem_nhds hε)).exists
  refine ⟨b, le_trans ?_ hb⟩
  have add := ρ.M.rel_add (zero_le21 ρ e b ⟨0, c⟩) (zero_le_zero6 ρ e b c)
  rw [rel_zero_eq_ofReal_exp_add_norm h, h.rel_zero_eq_ofReal, ← ofReal_theorem_eq_rel h, ← ENNReal.ofReal_mul (Real.exp_pos c).le] at add
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top add.symm,
    ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (zero_le_theorem ρ e b))]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left (one_sub_theorem_le h ρ e b) (Real.exp_pos c).le
  simpa [mul_sub] using this

theorem rel_zero_eq_integral_ofReal_exp_max (ξ : E) (β β' : ℝ) : ρ.M.rel (ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩) (ρ.K ⟨0, 0⟩) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (max (x + β) β')) ∂(heightFn h W ξ).lawOn := by
  rw [← ρ.M.rel_eq_rel8]
  refine rel_zero_eq_integral h W (φ := fun x => max (x + β) β')
    (fun _ _ hb => max_le_max_right _ (by simpa using hb)) (by fun_prop) ξ le_sup_right (fun b => ?_) fun ε hε => ?_
  · rcases le_total (b + β) β' with hb | hb
    · rw [max_eq_right hb]
      exact (zero_le_zero6 ρ ξ b β').trans (sup_le_sup_right le_sup_right _)
    · rw [max_eq_left hb, add_comm]
      exact (zero_add_le_zero ρ ξ b β).trans (sup_le_sup_right le_sup_left _)
  obtain ⟨B, hB⟩ := h.rel_sup_eq_gt_zero_add_zero ρ ξ β (ENNReal.half_pos hε.ne')
  obtain ⟨b, hb⟩ := rel_zero_le h (ρ := ρ) ξ β' (ENNReal.half_pos hε.ne')
  refine ⟨insert b B, ?_⟩
  set φ : ℝ → ℝ := fun x => max (x + β) β'
  have h₁ : ρ.M.rel (ρ.U ⟨ξ, β⟩) (supEqGtZeroTheorem ρ ξ φ (insert b B)) ≤ ε / 2 := by
    refine (ρ.M.rel_le_rel3 _ (sup_le (Finset.sup_le fun c hc => ?_) (zero_le_supEq ρ ξ φ _))).trans hB
    exact (zero_le_zero7 ρ ξ ((add_comm β c).trans_le (le_max_left _ _)) le_rfl).trans
      (zero_le_supEq2 ρ ξ φ (Finset.mem_insert_of_mem hc))
  have h₂ : ρ.M.rel (ρ.U ⟨0, β'⟩ ⊔ ρ.K ⟨0, 0⟩) (supEqGtZeroTheorem ρ ξ φ (insert b B)) ≤ ε / 2 :=
    (ρ.M.rel_le_rel3 _ ((zero_le_zero7 ρ ξ (le_max_right _ _) le_rfl).trans
      (zero_le_supEq2 ρ ξ φ (Finset.mem_insert_self b B)))).trans hb
  rw [sup_assoc, ← ENNReal.add_halves ε]
  exact (rel_le_rel_add_rel5 _ _ _).trans (add_le_add h₁ h₂)

end CoreLib.Networks.NSAntiAntitoneEq
