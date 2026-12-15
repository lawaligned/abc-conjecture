module

public import Arithmetic.CoreLib.RFiltration.RealEqISup

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.RFiltration.NSFilterEqGt
variable {L : Type*} [ValLattice L]

theorem real_mem_eq_iSup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (z : RFiltration L) (w : L)
    {s : ℝ → Set Ω} (hs : Antitone s) (h : ∀ a, μ.real (s a) = val (w ⊓ z.step a)) {U : Set ℝ}
    (hU : U.OrdConnected) : μ.real (⋃ a ∈ U, s a) = val (w ⊓ ⨆ a ∈ U, z.step a) := by
  rcases U.eq_empty_or_nonempty with rfl | ne
  · simp [ValLattice.val_bot]
  have : Nonempty U := ne.to_subtype
  have anti : Antitone fun a : U => z.step a := fun a b l => z.anti l
  rw [biUnion_eq_iUnion, iSup_subtype', ValLattice.iSup_eq_iSup3 anti.directed_le]
  exact real_eq_iSup (ι := Uᵒᵈ) (fun a b l => hs l) (fun a b l => inf_le_inf_left w (anti l)) fun a => h _

theorem mem_ici_eq {U : Set ℝ} (hU : IsUpperSet U) : ⋃ a ∈ U, Ici a = U :=
  Subset.antisymm (iUnion₂_subset fun _ ha => hU.Ici_subset ha) fun _ ha => mem_biUnion ha self_mem_Ici

theorem joint_real_eq_iSup (x y : RFiltration L) {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (joint x y).real (U ×ˢ V) = val ((⨆ a ∈ U, x.step a) ⊓ ⨆ b ∈ V, y.step b) := by
  have first : ∀ b, (joint x y).real (U ×ˢ Ici b) = val ((⨆ a ∈ U, x.step a) ⊓ y.step b) := fun b => by
    rw [inf_comm, ← real_mem_eq_iSup (μ := joint x y) x (y.step b) (s := fun a => Ici a ×ˢ Ici b)
      (fun _ _ l => prod_mono (Ici_subset_Ici.2 l) le_rfl) (fun a => by rw [joint_real_ici_eq_step, inf_comm]) hU.ordConnected,
      ← iUnion₂_prod_const, mem_ici_eq hU]
  rw [← real_mem_eq_iSup y _ (fun _ _ l => prod_mono le_rfl (Ici_subset_Ici.2 l)) first hV.ordConnected,
    ← prod_iUnion₂, mem_ici_eq hV]

theorem joint_comp_eq_joint_map_eq_gt (φ ψ : ℝ → ℝ) (hφ : Struct34 φ) (hψ : Struct34 ψ) (x y : RFiltration L) :
    joint (comp φ hφ x) (comp ψ hψ y) = (joint x y).map fun p => (φ p.1, ψ p.2) :=
  joint_eq _ _ fun a b => by
    have field91 : Measurable fun p : ℝ × ℝ => (φ p.1, ψ p.2) :=
      (hφ.mono.measurable.comp measurable_fst).prodMk (hψ.mono.measurable.comp measurable_snd)
    rw [map_measureReal_apply field91 (measurableSet_Ici.prod measurableSet_Ici), comp_step_eq_iSup, comp_step_eq_iSup,
      ← joint_real_eq_iSup x y (fun _ _ l h => h.trans (hφ.mono l)) fun _ _ l h => h.trans (hψ.mono l)]
    rfl

theorem joint_eq_map_eq_gt (x : RFiltration L) : joint x x = x.lawOn.map fun a => (a, a) :=
  joint_eq _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← real_ici_eq_step,
      ← Ici_inter_Ici]
    rfl

theorem iSup_mem_ici_step (x : RFiltration L) (a : ℝ) : ⨆ b ∈ Ici a, x.step b = x.step a :=
  le_antisymm (iSup₂_le fun _ h => x.anti h) (le_iSup₂_of_le a self_mem_Ici le_rfl)

theorem eq_gt_mul (t : ℝ≥0) : Struct34 fun a => (t : ℝ) * a where
  mono _ _ h := mul_le_mul_of_nonneg_left h t.coe_nonneg
  field116 := ⟨t, fun a => by
    rw [abs_mul, abs_of_nonneg t.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩

theorem rescaleBy_eq_comp (t : ℝ≥0) (x : RFiltration L) : rescaleBy t x = comp _ (eq_gt_mul t) x := by
  ext a
  rw [comp_step_eq_iSup]
  rcases eq_or_ne t 0 with rfl | ht
  · rw [rescaleBy_step_eq_zero, ite_eq_left rfl, const_rFiltration_step_eq_le_top_bot]
    split_ifs with h <;> simp [h, x.top]
  · have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [rescaleBy_step_eq_step ht, ← iSup_mem_ici_step]
    simp only [mem_Ici, div_le_iff₀' pos, mem_ofPred_eq]

theorem joint_rescaleBy_eq_joint_map_eq_gt (s t : ℝ≥0) (x y : RFiltration L) :
    joint (rescaleBy s x) (rescaleBy t y) = (joint x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) := by
  rw [rescaleBy_eq_comp, rescaleBy_eq_comp, joint_comp_eq_joint_map_eq_gt]

theorem struct8 : Struct34 id := ⟨monotone_id, 1, fun a => by simp⟩

theorem comp_eq3 (x : RFiltration L) : comp id struct8 x = x := RFiltration.ext (funext fun a => iSup_mem_ici_step x a)

theorem struct_indicator_one {U : Set ℝ} (hU : IsUpperSet U) : Struct34 (U.indicator 1) where
  mono a b h := by
    by_cases ha : a ∈ U
    · simp [ha, hU h ha]
    · rw [indicator_of_notMem ha]
      exact indicator_nonneg (by simp) b
  field116 := ⟨1, fun a => by
    by_cases h : a ∈ U <;> simp [h, add_nonneg]⟩

theorem indic_iSup_mem_step (x : RFiltration L) {U : Set ℝ} (hU : IsUpperSet U) :
    indic (⨆ b ∈ U, x.step b) = comp _ (struct_indicator_one hU) x := by
  ext a
  rw [comp_step_eq_iSup]
  rcases le_or_gt a 0 with h₀ | h₀
  · have all : ∀ b, a ≤ U.indicator (1 : ℝ → ℝ) b := fun b => h₀.trans (indicator_nonneg (by simp) b)
    simp [indic_step_eq_top _ h₀, all, x.top]
  rcases le_or_gt a 1 with h₁ | h₁
  · have some : ∀ b, a ≤ U.indicator (1 : ℝ → ℝ) b ↔ b ∈ U := fun b => by
      by_cases h : b ∈ U <;> simp [h, h₁, h₀]
    simp only [indic_step_eq _ h₀ h₁, mem_ofPred_eq, some]
  · have none : ∀ b, ¬ a ≤ U.indicator (1 : ℝ → ℝ) b := fun b => by
      by_cases h : b ∈ U <;> simp [h, h₁, h₀]
    simp [indic_step_eq_bot _ h₁, none]

end CoreLib.RFiltration.NSFilterEqGt
