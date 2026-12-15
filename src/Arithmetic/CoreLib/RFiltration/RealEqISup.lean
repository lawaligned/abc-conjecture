module

public import Arithmetic.CoreLib.RFiltration.RealIciEqStep

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.RFiltration.NSFilterEqGt
variable {L : Type*} [ValLattice L]

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι] [Nonempty ι]
  [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem real_eq_iSup (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop (μ := μ) hs)
  exact tendsto_nhds_unique (lim.congr h) (ValLattice.tendsto_eq_gt_atTop_iSup hu)

theorem real_eq_iInf (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iInter_atTop (μ := μ)
    (fun i => (hm i).nullMeasurableSet) hs ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)
  exact tendsto_nhds_unique (lim.congr h) (ValLattice.tendsto_eq_gt_atTop_iInf hu)
end Limits

def aux22 (x y : RFiltration L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : RFiltration L)

theorem antitone_aux : Antitone (aux22 x y) := fun _ _ h => inf_le_inf (x.anti h.1) (y.anti h.2)

theorem joint_real_eq_aux (p : ℝ × ℝ) : (joint x y).real (Ici p) = val (aux22 x y p) := by
  rw [aux22, ← joint_real_ici_eq_step, Ici_prod_Ici]

theorem aux_sup_eq_gt {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    aux22 x y p ⊓ s.sup (fun i => aux22 x y (f i)) = s.sup fun i => aux22 x y (p ⊔ f i) := by
  classical
  have h := sup_eq_gt_one_sup_eq_gt x.anti y.anti {p} (s.image f)
  rw [Finset.sup_singleton, Finset.sup_image, Finset.singleton_product, Finset.sup_map, Finset.sup_image] at h
  exact h

theorem joint_real_mem_ici {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (joint x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i => aux22 x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [ValLattice.val_bot]
  | insert j s _ ih =>
    have field91 := measureReal_union_add_inter (μ := joint x y) (s := Ici (f j)) (t := ⋃ i ∈ s, Ici (f i))
      (s.measurableSet_biUnion fun i _ => measurableSet_Ici) (measure_ne_top _ _) (measure_ne_top _ _)
    have modular := ModularVal.modular (aux22 x y (f j)) (s.sup fun i => aux22 x y (f i))
    simp only [inter_iUnion, Ici_inter_Ici] at field91
    rw [aux_sup_eq_gt] at modular
    rw [ih, ih, joint_real_eq_aux] at field91
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

theorem joint_real_ici_eq {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (joint x y).real (⋃ i, Ici (f i)) = val (⨆ i, aux22 x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  refine real_eq_iSup (fun s t h => biUnion_subset_biUnion_left h) (fun s t h => biSup_mono h) fun s => ?_
  rw [joint_real_mem_ici, Finset.sup_eq_iSup]

theorem joint_real_ici_inter {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ) (g : κ → ℝ × ℝ) :
    (joint x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) = val ((⨆ i, aux22 x y (f i)) ⊓ ⨆ k, aux22 x y (g k)) := by
  have field91 := measureReal_union_add_inter (μ := joint x y) (s := ⋃ i, Ici (f i)) (t := ⋃ k, Ici (g k))
    (.iUnion fun _ => measurableSet_Ici)
  have modular := ModularVal.modular (⨆ i, aux22 x y (f i)) (⨆ k, aux22 x y (g k))
  have both := joint_real_ici_eq x y (Sum.elim f g)
  rw [iUnion_sum, iSup_sum] at both
  simp only [Sum.elim_inl, Sum.elim_inr] at both
  rw [both, joint_real_ici_eq, joint_real_ici_eq] at field91
  linarith

theorem iSup_aux_sub_eq (a : ℝ) : ⨆ n : ℕ, aux22 x y (a, -n) = x.step a := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  have top : ⨆ n : ℕ, y.step (-n) = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun b => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-b)
    exact le_iSup_of_le n (y.anti (by linarith))
  simp only [aux22]
  rw [← ValLattice.iSup_eq_iSup3 mono.directed_le, top, inf_top_eq]

theorem ici_sub_eq_abs (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  refine ⟨fun ⟨_, h, _⟩ => h, fun h => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-p.2)
  exact ⟨n, h, by linarith⟩

def Pred43 (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance (c : ℝ) : Countable (Pred43 c) := Subtype.countable

def Pred43.pointOf {c : ℝ} (q : Pred43 c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem pointOf_le {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : Pred43 c, q.pointOf ≤ p := by
  obtain ⟨q₁, l₁, r₁⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 h)
  obtain ⟨q₂, l₂, r₂⟩ := exists_rat_btwn (show c - q₁ < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by linarith⟩, r₁.le, r₂.le⟩

theorem pred_ici_pointOf_eq (c : ℝ) : ⋃ q : Pred43 c, Ici q.pointOf = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, h⟩ => q.2.trans_le (add_le_add h.1 h.2), pointOf_le⟩

def fn230 (c : ℝ) : L := ⨆ q : Pred43 c, aux22 x y q.pointOf

theorem aux_le3 {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : aux22 x y p ≤ fn230 x y c :=
  (pointOf_le h).elim fun q hq => le_iSup_of_le q (antitone_aux x y hq)

theorem antitone5 : Antitone (fn230 x y) := fun _ _ h => iSup_le fun q => aux_le3 x y (h.trans_lt q.2)

theorem joint_real_abs_le (a c : ℝ) :
    (joint x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ fn230 x y c) := by
  rw [← ici_sub_eq_abs, ← pred_ici_pointOf_eq, joint_real_ici_inter, iSup_aux_sub_eq, fn230]

theorem aux_step_eq_iInf (c : ℝ) : (aux16 x y).step c = ⨅ c' : Iio c, fn230 x y c' := by
  rw [eq277, iInf_subtype']
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun c' => iInf_le_of_le c' (iSup_le fun q => ?_))
  · obtain ⟨d, l, r⟩ := exists_between (mem_Iio.1 c'.2)
    exact iInf_le_of_le ⟨d, r⟩ (iSup_le fun a => aux_le3 x y (p := (a, d - a)) (by simpa using l))
  · exact le_iSup_of_le q.pointOf.1 (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 q.2.le)))

theorem joint_aux_eq_joint_eq_gt : joint x (aux16 x y) = (joint x y).map fun p => (p.1, p.1 + p.2) :=
  joint_eq _ _ fun a c => by
    have : Nonempty (Iio c) := nonempty_Iio.to_subtype
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), aux_step_eq_iInf, inf_iInf,
      ← real_eq_iInf (s := fun c' : Iio c => {p : ℝ × ℝ | a ≤ p.1} ∩ {p : ℝ × ℝ | c' < p.1 + p.2})
        (fun _ => by measurability)
        (fun c₁ c₂ l => inter_subset_inter_right _ fun p hp => (Subtype.coe_le_coe.2 l).trans_lt hp)
        (fun c₁ c₂ l => inf_le_inf_left _ (antitone5 x y (Subtype.coe_le_coe.2 l))) fun c' => joint_real_abs_le x y a c',
      ← inter_iInter]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, mem_inter_iff, mem_ofPred_eq, mem_iInter, Subtype.forall, mem_Iio]
    exact and_congr_right fun _ => ⟨fun h b hb => hb.trans_le h, le_of_forall_lt⟩

theorem aux_lawOn_eq_joint_map_eq_gt : (aux16 x y).lawOn = (joint x y).map fun p => p.1 + p.2 := by
  rw [← joint_map_eq_lawOn x (aux16 x y), joint_aux_eq_joint_eq_gt, Measure.map_map measurable_snd (by fun_prop)]
  rfl

end CoreLib.RFiltration.NSFilterEqGt
