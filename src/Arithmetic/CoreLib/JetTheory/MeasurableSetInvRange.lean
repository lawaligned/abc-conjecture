module

public import Arithmetic.CoreLib.JetTheory.EqMapEndOne
public import Arithmetic.CoreLib.RFiltration.Lemmas
import Arithmetic.CoreLib.JetTheory.ISupCellInvEq
import Arithmetic.CoreLib.SummableEqGtPow
import Arithmetic.CoreLib.RFiltration.DistAuxEqDist

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP
variable {K : Type} [Field K] {M M' : FinSystem.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

structure MeasurableSetInvRange {β : Type} (f : X → β) : Prop where
  field91 : ∀ k, MeasurableSet (f ⁻¹' {k})
  abs3 : (Set.range f).Countable
namespace MeasurableSetInvRange
variable {β γ δ : Type} {f : X → β} {g : X → γ}
private theorem measurableSet_inv2 (hf : MeasurableSetInvRange f) (T : Set β) : MeasurableSet (f ⁻¹' T) :=
  NSAux13.measurableSet_inv hf.field91 hf.abs3 T
theorem const (k : β) : MeasurableSetInvRange fun _ : X => k :=
  ⟨fun j => MeasurableSet.const (k ∈ ({j} : Set β)), (Set.countable_singleton k).mono Set.range_const_subset⟩
theorem comp (hf : MeasurableSetInvRange f) {h : Y → X} (hh : Measurable h) : MeasurableSetInvRange (f ∘ h) :=
  ⟨fun k => hh (hf.field91 k), hf.abs3.mono (Set.range_comp_subset_range h f)⟩
theorem map (hf : MeasurableSetInvRange f) (φ : β → γ) : MeasurableSetInvRange fun x => φ (f x) :=
  ⟨fun k => hf.measurableSet_inv2 (φ ⁻¹' {k}), (hf.abs3.image φ).mono (Set.range_comp φ f).le⟩
private theorem paired (hf : MeasurableSetInvRange f) (hg : MeasurableSetInvRange g) : MeasurableSetInvRange fun x => (f x, g x) :=
  ⟨fun k => (Set.mk_preimage_prod f g ▸ (hf.field91 k.1).inter (hg.field91 k.2) :
      MeasurableSet ((fun x => (f x, g x)) ⁻¹' {k.1} ×ˢ {k.2})).congr (by rw [Set.singleton_prod_singleton]),
    (hf.abs3.prod hg.abs3).mono (Set.range_subset_iff.2 fun x =>
      Set.mk_mem_prod (Set.mem_range_self x) (Set.mem_range_self x))⟩
theorem map₂ (hf : MeasurableSetInvRange f) (hg : MeasurableSetInvRange g) (φ : β → γ → δ) : MeasurableSetInvRange fun x => φ (f x) (g x) :=
  (hf.paired hg).map fun k => φ k.1 k.2
theorem measurableSet3 {h : X → ℤ} (hh : Measurable h) : MeasurableSetInvRange h :=
  ⟨fun k => hh (measurableSet_singleton k), Set.to_countable _⟩
theorem indicator2 {E : Set X} (hE : MeasurableSet E) : MeasurableSetInvRange (E.indicator (1 : X → K)) := by
  classical
  have prop : MeasurableSetInvRange fun x => x ∈ E :=
    ⟨fun k => measurable_mem.2 hE (measurableSet_singleton k), Set.to_countable _⟩
  exact prop.map fun q => if q then (1 : K) else 0
end MeasurableSetInvRange

section Cell
variable (C : MeasureFinIsFiniteMeasure X (M.Sub Unit))
private theorem eq_eq_eq {e : Set X → LabelledNetwork M}
    (inter : ∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F)
    (image : ∀ E, MeasurableSet E → mapEndTopDef (e E) = C.cell E) {f : X → K} (hf : MeasurableSetInvRange f) :
    ∃ u : LabelledNetwork M, ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → u * e E = k • e E := by
  obtain ⟨u, hu⟩ := FinSystem.tendsto_finset_eq_gt_sum_mem_sub (fun k => k • e (f ⁻¹' {k}))
    ((NSAux13.summable_eq_gt_real C.ν hf.field91).of_nonneg_of_le (fun _ => FinSystem.zero_le38 _) fun k =>
      (FinSystem.dimOf_le_dimOf2 ((LatticeSystem.Sub.mapEnd_smul_le_mapEnd k _ ⊤).trans (image _ (hf.field91 k)).le)).trans
        (C.measurableSetImpCell _ (hf.field91 k)).le)
  refine ⟨u, fun k E hE h => (sub_eq_zero.1 (eq_zero102 hu
    ((eventually_ge_atTop {k}).mono fun s hk => ?_))).symm⟩
  have empty : e ∅ = 0 := mapEnd_eq_bot_iff.1 ((image _ .empty).trans C.cell_empty_eq_bot)
  have sum : (∑ j ∈ s, j • e (f ⁻¹' {j})) * e E = k • e E := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem k (Finset.singleton_subset_iff.1 hk) fun j _ hj => ?_,
      smul_mul_assoc, ← inter _ _ (hf.field91 k) hE, Set.inter_eq_right.2 (show E ⊆ f ⁻¹' {k} from h)]
    rw [smul_mul_assoc, ← inter _ _ (hf.field91 j) hE,
      Set.eq_empty_of_forall_notMem (s := _ ∩ E) fun x hx => hj (hx.1.symm.trans (h x hx.2)), empty,
      _root_.smul_zero]
  rw [← sum, ← sub_mul]
  exact (FinSystem.mul_le_and_mul_le _ _).1
theorem eq_zero_of_exists_imp : ∃ F : (X → K) → LabelledNetwork M, F 1 = 1 ∧
    (∀ f g, MeasurableSetInvRange f → MeasurableSetInvRange g → F (f * g) = F f * F g ∧ F (f + g) = F f + F g) ∧
    (∀ (a : K) f, MeasurableSetInvRange f → F (a • f) = a • F f) ∧
    (∀ f, MeasurableSetInvRange f → mapEndTopDef (F f) = C.cell {x | f x ≠ 0}) ∧ ∀ f, ¬ MeasurableSetInvRange f → F f = 0 := by
  classical
  obtain ⟨e, univ, inter, -, image, -⟩ := FinSystem.mapEnd_le_of_exists_set C
  choose u hu using fun f (hf : MeasurableSetInvRange f) => eq_eq_eq C inter image hf
  let F : (X → K) → LabelledNetwork M := fun f => if hf : MeasurableSetInvRange f then u f hf else 0
  have spec : ∀ {f}, MeasurableSetInvRange f → ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → F f * e E = k • e E :=
    fun {f} hf => by simpa only [F, dite_eq_left hf] using hu f hf
  have top : ∀ {β : Type} {q : X → β}, MeasurableSetInvRange q → ⨆ k, mapEndTopDef (e (q ⁻¹' {k})) = ⊤ := fun hq =>
    (iSup_congr fun k => image _ (hq.field91 k)).trans (NSAux13.iSup_cell_inv_eq C hq.field91 hq.abs3)
  refine ⟨F, ?_, fun f g hf hg => ?_, fun a f hf => NSAux13.eq363 (top hf) fun k => ?_, fun f hf => ?_,
    fun f hf => dite_eq_right hf⟩
  · simpa [univ] using spec (f := 1) (.const 1) 1 _ .univ fun _ _ => rfl
  · have field91 := (hf.paired hg).field91
    have fst := fun k => spec hf k.1 _ (field91 k) fun _ hx => congrArg Prod.fst hx
    have snd := fun k => spec hg k.2 _ (field91 k) fun _ hx => congrArg Prod.snd hx
    refine ⟨NSAux13.eq363 (top (hf.paired hg)) fun k => ?_, NSAux13.eq363 (top (hf.paired hg)) fun k => ?_⟩
    · rw [mul_assoc, snd, mul_smul_comm, fst, smul_smul, mul_comm k.2]
      exact spec (hf.map₂ hg (· * ·)) _ _ (field91 k) fun _ hx => congrArg (fun k : K × K => k.1 * k.2) hx
    · rw [add_mul, fst, snd, ← add_smul]
      exact spec (hf.map₂ hg (· + ·)) _ _ (field91 k) fun _ hx => congrArg (fun k : K × K => k.1 + k.2) hx
  · rw [smul_mul_assoc, spec hf k _ (hf.field91 k) fun _ hx => hx, smul_smul]
    exact spec (hf.map (a * ·)) _ _ (hf.field91 k) fun _ hx => congrArg (a * ·) hx
  · have cells := NSAux13.cell_inv_eq_iSup C hf.field91 hf.abs3 {0}ᶜ
    rw [mapEndTopDef, ← top hf, FinSystem.iSup_sub_mapEnd_eq]
    refine (iSup_congr fun k => ?_).trans cells.symm
    rw [← mapEnd_mul_eq_mapEnd2, spec hf k _ (hf.field91 k) fun _ hx => hx]
    by_cases hk : k = 0
    · simp [hk, mapEnd_eq_bot_iff]
    · rw [NSAux13.mapEnd_smul_eq_mapEnd hk, iSup_pos (Set.mem_compl_singleton_iff.2 hk), mapEndTopDef, image _ (hf.field91 k)]
def variableImpTheorem (f : X → K) : LabelledNetwork M := (eq_zero_of_exists_imp C).choose f
variable {C} {f g : X → K}
theorem variableImp_one_eq_one : variableImpTheorem C 1 = 1 := (eq_zero_of_exists_imp C).choose_spec.1
theorem variableImp_mul_eq_variableImp (hf : MeasurableSetInvRange f) (hg : MeasurableSetInvRange g) : variableImpTheorem C (f * g) = variableImpTheorem C f * variableImpTheorem C g :=
  ((eq_zero_of_exists_imp C).choose_spec.2.1 f g hf hg).1
theorem variableImp_add_eq_variableImp (hf : MeasurableSetInvRange f) (hg : MeasurableSetInvRange g) : variableImpTheorem C (f + g) = variableImpTheorem C f + variableImpTheorem C g :=
  ((eq_zero_of_exists_imp C).choose_spec.2.1 f g hf hg).2
theorem variableImp_smul_eq_smul (a : K) (hf : MeasurableSetInvRange f) : variableImpTheorem C (a • f) = a • variableImpTheorem C f := (eq_zero_of_exists_imp C).choose_spec.2.2.1 a f hf
theorem mapEnd_variableImp_eq_cell (hf : MeasurableSetInvRange f) : mapEndTopDef (variableImpTheorem C f) = C.cell {x | f x ≠ 0} := (eq_zero_of_exists_imp C).choose_spec.2.2.2.1 f hf
private theorem variableImp_eq_zero (hf : ¬ MeasurableSetInvRange f) : variableImpTheorem C f = 0 := (eq_zero_of_exists_imp C).choose_spec.2.2.2.2 f hf
theorem variableImp_sub_variableImp_eq (hf : MeasurableSetInvRange f) (hg : MeasurableSetInvRange g) : FinSystem.fn262 (variableImpTheorem C f - variableImpTheorem C g) = C.ν.real {x | f x ≠ g x} := by
  have simp : MeasurableSetInvRange (f - g) := hf.map₂ hg (· - ·)
  have sub : variableImpTheorem C f - variableImpTheorem C g = variableImpTheorem C (f - g) := by rw [sub_eq_iff_eq_add, ← variableImp_add_eq_variableImp simp hg, sub_add_cancel]
  rw [sub, ← dimOf_mapEnd_eq, mapEnd_variableImp_eq_cell simp, ← FinSystem.eq_dimOf, C.measurableSetImpCell {x | (f - g) x ≠ 0} (simp.measurableSet_inv2 {0}ᶜ)]
  exact congrArg _ (Set.ext fun x => sub_ne_zero)

section Sec98
variable {E E' : Set X}
private theorem variableImp_indicator_one_imp_mul_variableImp (hE : MeasurableSet E) (m2 : MeasurableSet E') :
    variableImpTheorem C (E.indicator (1 : X → K)) * variableImpTheorem C (E'.indicator 1) = variableImpTheorem C ((E ∩ E').indicator 1) := by
  rw [← variableImp_mul_eq_variableImp (.indicator2 hE) (.indicator2 m2), Set.inter_indicator_one]
private theorem variableImp_indicator_one_imp (hE : MeasurableSet E) :
    variableImpTheorem C (E.indicator (1 : X → K)) * variableImpTheorem C (E.indicator 1) = variableImpTheorem C (E.indicator 1) := by
  rw [variableImp_indicator_one_imp_mul_variableImp hE hE, Set.inter_self]
private theorem one_sub_variableImp_indicator (hE : MeasurableSet E) :
    1 - variableImpTheorem C (E.indicator (1 : X → K)) = variableImpTheorem C (Eᶜ.indicator 1) := by
  rw [sub_eq_iff_eq_add, ← variableImp_add_eq_variableImp (.indicator2 hE.compl) (.indicator2 hE), Set.indicator_compl_add_self, variableImp_one_eq_one]
private theorem mapEnd_variableImp_indicator_one (hE : MeasurableSet E) : mapEndTopDef (variableImpTheorem C (E.indicator (1 : X → K))) = C.cell E := by
  rw [mapEnd_variableImp_eq_cell (.indicator2 hE)]
  exact congrArg _ (Set.support_indicator.trans (by rw [Function.support_one, Set.inter_univ]))
private theorem variableImp_mul_variableImp_indicator (hf : MeasurableSetInvRange f) (hE : MeasurableSet E) {k : K} (h : ∀ x ∈ E, f x = k) :
    variableImpTheorem C f * variableImpTheorem C (E.indicator 1) = k • variableImpTheorem C (E.indicator 1) := by
  rw [← variableImp_mul_eq_variableImp hf (.indicator2 hE), ← variableImp_smul_eq_smul k (.indicator2 hE)]
  refine congrArg _ (funext fun x => ?_)
  by_cases hx : x ∈ E
  · simp [hx, h x hx]
  · simp [hx]
private theorem eq500 {β : Type} {q : X → β} (hq : MeasurableSetInvRange q) {u v : LabelledNetwork M}
    (h : ∀ k, u * variableImpTheorem C ((q ⁻¹' {k}).indicator 1) = v * variableImpTheorem C ((q ⁻¹' {k}).indicator 1)) : u = v :=
  NSAux13.eq363 ((iSup_congr fun k => mapEnd_variableImp_indicator_one (hq.field91 k)).trans (NSAux13.iSup_cell_inv_eq C hq.field91 hq.abs3)) h
end Sec98

private theorem tendsto_finset_eq_gt_variableImp_sub_sum (hf : MeasurableSetInvRange f) : Tendsto (fun s : Finset K =>
    FinSystem.fn262 (variableImpTheorem C f - ∑ k ∈ s, k • variableImpTheorem C ((f ⁻¹' {k}).indicator 1))) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => FinSystem.zero_le38 _) (fun s => ?_) (NSAux13.tendsto_finset_eq_gt_cell_inv_set C hf.field91 hf.abs3)
  have field91 := (hf.measurableSet_inv2 (s : Set K)).compl
  have Pred41 : variableImpTheorem C f - ∑ k ∈ s, k • variableImpTheorem C ((f ⁻¹' {k}).indicator 1) =
      variableImpTheorem C f * variableImpTheorem C ((f ⁻¹' (s : Set K))ᶜ.indicator 1) := eq500 hf fun j => by
    have zero : variableImpTheorem C ((∅ : Set X).indicator (1 : X → K)) = 0 := mapEnd_eq_bot_iff.1 ((mapEnd_variableImp_indicator_one .empty).trans C.cell_empty_eq_bot)
    have neImpImp : ∀ k ≠ j, k • variableImpTheorem C ((f ⁻¹' {k}).indicator 1) * variableImpTheorem C ((f ⁻¹' {j}).indicator 1) = 0 := fun k hk => by
      rw [smul_mul_assoc, variableImp_indicator_one_imp_mul_variableImp (hf.field91 k) (hf.field91 j), ← Set.preimage_inter,
        (Set.disjoint_singleton.2 hk).inter_eq, Set.preimage_empty, zero, _root_.smul_zero]
    rw [sub_mul, Finset.sum_mul, mul_assoc, variableImp_indicator_one_imp_mul_variableImp field91 (hf.field91 j), ← Set.preimage_compl, ← Set.preimage_inter]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single_of_mem j hj fun k _ => neImpImp k, smul_mul_assoc, variableImp_indicator_one_imp (hf.field91 j),
        variableImp_mul_variableImp_indicator hf (hf.field91 j) fun _ hx => hx, sub_self, Set.inter_singleton_of_notMem (not_not.2 hj),
        Set.preimage_empty, zero, mul_zero]
    · rw [Finset.sum_eq_zero fun k hk => neImpImp k (ne_of_mem_of_not_mem hk hj), sub_zero,
        Set.inter_singleton_of_mem hj]
  rw [Pred41, ← mapEnd_variableImp_indicator_one (K := K) field91]
  exact (FinSystem.mul_le_and_mul_le _ _).2
private theorem mapEnd_variableImp_le (hf : MeasurableSetInvRange f) {S T : M.Sub Unit}
    (h : ∀ k, S.mapEnd (variableImpTheorem C ((f ⁻¹' {k}).indicator 1)) ≤ T) : S.mapEnd (variableImpTheorem C f) ≤ T :=
  NSAux13.mapEnd_le (tendsto_finset_eq_gt_variableImp_sub_sum hf) fun _ =>
    LatticeSystem.Sub.mapEnd_sum_mem_le fun k _ => (LatticeSystem.Sub.mapEnd_smul_le_mapEnd k _ S).trans (h k)
private theorem stab_variableImp_indicator_one {S : M.Sub Unit} :
    C.Pred37 S ↔ ∀ E, MeasurableSet E → Stab (variableImpTheorem C (E.indicator 1)) S :=
  forall₂_congr fun E hE => by
    rw [← mapEnd_variableImp_indicator_one (K := K) hE, ← mapEnd_variableImp_indicator_one (K := K) hE.compl, ← one_sub_variableImp_indicator hE]
    exact (LatticeSystem.mapEnd_le_iff_eq (variableImp_indicator_one_imp hE) S).symm
theorem stab_variableImp {S : M.Sub Unit} (hS : C.Pred37 S) (f : X → K) : Stab (variableImpTheorem C f) S := by
  by_cases hf : MeasurableSetInvRange f
  · exact mapEnd_variableImp_le hf fun k => stab_variableImp_indicator_one.1 hS _ (hf.field91 k)
  · exact variableImp_eq_zero (C := C) hf ▸ Stab.trivObj S
theorem pred51 {S : M.Sub Unit} (h : ∀ E, MeasurableSet E → Stab (variableImpTheorem C (E.indicator 1)) S) : C.Pred37 S :=
  stab_variableImp_indicator_one.2 h
private theorem commute_variableImp {φ : LabelledNetwork M} (h : ∀ E, MeasurableSet E → Stab φ (C.cell E)) (f : X → K) :
    Commute (variableImpTheorem C f) φ := by
  by_cases hf : MeasurableSetInvRange f
  · refine eq500 (C := C) hf fun k => ?_
    have comm : Commute (variableImpTheorem C ((f ⁻¹' {k}).indicator 1)) φ := NSAux13.commute6 (variableImp_indicator_one_imp (hf.field91 k))
      (by rw [mapEnd_variableImp_indicator_one (hf.field91 k)]; exact h _ (hf.field91 k))
      (by rw [one_sub_variableImp_indicator (hf.field91 k), mapEnd_variableImp_indicator_one (hf.field91 k).compl]; exact h _ (hf.field91 k).compl)
    have const := variableImp_mul_variableImp_indicator (C := C) hf (hf.field91 k) fun _ hx => hx
    rw [mul_assoc, ← comm.eq, ← mul_assoc, const, mul_assoc, const, smul_mul_assoc, mul_smul_comm, comm.eq]
  · exact variableImp_eq_zero (C := C) hf ▸ Commute.zero_left _
private theorem variableImp_eq_variableImp_comp2 (ψ : LabelledNetwork M →ₐ[K] LabelledNetwork M') {C' : MeasureFinIsFiniteMeasure Y (M'.Sub Unit)} {h : Y → X} (hh : Measurable h)
    (cell : ∀ E, MeasurableSet E → mapEndTopDef (ψ (variableImpTheorem C (E.indicator 1))) = C'.cell (h ⁻¹' E)) (hf : MeasurableSetInvRange f) :
    ψ (variableImpTheorem C f) = variableImpTheorem C' (f ∘ h) := by
  have idem : ∀ E, MeasurableSet E → ψ (variableImpTheorem C (E.indicator 1)) = variableImpTheorem C' ((h ⁻¹' E).indicator 1) := fun E hE =>
    LatticeSystem.eq148 (by rw [← map_mul, variableImp_indicator_one_imp hE]) (variableImp_indicator_one_imp (hh hE)) ((cell E hE).trans (mapEnd_variableImp_indicator_one (hh hE)).symm)
      (by
        rw [← map_one ψ, ← map_sub, one_sub_variableImp_indicator hE, map_one, one_sub_variableImp_indicator (hh hE)]
        exact (cell _ hE.compl).trans (mapEnd_variableImp_indicator_one (hh hE).compl).symm)
  refine eq500 (C := C') (hf.comp hh) fun k => ?_
  rw [variableImp_mul_variableImp_indicator (hf.comp hh) ((hf.comp hh).field91 k) fun _ hx => hx, Set.preimage_comp, ← idem _ (hf.field91 k),
    ← map_mul, variableImp_mul_variableImp_indicator hf (hf.field91 k) fun _ hx => hx, _root_.map_smul]
private theorem variableImp_eq_variableImp_comp {C' : MeasureFinIsFiniteMeasure Y (M.Sub Unit)} {h : Y → X} (hh : Measurable h)
    (cell : ∀ E, MeasurableSet E → C.cell E = C'.cell (h ⁻¹' E)) (hf : MeasurableSetInvRange f) : variableImpTheorem C f = variableImpTheorem C' (f ∘ h) :=
  variableImp_eq_variableImp_comp2 (AlgHom.id K _) hh (fun E hE => (mapEnd_variableImp_indicator_one hE).trans (cell E hE)) hf
theorem struct_variableImp {𝒜 : Set (Set X)} (ring : IsSetRing 𝒜) (univ : Set.univ ∈ 𝒜)
    (field91 : ∀ E ∈ 𝒜, MeasurableSet E) {x y : M.F} {c : ℝ}
    (h : ∀ E ∈ 𝒜, Struct55 (variableImpTheorem C (E.indicator 1)) x y c) (hf : (Set.range f).Countable)
    (hf' : ∀ k, MeasurableSet[.generateFrom 𝒜] (f ⁻¹' {k})) : Struct55 (variableImpTheorem C f) x y c := by
  have le : MeasurableSpace.generateFrom 𝒜 ≤ ‹MeasurableSpace X› := MeasurableSpace.generateFrom_le field91
  refine fun a => mapEnd_variableImp_le ⟨fun k => le _ (hf' k), hf⟩ fun k => ?_
  obtain ⟨ε, lim, pos⟩ : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, 0 < ε n :=
    ⟨_, tendsto_one_div_add_atTop_nhds_zero_nat, fun _ => Nat.one_div_pos_of_nat⟩
  choose A mem small using fun n => exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (mα := .generateFrom 𝒜) (μ := C.ν.trim le) ring
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2 univ, by simp⟩ rfl (hf' k)
    (ENNReal.ofReal_pos.2 (pos n))
  refine NSAux13.mapEnd_le (squeeze_zero (fun _ => FinSystem.zero_le38 _) (fun n => ?_) lim) fun n => h _ (mem n) a
  rw [variableImp_sub_variableImp_eq (.indicator2 (le _ (hf' k))) (.indicator2 (field91 _ (mem n)))]
  refine ENNReal.toReal_le_of_le_ofReal (pos n).le
    (((measure_mono fun x hx => ?_).trans (le_trim le)).trans (small n).le)
  by_cases h₁ : x ∈ f ⁻¹' {k} <;> by_cases h₂ : x ∈ A n <;> simp_all [Set.mem_symmDiff]
end Cell

@[ext] structure Struct66 (M : FinSystem.{0} K) where
  up : M.F
  field98 : M.F
  opposite2 : RFiltration.Opposite up field98

namespace Struct66
variable (n m : Struct66 M)
def sub6 : Struct66 M := ⟨n.field98, n.up, n.opposite2.symm⟩
abbrev Pred37 (S : M.Sub Unit) : Prop := RFiltration.Pred37 n.up n.field98 S
abbrev Pred64 (x : M.F) : Prop := RFiltration.Pred64 n.up n.field98 x
theorem aux489 : ∃ C : MeasureFinIsFiniteMeasure ℝ (M.Sub Unit), C.ν = n.up.lawOn ∧
    (∀ a, C.cell (Set.Ici a) = n.up.step a ∧ C.cell (Set.Iic (-a)) = n.field98.step a) ∧
    ∀ S, C.Pred37 S ↔ n.Pred37 S := by
  have comm : RFiltration.Struct48 (fun _ : Unit => n.up) fun _ => n.field98 :=
    ⟨fun _ => n.opposite2, fun _ _ => ⟨n.opposite2.pred87, n.opposite2.pred81⟩⟩
  obtain ⟨C₀, coord, pred5⟩ := comm.aux489
  let C := C₀.pullback (fun q => q ()) (measurable_pi_apply ())
  have up : ∀ a, C.cell (Set.Ici a) = n.up.step a := fun a => (coord () a).1
  have field98 : ∀ a, C.cell (Set.Iic (-a)) = n.field98.step a := fun a =>
    (congrArg C₀.cell (Set.ext fun q => le_neg)).trans (coord () a).2
  refine ⟨C, (RFiltration.lawOn_eq _ fun a => ?_).symm, fun a => ⟨up a, field98 a⟩, fun S => ⟨fun h => ?_, fun h E hE => ?_⟩⟩
  · rw [← up, C.measurableSetImpCell _ measurableSet_Ici]
  · refine (n.opposite2.pred_iff2 S).2 fun a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    rw [← up, ← field98, neg_neg]
    refine (h _ (measurableSet_Ici (a := a))).le.trans (sup_le_sup_left (inf_le_inf_left S ?_) _)
    exact NSAux13.cell_le_cell C measurableSet_Ici.compl measurableSet_Iic (Set.compl_Ici.le.trans Set.Iio_subset_Iic_self)
  · exact pred5 S (fun _ => h) _ (measurable_pi_apply () hE)
def eq5 : MeasureFinIsFiniteMeasure ℝ (M.Sub Unit) := n.aux489.choose
private theorem cell_ici_eq_step (a : ℝ) : n.eq5.cell (Set.Ici a) = n.up.step a := (n.aux489.choose_spec.2.1 a).1
private theorem cell_iic_sub_eq (a : ℝ) : n.eq5.cell (Set.Iic (-a)) = n.field98.step a :=
  (n.aux489.choose_spec.2.1 a).2
private theorem cell_iic_eq_step (a : ℝ) : n.eq5.cell (Set.Iic a) = n.field98.step (-a) := by rw [← cell_iic_sub_eq, neg_neg]
private theorem pred_iff_pred {S : M.Sub Unit} : n.eq5.Pred37 S ↔ n.Pred37 S := n.aux489.choose_spec.2.2 S
private theorem cell_eq_cell4 {C : MeasureFinIsFiniteMeasure ℝ (M.Sub Unit)} (up : ∀ a, C.cell (Set.Ici a) = n.up.step a)
    (field98 : ∀ a, C.cell (Set.Iic a) = n.field98.step (-a)) {E : Set ℝ} (hE : MeasurableSet E) : n.eq5.cell E = C.cell E :=
  NSAux13.cell_eq_cell2 (fun a => (n.cell_ici_eq_step a).trans (up a).symm) (fun a => (n.cell_iic_eq_step a).trans (field98 a).symm) hE
def aux43 (f : ℝ → K) : LabelledNetwork M := variableImpTheorem n.eq5 f
def CommuteAuxDef (φ : LabelledNetwork M) : Prop := ∀ f, Commute (n.aux43 f) φ
def map {Φ : M.toLatticeSystem.Hom M'.toLatticeSystem} (h : FinSystem.FintypeSubDimOf Φ) (n : Struct66 M) : Struct66 M' :=
  ⟨unitTheoremHom h n.up, unitTheoremHom h n.field98, FinSystem.opposite10 _ _ n.opposite2⟩
theorem theoremHom_aux_eq_map {Φ : M.toLatticeSystem.Hom M'.toLatticeSystem} (h : FinSystem.FintypeSubDimOf Φ) (f : ℝ → K) :
    theoremHomTov747052 Φ (n.aux43 f) = (n.map h).aux43 f := by
  by_cases hf : MeasurableSetInvRange f
  · refine variableImp_eq_variableImp_comp2 (theoremHomTov747052 Φ) measurable_id (fun E hE => ?_) hf
    rw [mapEndTopDef, ← Φ.app_top_eq_top, ← app_unit_mapEnd_eq, ← mapEndTopDef, mapEnd_variableImp_indicator_one hE]
    exact ((n.map h).cell_eq_cell4 (C := n.eq5.eq30 (Φ.app Unit) (h Unit))
      (fun a => congrArg (Φ.app Unit) (n.cell_ici_eq_step a)) (fun a => congrArg (Φ.app Unit) (n.cell_iic_eq_step a)) hE).symm
  · rw [aux43, aux43, variableImp_eq_zero hf, variableImp_eq_zero hf, map_zero]
theorem aux_eq_aux_eq_gt_sub (f : ℝ → K) : n.sub6.aux43 f = n.aux43 fun a => f (-a) := by
  by_cases hf : MeasurableSetInvRange f
  · refine variableImp_eq_variableImp_comp measurable_neg (fun E hE => n.sub6.cell_eq_cell4 (C := n.eq5.pullback _ measurable_neg)
      (fun a => ?_) (fun a => ?_) hE) hf
    · exact (congrArg n.eq5.cell (Set.ext fun b => le_neg)).trans (n.cell_iic_sub_eq a)
    · exact (congrArg n.eq5.cell (Set.ext fun b => neg_le)).trans (n.cell_ici_eq_step (-a))
  · have hf' : ¬ MeasurableSetInvRange fun a => f (-a) := fun h => hf (by simpa [Function.comp_def] using h.comp measurable_neg)
    rw [aux43, aux43, variableImp_eq_zero hf, variableImp_eq_zero hf']
theorem mapEnd_aux_ici_indicator (a : ℝ) : mapEndTopDef (n.aux43 ((Set.Ici a).indicator 1)) = n.up.step a :=
  (mapEnd_variableImp_indicator_one measurableSet_Ici).trans (n.cell_ici_eq_step a)
theorem mapEnd_aux_iic_sub (a : ℝ) : mapEndTopDef (n.aux43 ((Set.Iic (-a)).indicator 1)) = n.field98.step a :=
  (mapEnd_variableImp_indicator_one measurableSet_Iic).trans (n.cell_iic_sub_eq a)
variable {n m}
theorem stab_aux2 {S : M.Sub Unit} (h : n.Pred37 S) (f : ℝ → K) : Stab (n.aux43 f) S :=
  stab_variableImp (n.pred_iff_pred.2 h) f
theorem commuteAux_iff_stab_step {φ : LabelledNetwork M} : n.CommuteAuxDef φ ↔ (∀ a, Stab φ (n.up.step a)) ∧ ∀ a, Stab φ (n.field98.step a) :=
  ⟨fun h => ⟨fun a => n.mapEnd_aux_ici_indicator a ▸ NSAux13.stab_mapEnd (h _),
      fun a => n.mapEnd_aux_iic_sub a ▸ NSAux13.stab_mapEnd (h _)⟩,
    fun h => commute_variableImp fun _ => NSAux13.stab_cell n.eq5 (fun a => (n.cell_ici_eq_step a).symm ▸ h.1 a)
      fun a => (n.cell_iic_eq_step a).symm ▸ h.2 (-a)⟩
theorem commuteAux_aux (h : n.Pred64 m.up) (h' : n.Pred64 m.field98) (f : ℝ → K) : n.CommuteAuxDef (m.aux43 f) := by
  obtain ⟨up, field98⟩ := m.opposite2.pred_and_pred5 n.opposite2 h h'
  exact commuteAux_iff_stab_step.2 ⟨fun a => stab_aux2 (up a) f, fun a => stab_aux2 (field98 a) f⟩
theorem CommuteAuxDef.mul {φ ψ : LabelledNetwork M} (h : n.CommuteAuxDef φ) (h' : n.CommuteAuxDef ψ) : n.CommuteAuxDef (φ * ψ) := fun f => (h f).mul_right (h' f)
theorem CommuteAuxDef.inv2 {u : (LabelledNetwork M)ˣ} (h : n.CommuteAuxDef u.1) : n.CommuteAuxDef u⁻¹.1 := fun f => (h f).units_inv_right
theorem CommuteAuxDef.pred6 {φ : LabelledNetwork M} (h : n.CommuteAuxDef φ) {S : M.Sub Unit} (hS : n.Pred37 S) : n.Pred37 (S.mapEnd φ) := by
  refine n.pred_iff_pred.1 (pred51 fun E _ => ?_)
  rw [Stab, ← LatticeSystem.Sub.mapEnd_mul_eq_mapEnd, ← aux43, (h _).eq, LatticeSystem.Sub.mapEnd_mul_eq_mapEnd]
  exact LatticeSystem.Sub.mapEnd_le_mapEnd φ (stab_aux2 hS _)
theorem CommuteAuxDef.pred5 {u : (LabelledNetwork M)ˣ} (h : n.CommuteAuxDef u.1) {x : M.F} (hx : n.Pred64 x) : n.Pred64 (eqMapEndOne u • x) :=
  fun a => h.pred6 (hx a)
theorem _root_.CoreLib.JetTheory.eqMap_smul_eq {u : (LabelledNetwork M)ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : eqMapEndOne u • x = x :=
  RFiltration.ext (funext fun a => FinSystem.eq282 (h a) (dimOf_eq_mapEnd_one u _).ge)

variable (n)
def _root_.CoreLib.JetTheory.mulPowTheorem (p D : ℕ) (a : ℝ) : ℤ := ⌊a * (p : ℝ) ^ D⌋
private theorem measurableSet_mulPow (p D : ℕ) : MeasurableSetInvRange (mulPowTheorem p D) := .measurableSet3 (measurable_id.mul_const _).floor
theorem aux_eq_gt_mul (p D : ℕ) (s t : Kˣ) : (n.aux43 fun a => ((s * t : Kˣ) : K) ^ mulPowTheorem p D a) =
    (n.aux43 fun a => (s : K) ^ mulPowTheorem p D a) * n.aux43 fun a => (t : K) ^ mulPowTheorem p D a := by
  rw [aux43, aux43, aux43, ← variableImp_mul_eq_variableImp ((measurableSet_mulPow p D).map ((s : K) ^ ·)) ((measurableSet_mulPow p D).map ((t : K) ^ ·))]
  exact congrArg _ (funext fun a => mul_zpow _ _ _)
theorem aux_eq_gt_one (p D : ℕ) : (n.aux43 fun a => ((1 : Kˣ) : K) ^ mulPowTheorem p D a) = 1 :=
  (congrArg n.aux43 (funext fun _ => one_zpow _)).trans variableImp_one_eq_one
def tor (p D : ℕ) : Kˣ →* (LabelledNetwork M)ˣ := MonoidHom.toHomUnits
  { toFun := fun t => n.aux43 fun a => (t : K) ^ mulPowTheorem p D a
    map_one' := n.aux_eq_gt_one p D
    map_mul' := n.aux_eq_gt_mul p D }
theorem tor_one_eq_aux_eq_gt_pow (p D : ℕ) (t : Kˣ) : (n.tor p D t).1 = n.aux43 fun a => (t : K) ^ mulPowTheorem p D a := rfl
def prOf (p D : ℕ) (i : ℤ) : LabelledNetwork M := n.aux43 ({a | mulPowTheorem p D a = i}.indicator 1)
private theorem mulPow_inv_ici_eq {p : ℕ} (hp : p ≠ 0) (D : ℕ) (i : ℤ) :
    mulPowTheorem p D ⁻¹' Set.Ici i = Set.Ici (i / (p : ℝ) ^ D) := Set.ext fun a => by
  rw [Set.mem_preimage, Set.mem_Ici, Set.mem_Ici, mulPowTheorem, Int.le_floor, div_le_iff₀ (by positivity)]
private theorem mapEnd_prOf_eq (p D : ℕ) (i : ℤ) : mapEndTopDef (n.prOf p D i) = n.eq5.cell (mulPowTheorem p D ⁻¹' {i}) :=
  mapEnd_variableImp_indicator_one ((measurableSet_mulPow p D).field91 i)
private theorem summable_eq_gt_pow_mul_dimOf_mapEnd {p : ℕ} (hp : p ≠ 0) (D : ℕ) :
    Summable fun i : ℤ => (i : ℝ) ^ 2 * FinSystem.dimOf (mapEndTopDef (n.prOf p D i)) := by
  refine (n.up.summable_eq_gt_pow (δ := ((p : ℝ) ^ D)⁻¹) (by positivity)).congr fun i => congrArg _ ?_
  have cell : mulPowTheorem p D ⁻¹' {i} = mulPowTheorem p D ⁻¹' Set.Ici i \ mulPowTheorem p D ⁻¹' Set.Ici (i + 1) := Set.ext fun a => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ici]
    omega
  have field91 := (measurableSet_mulPow p D).measurableSet_inv2
  rw [mapEnd_prOf_eq, ← FinSystem.eq_dimOf, n.eq5.measurableSetImpCell _ (field91 _), cell,
    measureReal_sdiff (Set.preimage_mono (Set.Ici_subset_Ici.2 (by omega))) (field91 _),
    ← n.eq5.measurableSetImpCell _ (field91 _), ← n.eq5.measurableSetImpCell _ (field91 _), mulPow_inv_ici_eq hp, mulPow_inv_ici_eq hp,
    cell_ici_eq_step, cell_ici_eq_step, div_eq_mul_inv, div_eq_mul_inv]
theorem aux496 {p : ℕ} (hp : p ≠ 0) (D : ℕ) : ∃ G : ImpIdemMulEqNe M, (∀ i, G.π i = n.prOf p D i) ∧
    (∀ φ : ℤ → K, G.aux43 φ = n.aux43 fun a => φ (mulPowTheorem p D a)) ∧ (∀ i : ℤ, G.iSupGeDef i = n.up.step (i / (p : ℝ) ^ D)) ∧
    ∀ i : ℤ, G.ltLt i = ⨆ b > -(i / (p : ℝ) ^ D), n.field98.step b := by
  have simp := measurableSet_mulPow p D
  have join : ∀ T : Set ℤ, ⨆ l ∈ T, mapEndTopDef (n.prOf p D l) = n.eq5.cell (mulPowTheorem p D ⁻¹' T) := fun T => by
    simp only [mapEnd_prOf_eq]
    exact (NSAux13.cell_inv_eq_iSup n.eq5 simp.field91 simp.abs3 T).symm
  let G : ImpIdemMulEqNe M :=
    { π := n.prOf p D
      idem i := variableImp_indicator_one_imp (simp.field91 i)
      neImpImp i j hij := mapEnd_eq_bot_iff.1 <| (congrArg mapEndTopDef (variableImp_indicator_one_imp_mul_variableImp (simp.field91 i) (simp.field91 j))).trans <| by
        rw [mapEnd_variableImp_indicator_one ((simp.field91 i).inter (simp.field91 j)),
          ((Set.disjoint_singleton.2 hij).preimage _).inter_eq, n.eq5.cell_empty_eq_bot]
      total := (iSup_congr (n.mapEnd_prOf_eq p D)).trans (NSAux13.iSup_cell_inv_eq n.eq5 simp.field91 simp.abs3)
      sq := n.summable_eq_gt_pow_mul_dimOf_mapEnd hp D }
  refine ⟨G, fun _ => rfl, fun φ => G.eq309 fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [G.aux_mul_eq_smul]
    exact (variableImp_mul_variableImp_indicator (simp.map φ) (simp.field91 i) fun _ ha => congrArg φ ha).symm
  · exact (join (Set.Ici i)).trans (by rw [mulPow_inv_ici_eq hp, cell_ici_eq_step])
  · refine (join (Set.Iio i)).trans ?_
    rw [← Set.compl_Ici, Set.preimage_compl, mulPow_inv_ici_eq hp, Set.compl_Ici, NSAux13.cell_iio_eq_iSup]
    simp only [cell_iic_sub_eq]
theorem map_theoremHom_toMonoidHom_tor {Φ : M.toLatticeSystem.Hom M'.toLatticeSystem} (h : FinSystem.FintypeSubDimOf Φ) (p D : ℕ) (t : Kˣ) :
    Units.map (theoremHomTov747052 Φ).toMonoidHom (n.tor p D t) = (n.map h).tor p D t := Units.ext (n.theoremHom_aux_eq_map h _)
end Struct66

structure MeasurableMemMemLp (C : MeasureFinIsFiniteMeasure X (M.Sub Unit)) (h : X → ℝ) : Prop where
  field91 : Measurable h
  mem : MemLp h 2 C.ν
def toLpSubToLp {C : MeasureFinIsFiniteMeasure X (M.Sub Unit)} {h : X → ℝ} (hh : MeasurableMemMemLp C h) : Struct66 M :=
  ⟨C.fn162 (hh.mem.toLp h), C.fn162 (-hh.mem.toLp h), C.opposite_sub _⟩
section
variable {C : MeasureFinIsFiniteMeasure X (M.Sub Unit)} {h : X → ℝ} (hh : MeasurableMemMemLp C h)
private theorem toLp_step_eq_cell (a : ℝ) : (toLpSubToLp hh).up.step a = C.cell {x | a ≤ h x} :=
  C.step_eq_cell_abs _ hh.field91 hh.mem.coeFn_toLp a
private theorem toLp_step_eq_cell_abs_le_sub (a : ℝ) : (toLpSubToLp hh).field98.step a = C.cell {x | a ≤ -h x} :=
  C.step_eq_cell_abs _ hh.field91.neg ((Lp.coeFn_neg _).trans hh.mem.coeFn_toLp.neg) a
theorem toLp_aux_eq_variableImp {f : ℝ → K} (hf : MeasurableSetInvRange f) : (toLpSubToLp hh).aux43 f = variableImpTheorem C (f ∘ h) :=
  variableImp_eq_variableImp_comp hh.field91 (fun _ => (toLpSubToLp hh).cell_eq_cell4 (C := C.pullback h hh.field91) (fun a => (toLp_step_eq_cell hh a).symm)
    fun a => (congrArg C.cell (Set.ext fun _ => neg_le_neg_iff.symm)).trans (toLp_step_eq_cell_abs_le_sub hh (-a)).symm) hf
theorem toLp_eq {n : Struct66 M} (h₁ : ∀ a, C.cell {x | a ≤ h x} = n.up.step a)
    (h₂ : ∀ a, C.cell {x | a ≤ -h x} = n.field98.step a) : toLpSubToLp hh = n :=
  Struct66.ext (RFiltration.ext (funext fun a => (toLp_step_eq_cell hh a).trans (h₁ a)))
    (RFiltration.ext (funext fun a => (toLp_step_eq_cell_abs_le_sub hh a).trans (h₂ a)))
end

end CoreLib.JetTheory
