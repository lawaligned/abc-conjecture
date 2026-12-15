module

public import Arithmetic.CoreLib.ModP.ISupGeDef
public import Arithmetic.CoreLib.RFiltration.Lemmas

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace CoreLib.JetTheory.NSAux13
open CoreLib.ModP

section Sec67
variable {X β : Type} [MeasurableSpace X] {f : X → β}

omit [MeasurableSpace X] in
theorem inv_eq_inter_range (f : X → β) (T : Set β) :
    f ⁻¹' T = ⋃ k : ↥(T ∩ Set.range f), f ⁻¹' {k.1} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨fun h => ⟨⟨f x, h, x, rfl⟩, rfl⟩, fun ⟨k, e⟩ => e ▸ k.2.1⟩

theorem measurableSet_inv (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) (T : Set β) :
    MeasurableSet (f ⁻¹' T) := by
  have := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [inv_eq_inter_range]
  exact .iUnion fun k => hm k

theorem summable_eq_gt_real (ν : Measure X) [IsFiniteMeasure ν] (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) :
    Summable fun k => ν.real (f ⁻¹' {k}) :=
  summable_of_sum_le (c := ν.real Set.univ) (fun _ => measureReal_nonneg) fun s => by
    rw [sum_measureReal_preimage_singleton s fun k _ => hm k]
    exact measureReal_mono (Set.subset_univ _)

variable {L : Type*} [ValLattice L] (C : MeasureFinIsFiniteMeasure X L)

theorem cell_le_cell {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F := C.le174 hE hF h.eventuallyLE

theorem cell_eq_iSup_cell {J : Type} [Countable J] {E : J → Set X} (hE : ∀ j, MeasurableSet (E j)) :
    C.cell (⋃ j, E j) = ⨆ j, C.cell (E j) := by
  rcases isEmpty_or_nonempty J with _ | _
  · rw [Set.iUnion_of_empty, iSup_of_empty, C.cell_empty_eq_bot]
  · obtain ⟨g, hg⟩ := exists_surjective_nat J
    rw [← hg.iUnion_comp, ← hg.iSup_comp]
    exact C.cell_eq_iSup_cell2 fun n => hE (g n)

theorem cell_inv_eq_iSup (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) (T : Set β) :
    C.cell (f ⁻¹' T) = ⨆ k ∈ T, C.cell (f ⁻¹' {k}) := by
  have := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  refine le_antisymm ?_ (iSup₂_le fun k hk => cell_le_cell C (hm k) (measurableSet_inv hm hc T)
    (Set.preimage_mono (Set.singleton_subset_iff.2 hk)))
  rw [inv_eq_inter_range, cell_eq_iSup_cell C fun k => hm _]
  exact iSup_le fun k => le_iSup₂_of_le k.1 k.2.1 le_rfl

theorem iSup_cell_inv_eq (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    ⨆ k, C.cell (f ⁻¹' {k}) = ⊤ := by
  simpa [C.cellUnivEq] using (cell_inv_eq_iSup C hm hc Set.univ).symm

theorem tendsto_finset_eq_gt_cell_inv_set (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    Tendsto (fun s : Finset β => val (C.cell (f ⁻¹' (s : Set β))ᶜ)) atTop (𝓝 0) := by
  classical
  have field91 := measurableSet_inv hm hc
  have mono : Monotone fun s : Finset β => C.cell (f ⁻¹' (s : Set β)) := fun s t h =>
    cell_le_cell C (field91 _) (field91 _) (Set.preimage_mono h)
  have top : ⨆ s : Finset β, C.cell (f ⁻¹' (s : Set β)) = C.cell Set.univ := by
    rw [C.cellUnivEq, ← top_le_iff, ← iSup_cell_inv_eq C hm hc]
    exact iSup_le fun k => le_iSup_of_le {k} (by rw [Finset.coe_singleton])
  have lim := (ValLattice.tendsto_eq_gt_atTop_iSup mono).const_sub (C.ν.real Set.univ)
  rw [top, C.measurableSetImpCell _ .univ, sub_self] at lim
  exact lim.congr fun s => by rw [C.measurableSetImpCell _ (field91 _), C.measurableSetImpCell _ (field91 _).compl, measureReal_compl (field91 _)]
end Sec67

theorem aux87 {P : Set ℝ → Prop} (Ici : ∀ a, P (Set.Ici a)) (Iic : ∀ a, P (Set.Iic a))
    (empty : P ∅) (univ : P Set.univ)
    (iUnion : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋃ n, E n))
    (iInter : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋂ n, E n))
    {E : Set ℝ} (hE : MeasurableSet E) : P E := by
  have gen : Real.measurableSpace = .generateFrom (Set.range Set.Ici) :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ici ℝ)
  have both : ∀ E, MeasurableSet[.generateFrom (Set.range Set.Ici)] E → P E ∧ P Eᶜ := fun E hE => by
    induction E, hE using MeasurableSpace.generateFrom_induction with
    | hC E mem _ =>
      obtain ⟨a, rfl⟩ := mem
      obtain ⟨u, -, lt, lim⟩ := exists_seq_strictMono_tendsto a
      refine ⟨Ici a, ?_⟩
      rw [Set.compl_Ici, ← iUnion_Iic_eq_Iio_of_lt_of_tendsto lt lim]
      exact iUnion _ (fun _ => measurableSet_Iic) fun n => Iic _
    | empty => exact ⟨empty, Set.compl_empty ▸ univ⟩
    | compl E _ h => exact ⟨h.2, (compl_compl E).symm ▸ h.1⟩
    | iUnion E hE h =>
      have field91 : ∀ n, MeasurableSet (E n) := fun n => gen.ge _ (hE n)
      refine ⟨iUnion E field91 fun n => (h n).1, ?_⟩
      rw [Set.compl_iUnion]
      exact iInter _ (fun n => (field91 n).compl) fun n => (h n).2
  exact (both E (gen.le _ hE)).1

section Line
variable {L : Type*} [ValLattice L]

theorem cell_eq_cell2 {C C' : MeasureFinIsFiniteMeasure ℝ L} (Ici : ∀ a, C.cell (Set.Ici a) = C'.cell (Set.Ici a))
    (Iic : ∀ a, C.cell (Set.Iic a) = C'.cell (Set.Iic a)) {E : Set ℝ} (hE : MeasurableSet E) :
    C.cell E = C'.cell E :=
  aux87 (P := fun E => C.cell E = C'.cell E) Ici Iic (by rw [C.cell_empty_eq_bot, C'.cell_empty_eq_bot])
    (by rw [C.cellUnivEq, C'.cellUnivEq])
    (fun E hE h => by rw [C.cell_eq_iSup_cell2 hE, C'.cell_eq_iSup_cell2 hE, iSup_congr h])
    (fun E hE h => by rw [C.cell_eq_iInf_cell hE, C'.cell_eq_iInf_cell hE, iInf_congr h]) hE

theorem cell_iio_eq_iSup (C : MeasureFinIsFiniteMeasure ℝ L) (a : ℝ) : C.cell (Set.Iio a) = ⨆ b > -a, C.cell (Set.Iic (-b)) := by
  refine le_antisymm ?_ (iSup₂_le fun b hb => cell_le_cell C measurableSet_Iic measurableSet_Iio
    (Set.Iic_subset_Iio.2 (neg_lt.1 hb)))
  obtain ⟨u, -, lt, lim⟩ := exists_seq_strictMono_tendsto a
  rw [← iUnion_Iic_eq_Iio_of_lt_of_tendsto lt lim, C.cell_eq_iSup_cell2 fun _ => measurableSet_Iic]
  exact iSup_le fun n => le_iSup₂_of_le (-u n) (neg_lt_neg (lt n)) (by rw [neg_neg])
end Line

variable {K : Type} [Field K] {M : FinSystem.{0} K} {e φ : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}

theorem mapEnd_smul_eq_mapEnd {a : K} (ha : a ≠ 0) (φ : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : mapEndTopDef (a • φ) = mapEndTopDef φ :=
  le_antisymm (LatticeSystem.Sub.mapEnd_smul_le_mapEnd a φ ⊤)
    ((congrArg mapEndTopDef (inv_smul_smul₀ ha φ)).ge.trans (LatticeSystem.Sub.mapEnd_smul_le_mapEnd a⁻¹ (a • φ) ⊤))

theorem eq363 {J : Type} {π : J → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (top : ⨆ j, mapEndTopDef (π j) = ⊤) {u v : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}
    (h : ∀ j, u * π j = v * π j) : u = v := by
  rw [← sub_eq_zero, ← mapEnd_eq_bot_iff, mapEndTopDef, ← top, FinSystem.iSup_sub_mapEnd_eq]
  exact iSup_eq_bot.2 fun j => by rw [← mapEnd_mul_eq_mapEnd2, sub_mul, h, sub_self, mapEnd_eq_bot_iff]

theorem mapEnd_le {S T : M.Sub Unit} {α : Type*} {l : Filter α} [l.NeBot] {ψ : α → M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'}
    (lim : Tendsto (fun n => FinSystem.fn262 (φ - ψ n)) l (𝓝 0)) (h : ∀ n, S.mapEnd (ψ n) ≤ T) : S.mapEnd φ ≤ T := by
  refine FinSystem.le100 (T := fun n => mapEndTopDef (φ - ψ n)) lim (.of_forall fun n => ?_)
  conv_lhs => rw [← add_sub_cancel (ψ n) φ]
  exact (LatticeSystem.Sub.mapEnd_add_le_mapEnd _ _ S).trans (sup_le_sup (h n) (mapEnd_le_mapEnd2 _ S))

theorem commute6 (he : e * e = e) (h₁ : Stab φ (mapEndTopDef e)) (h₂ : Stab φ (mapEndTopDef (1 - e))) : Commute e φ := by
  have image : e * (φ * e) = φ * e := (mapEnd_le_mapEnd_iff he).1 ((mapEnd_mul_eq_mapEnd2 φ e).trans_le h₁)
  have kernel : (1 - e) * (φ * (1 - e)) = φ * (1 - e) :=
    (mapEnd_le_mapEnd_iff (IsIdempotentElem.one_sub he)).1 ((mapEnd_mul_eq_mapEnd2 φ _).trans_le h₂)
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, mul_sub, image, sub_eq_zero] at kernel
  exact kernel

theorem stab_mapEnd (h : Commute e φ) : Stab φ (mapEndTopDef e) := by
  rw [Stab, ← mapEnd_mul_eq_mapEnd2, ← h.eq]
  exact mapEnd_mul_le_mapEnd e φ

theorem stab_cell (C : MeasureFinIsFiniteMeasure ℝ (M.Sub Unit)) (Ici : ∀ a, Stab φ (C.cell (Set.Ici a)))
    (Iic : ∀ a, Stab φ (C.cell (Set.Iic a))) {E : Set ℝ} (hE : MeasurableSet E) : Stab φ (C.cell E) := by
  refine aux87 (P := fun E => Stab φ (C.cell E)) Ici Iic ?_ ?_ (fun E hE h => ?_) (fun E hE h => ?_) hE
  · rw [C.cell_empty_eq_bot]
    exact (LatticeSystem.Sub.bot_sub_mapEnd_eq φ).le
  · rw [C.cellUnivEq]
    exact le_top
  · rw [C.cell_eq_iSup_cell2 hE, Stab, FinSystem.iSup_sub_mapEnd_eq]
    exact iSup_mono h
  · rw [C.cell_eq_iInf_cell hE]
    exact le_iInf fun n => (LatticeSystem.Sub.mapEnd_le_mapEnd φ (iInf_le _ n)).trans (h n)

end CoreLib.JetTheory.NSAux13
