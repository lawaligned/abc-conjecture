module

public import Arithmetic.CoreLib.MeasureFinIsFiniteMeasure.MeasureFinIsFiniteMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace CoreLib.NSStruct8
variable {B : Type*} [BooleanAlgebra B]

def idealDivIsPrime (B : Type*) [BooleanAlgebra B] := {I : Order.Ideal B // I.IsPrime}

def fn112 (b : B) : Set (idealDivIsPrime B) := {I | b ∉ I.1}

theorem top_eq_univ2 : fn112 (⊤ : B) = univ := eq_univ_of_forall fun I => I.2.toIsProper.top_notMem

theorem bot_eq_empty2 : fn112 (⊥ : B) = ∅ := eq_empty_of_forall_notMem fun I h => h I.1.bot_mem

theorem subset2 {a b : B} (h : a ≤ b) : fn112 a ⊆ fn112 b := fun I ha hb => ha (I.1.lower h hb)

theorem eq_union (a b : B) : fn112 (a ⊔ b) = fn112 a ∪ fn112 b := by
  ext I
  simp only [fn112, mem_ofPred_eq, mem_union, Order.Ideal.sup_mem_iff, not_and_or]

theorem eq_inter2 (a b : B) : fn112 (a ⊓ b) = fn112 a ∩ fn112 b :=
  (subset_inter (subset2 inf_le_left) (subset2 inf_le_right)).antisymm
    fun I h hab => (I.2.mem_or_mem hab).elim h.1 h.2

theorem eq283 (a : B) : fn112 aᶜ = (fn112 a)ᶜ := by
  refine (IsCompl.compl_eq (.of_eq ?_ ?_)).symm
  · exact (eq_inter2 _ _).symm.trans (by rw [inf_compl_eq_bot, bot_eq_empty2, bot_eq_empty])
  · exact (eq_union _ _).symm.trans (by rw [sup_compl_eq_top, top_eq_univ2, top_eq_univ])

theorem eq356 (a b : B) : fn112 (a \ b) = fn112 a \ fn112 b := by
  rw [_root_.sdiff_eq, eq_inter2, eq283, Set.sdiff_eq]

theorem mem18 {b : ℕ → B} (anti : Antitone b) (ne : ∀ n, b n ≠ ⊥) : ∃ I, ∀ n, I ∈ fn112 (b n) := by
  let I₀ : Order.Ideal B :=
    { carrier := {c | ∃ n, c ≤ (b n)ᶜ}
      lower' := fun _ _ h ⟨n, hn⟩ => ⟨n, h.trans hn⟩
      nonempty' := ⟨⊥, 0, bot_le⟩
      directed' := fun c ⟨m, hm⟩ d ⟨n, hn⟩ => ⟨(b (max m n))ᶜ, ⟨_, le_rfl⟩,
        hm.trans (compl_le_compl (anti (le_max_left m n))), hn.trans (compl_le_compl (anti (le_max_right m n)))⟩ }
  have proper : I₀.IsProper := Order.Ideal.isProper_of_notMem (p := ⊤) fun ⟨n, hn⟩ =>
    ne n (compl_eq_top.1 (top_le_iff.1 hn))
  obtain ⟨I, hI, max⟩ := proper.exists_le_maximal
  refine ⟨⟨I, max.isPrime⟩, fun n hn => max.toIsProper.top_notMem ?_⟩
  rw [← sup_compl_eq_top (x := b n)]
  exact Order.Ideal.sup_mem hn (hI ⟨n, le_rfl⟩)

theorem eq_bot4 {b : B} (h : fn112 b = ∅) : b = ⊥ := by
  by_contra ne
  obtain ⟨I, hI⟩ := mem18 (b := fun _ => b) antitone_const fun _ => ne
  exact notMem_empty I (h ▸ hI 0)

theorem le210 {a b : B} (h : fn112 a ⊆ fn112 b) : a ≤ b :=
  sdiff_eq_bot_iff.1 (eq_bot4 (by rw [eq356, Set.sdiff_eq_empty.2 h]))

theorem injective_imp_set_idealDiv : Function.Injective (fn112 : B → Set (idealDivIsPrime B)) :=
  fun _ _ h => (le210 h.le).antisymm (le210 h.ge)

theorem isSetRing_range_imp_set : IsSetRing (range (fn112 : B → Set (idealDivIsPrime B))) where
  empty_mem := ⟨⊥, bot_eq_empty2⟩
  union_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, eq_union a b⟩
  sdiff_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, eq356 a b⟩

instance : MeasurableSpace (idealDivIsPrime B) := .generateFrom (range fn112)

theorem measurableSet4 (b : B) : MeasurableSet (fn112 b) := .basic _ ⟨b, rfl⟩

theorem eq_eq2 (v : B → ℝ≥0∞) (bot : v ⊥ = 0) (add : ∀ a b, Disjoint a b → v (a ⊔ b) = v a + v b)
    (fin : ∀ a, v a ≠ ∞) : ∃ ν : Measure (idealDivIsPrime B), ∀ b, ν (fn112 b) = v b := by
  have inv : ∀ b : B, Function.invFun fn112 (fn112 b) = b := Function.leftInverse_invFun injective_imp_set_idealDiv
  let m : AddContent ℝ≥0∞ (range (fn112 : B → Set (idealDivIsPrime B))) :=
    isSetRing_range_imp_set.addContent_of_union (fun s => v (Function.invFun fn112 s))
      (by rw [← bot_eq_empty2, inv, bot]) (by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ h
        rw [← eq_union, inv, inv, inv]
        exact add a b (disjoint_iff.2 (eq_bot4 (by rw [eq_inter2, h.inter_eq]))))
  have hm : ∀ b, m (fn112 b) = v b := fun b => congrArg v (inv b)
  have sub : m.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRing_range_imp_set fun f hf hU hd => ?_
    refine addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_range_imp_set m ?_ ?_ hf hU hd
    · rintro _ ⟨a, rfl⟩
      exact hm a ▸ fin a
    · intro s hs anti empty
      choose b hb using hs
      obtain rfl : s = fun n => fn112 (b n) := funext fun n => (hb n).symm
      have a4 : Antitone b := fun i j h => le210 (anti h)
      obtain ⟨n, hn⟩ : ∃ n, b n = ⊥ := by
        by_contra! ne
        obtain ⟨I, hI⟩ := mem18 a4 ne
        exact notMem_empty I (empty ▸ mem_iInter.2 hI)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
      dsimp only
      rw [hm, le_bot_iff.1 ((a4 hk).trans_eq hn), bot]
  exact ⟨m.measure isSetRing_range_imp_set.isSetSemiring le_rfl sub, fun b =>
    (m.measure_eq isSetRing_range_imp_set.isSetSemiring rfl sub ⟨b, rfl⟩).trans (hm b)⟩

section Cells
variable {L : Type*} [ValLattice L] (ι : BoundedLatticeHom B L)

theorem isFiniteMeasure_and_real_eq : ∃ ν : Measure (idealDivIsPrime B), IsFiniteMeasure ν ∧ ∀ b, ν.real (fn112 b) = val (ι b) := by
  obtain ⟨ν, hν⟩ := eq_eq2 (fun b => ENNReal.ofReal (val (ι b)))
    (by rw [BotHomClass.map_bot ι, ValLattice.val_bot, ENNReal.ofReal_zero]) (fun a b h => by
      have e := ModularVal.modular (ι a) (ι b)
      rw [← SupHomClass.map_sup ι, ← InfHomClass.map_inf ι, h.eq_bot, BotHomClass.map_bot ι, ValLattice.val_bot,
        add_zero] at e
      rw [← ENNReal.ofReal_add (ValLattice.zero_le28 _) (ValLattice.zero_le28 _), ← e]) fun _ => ENNReal.ofReal_ne_top
  refine ⟨ν, ⟨?_⟩, fun b => ?_⟩
  · rw [← top_eq_univ2, hν]
    exact ENNReal.ofReal_lt_top
  · rw [Measure.real, hν, ENNReal.toReal_ofReal (ValLattice.zero_le28 _)]

variable {ι} (inj : Function.Injective ι) {ν : Measure (idealDivIsPrime B)} [IsFiniteMeasure ν]
  (hν : ∀ b, ν.real (fn112 b) = val (ι b))
include inj hν

omit [IsFiniteMeasure ν] in
theorem eq269 {a b : B} (h : fn112 a =ᵐ[ν] fn112 b) : a = b := by
  have le : ∀ {a b : B}, fn112 a ≤ᵐ[ν] fn112 b → a ≤ b := fun {a b} h => by
    refine sdiff_eq_bot_iff.1 (inj ((ValLattice.eq_bot6 ?_).trans ι.map_bot'.symm))
    rw [← hν, eq356, Measure.real, ae_le_set.1 h, ENNReal.toReal_zero]
  exact (le h.le).antisymm (le h.symm.le)

theorem eq171 (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) {E : Set (idealDivIsPrime B)}
    (hE : MeasurableSet E) : ∃ b, E =ᵐ[ν] fn112 b := by
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC t ht => obtain ⟨b, rfl⟩ := ht; exact ⟨b, .rfl⟩
  | empty => exact ⟨⊥, by rw [bot_eq_empty2]⟩
  | compl t _ ih => obtain ⟨b, hb⟩ := ih; exact ⟨bᶜ, by rw [eq283]; exact hb.compl⟩
  | iUnion s _ ih =>
    choose b hb using ih
    have mono : Monotone (partialSups b) := (partialSups b).mono
    obtain ⟨c, hc⟩ := closed _ mono
    have le : ∀ n, partialSups b n ≤ c := fun n =>
      inf_eq_left.1 (inj ((ι.map_inf' _ _).trans
        (inf_eq_left.2 ((le_iSup (fun n => ι (partialSups b n)) n).trans hc.ge))))
    have union : ⋃ n, fn112 (b n) = ⋃ n, fn112 (partialSups b n) := by
      refine (iUnion_mono fun n => subset2 (le_partialSups b n)).antisymm (iUnion_subset fun n => ?_)
      induction n with
      | zero => exact subset_iUnion (fun n => fn112 (b n)) 0
      | succ n ih =>
        rw [partialSups_add_one, eq_union]
        exact union_subset ih (subset_iUnion (fun n => fn112 (b n)) _)
    have lim := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
      (tendsto_measure_iUnion_atTop (μ := ν) (s := fun n => fn112 (partialSups b n)) fun _ _ h => subset2 (mono h))
    have lim' := ValLattice.tendsto_eq_gt_atTop_iSup (a := fun n => ι (partialSups b n)) fun _ _ h => OrderHomClass.mono ι (mono h)
    simp only [← hν, ← hc] at lim'
    refine ⟨c, (EventuallyEqSet.countable_iUnion hb).trans ?_⟩
    rw [union]
    refine ae_eq_of_subset_of_measure_ge (iUnion_subset fun n => subset2 (le n)) ?_
      (MeasurableSet.iUnion fun n => measurableSet4 _).nullMeasurableSet (measure_ne_top _ _)
    exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (tendsto_nhds_unique lim' lim)).le

omit hν in
theorem cell_eq_and_exists (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) :
    ∃ C : MeasureFinIsFiniteMeasure (idealDivIsPrime B) L, (∀ b, C.cell (fn112 b) = ι b) ∧ ∀ E, ∃ b, C.cell E = ι b := by
  obtain ⟨ν, _, hν⟩ := isFiniteMeasure_and_real_eq ι
  have rep : ∀ E : Set (idealDivIsPrime B), ∃ b, MeasurableSet E → E =ᵐ[ν] fn112 b := fun E => by
    by_cases hE : MeasurableSet E
    · exact (eq171 inj hν closed hE).imp fun _ h _ => h
    · exact ⟨⊥, fun h => absurd h hE⟩
  choose r hr using rep
  have uniq : ∀ {E : Set (idealDivIsPrime B)} {b : B}, MeasurableSet E → E =ᵐ[ν] fn112 b → r E = b := fun hE h =>
    eq269 inj hν ((hr _ hE).symm.trans h)
  refine ⟨⟨ν, inferInstance, fun E => ι (r E), ?_, fun E F hE hF => ?_, fun E F hE hF => ?_, fun E hE => ?_⟩,
    fun b => congrArg ι (uniq (measurableSet4 b) .rfl), fun E => ⟨r E, rfl⟩⟩
  · exact (congrArg ι (uniq .univ top_eq_univ2.symm.eventuallyEq)).trans ι.map_top'
  · rw [uniq (hE.inter hF) (eq_inter2 (r E) (r F) ▸ (hr E hE).inter (hr F hF))]
    exact ι.map_inf' _ _
  · rw [uniq (hE.union hF) (eq_union (r E) (r F) ▸ (hr E hE).union (hr F hF))]
    exact ι.map_sup' _ _
  · rw [← hν, measureReal_congr (hr E hE)]
end Cells

end CoreLib.NSStruct8
