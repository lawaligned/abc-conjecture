module

public import Arithmetic.CoreLib.RFiltration.ExistsFinsetEq
public import Arithmetic.CoreLib.RFiltration.StepLeStepAdd

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone ModularVal RFiltration

theorem real_le_real {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : ℕ → Set X} (anti : Antitone C) (field91 : ∀ n, MeasurableSet (C n)) {D : Set X}
    (h : ∀ n, ν.real D ≤ μ.real (C n)) : ν.real D ≤ μ.real (⋂ n, C n) :=
  ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (field91 n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩)) h

theorem real_le {X J : Type*} [MeasurableSpace X] [Countable J] {μ : Measure X}
    [IsFiniteMeasure μ] {A : J → Set X} {c : ℝ} (h : ∀ s : Finset J, μ.real (⋃ j ∈ s, A j) ≤ c) :
    μ.real (⋃ j, A j) ≤ c := by
  have mono : Monotone fun s : Finset J => ⋃ j ∈ s, A j := fun s t hst => biUnion_subset_biUnion_left hst
  rw [iUnion_eq_iUnion_finset]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop mono)) h

theorem eq122 {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (fst : μ.map Prod.fst = ν.map Prod.fst) (snd : μ.map Prod.snd = ν.map Prod.snd)
    (hi : ∀ c c', ν.real (Ioi c ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ Ici c'))
    (hs : ∀ c c', ν.real (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')) : μ = ν := by
  refine eq91 fun c c' => ?_
  let ε : ℕ → ℝ := fun n => 1 / (n + 1)
  have pos : ∀ n, 0 < ε n := fun n => Nat.one_div_pos_of_nat
  have anti : ∀ a, Antitone fun n => Ici (a - ε n) := fun a m n hmn =>
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  have sub : ∀ a n, Ici a ⊆ Ioi (a - ε n) := fun a n => Ici_subset_Ioi.2 (sub_lt_self a (pos n))
  have small : ∀ {a a' b b' : ℝ}, b < a → b' < a' → ∃ n, b < a - ε n ∧ b' < a' - ε n := fun h h' => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 h) (sub_pos.2 h'))
    exact ⟨n, lt_sub_comm.1 (hn.trans_le (min_le_left _ _)), lt_sub_comm.1 (hn.trans_le (min_le_right _ _))⟩
  have lim : ∀ {a b : ℝ}, (∀ n, a - ε n ≤ b) → a ≤ b := fun h => not_lt.1 fun l =>
    (small l l).elim fun n hn => hn.1.not_ge (h n)
  have inter : ν.real (Ici c ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ Ici c') :=
    (real_le_real (C := fun n => Ici (c - ε n) ×ˢ Ici (c' - ε n))
      (fun m n hmn => prod_mono (anti c hmn) (anti c' hmn)) (fun n => measurableSet_Ici.prod measurableSet_Ici)
      fun n => (measureReal_mono (prod_mono (sub c n) (sub c' n))).trans (hi _ _)).trans
    (measureReal_mono fun p hp => ⟨lim fun n => (mem_iInter.1 hp n).1, lim fun n => (mem_iInter.1 hp n).2⟩)
  have union : ν.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') := by
    refine (real_le_real (C := fun n => Ici (c - ε n) ×ˢ univ ∪ univ ×ˢ Ici (c' - ε n))
      (fun m n hmn => union_subset_union (prod_mono (anti c hmn) le_rfl) (prod_mono le_rfl (anti c' hmn)))
      (fun n => (measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici))
      fun n => (measureReal_mono (union_subset_union (prod_mono (sub c n) le_rfl)
        (prod_mono le_rfl (sub c' n)))).trans (hs _ _)).trans (measureReal_mono fun p hp => ?_)
    by_contra hn
    simp only [mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and, not_or, not_le, mem_iInter] at hn hp
    obtain ⟨n, h₁, h₂⟩ := small hn.1 hn.2
    exact (hp n).elim h₁.not_ge h₂.not_ge
  have modular : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ],
      ρ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') + ρ.real (Ici c ×ˢ Ici c') =
        (ρ.map Prod.fst).real (Ici c) + (ρ.map Prod.snd).real (Ici c') := fun ρ _ => by
    rw [map_measureReal_apply measurable_fst measurableSet_Ici, map_measureReal_apply measurable_snd measurableSet_Ici,
      ← prod_univ, ← univ_prod, ← measureReal_union_add_inter (MeasurableSet.univ.prod measurableSet_Ici),
      prod_inter_prod, inter_univ, univ_inter]
  have h₁ := modular μ
  have h₂ := modular ν
  rw [fst, snd] at h₁
  linarith

structure BotMemTop {L : Type*} [ValLattice L] (𝒜 ℬ : Sublattice L) : Prop where
  bot : ⊥ ∈ 𝒜
  top : ⊤ ∈ 𝒜
  bot' : ⊥ ∈ ℬ
  top' : ⊤ ∈ ℬ
  mul : ∀ U ∈ 𝒜, ∀ V ∈ ℬ, val (U ⊓ V) = val U * val V

namespace BotMemTop
variable {L : Type*} [ValLattice L] {𝒜 ℬ : Sublattice L} (h : BotMemTop 𝒜 ℬ)
include h

theorem le70 {U U' V : L} (hU : U ∈ 𝒜) (hU' : U' ∈ 𝒜) (hV : V ∈ ℬ) : (U ⊔ U') ⊓ V ≤ U ⊓ V ⊔ U' ⊓ V := by
  refine (eq179 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).ge
  have h₁ := modular (U ⊓ V) (U' ⊓ V)
  rw [← inf_inf_distrib_right, h.mul _ hU _ hV, h.mul _ hU' _ hV, h.mul _ (𝒜.inf_mem hU hU') _ hV] at h₁
  rw [h.mul _ (𝒜.sup_mem hU hU') _ hV, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (modular U U')]
  exact le_of_eq (by ring)

variable {y y' z z' : RFiltration L} (hy : ∀ a, y.step a ∈ 𝒜) (hz : ∀ a, z.step a ∈ ℬ)
include hy hz

theorem joint_eq_prod_lawOn : joint y z = y.lawOn.prod z.lawOn :=
  joint_eq y z fun a b => by rw [measureReal_prod_prod, real_ici_eq_step, real_ici_eq_step, h.mul _ (hy a) _ (hz b)]

variable (hy' : ∀ a, y'.step a ∈ 𝒜) (hz' : ∀ a, z'.step a ∈ ℬ)
include hy' hz'

theorem joint_prod_joint_real_univ_union_mem {J : Type*} (s : Finset J) {U V : J → L} {A B : J → Set (ℝ × ℝ)} (hU : ∀ j, ExistsFinsetEq y y' (U j) (A j))
    (hV : ∀ j, ExistsFinsetEq z z' (V j) (B j)) {W : L} (hW : ∀ j ∈ s, U j ⊓ V j ≤ W) {U₀ l2 l3 : L}
    {A₀ S2 S3 : Set (ℝ × ℝ)} (h₀ : ExistsFinsetEq y y' U₀ A₀) (hp : ExistsFinsetEq z z' l2 S2) (hm : ExistsFinsetEq z z' l3 S3)
    (h6 : U₀ ⊓ l2 ≤ W) :
    ((joint y y').prod (joint z z')).real ((A₀ ×ˢ univ ∪ ⋃ j ∈ s, A j ×ˢ B j) ∩ univ ×ˢ (S2 \ S3)) ≤
      rel (W ⊓ l2) l3 := by
  classical
  have h8 : ∀ {U A}, ExistsFinsetEq y y' U A → U ∈ 𝒜 := fun k => k.mem61 h.bot h.top hy hy'
  have h9 : ∀ {V B}, ExistsFinsetEq z z' V B → V ∈ ℬ := fun k => k.mem61 h.bot' h.top' hz hz'
  induction s using Finset.induction_on generalizing U₀ l2 l3 A₀ S2 S3 with
  | empty =>
    refine le_trans (le_of_eq ?_) (rel_le_rel7 (le_inf h6 inf_le_right) l3)
    have split := measureReal_inter_add_sdiff (μ := joint z z') (s := S2) hm.measurableSet2 (measure_ne_top _ _)
    rw [rel, inf_assoc, h.mul _ (h8 h₀) _ (h9 hp), h.mul _ (h8 h₀) _ (h9 (hp.aux41 hm)), h₀.eq105,
      hp.eq105, (hp.aux41 hm).eq105, ← split]
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty, prod_inter_prod, inter_univ,
      univ_inter, measureReal_prod_prod]
    ring
  | insert j s _ ih =>
    have hW' : ∀ i ∈ s, U i ⊓ V i ≤ W := fun i hi => hW i (Finset.mem_insert_of_mem hi)
    have inside := ih hW' (h₀.aux20 (hU j)) (hp.aux41 (hV j)) hm
      ((h.le70 (h8 h₀) (h8 (hU j)) (h9 (hp.aux41 (hV j)))).trans (sup_le
        ((inf_le_inf_left _ inf_le_left).trans h6)
        ((inf_le_inf_left _ inf_le_right).trans (hW j (Finset.mem_insert_self j s)))))
    have absNodeEq := ih hW' h₀ hp (hm.aux20 (hV j)) h6
    have termPredEval := add_le_add9 (W ⊓ l2) l3 (V j)
    refine le_trans (le_trans (measureReal_mono ?_) (measureReal_union_le _ _)) ((add_le_add inside absNodeEq).trans ?_)
    · rintro ⟨p, q⟩
      rw [Finset.set_biUnion_insert]
      simp only [mem_inter_iff, mem_union, mem_prod, mem_univ, Set.mem_sdiff, true_and, and_true]
      tauto
    · simp only [rel]
      rw [show W ⊓ (l2 ⊓ V j) ⊓ l3 = W ⊓ l2 ⊓ (l3 ⊓ V j) by ac_rfl, ← inf_assoc W l2 (V j)]
      linarith

theorem joint_prod_joint_real_aux_le {J : Type*} [Countable J] (p q : J → withBotDefAux) {W : L}
    (hW : ∀ j, fn110 y y' (p j) ⊓ fn110 z z' (q j) ≤ W) :
    ((joint y y').prod (joint z z')).real (⋃ j, aux22 (p j) ×ˢ aux22 (q j)) ≤ val W :=
  real_le fun s => by
    have := h.joint_prod_joint_real_univ_union_mem hy hz hy' hz' s (fun j => .existsFinset_aux (p j)) (fun j => .existsFinset_aux (q j)) (fun j _ => hW j)
      .bot_bot .top .bot_bot (inf_le_left.trans bot_le)
    simpa [rel, ValLattice.val_bot] using this

theorem joint_prod_joint_real (c c' : ℝ) :
    ((joint y y').prod (joint z z')).real ((fun r => r.1 + r.2) ⁻¹' Ioi c ×ˢ Ioi c') ≤
      val ((y ⊞₂ z).step c ⊓ (y' ⊞₂ z').step c') := by
  refine le_trans (measureReal_mono fun r hr => ?_) (h.joint_prod_joint_real_aux_le hy hz hy' hz' (J := ℚ × ℚ)
    (fun a => (((a.1 : ℝ) : WithBot ℝ), ((a.2 : ℝ) : WithBot ℝ)))
    (fun a => (((c - a.1 : ℝ) : WithBot ℝ), ((c' - a.2 : ℝ) : WithBot ℝ))) fun a => ?_)
  · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c < r.1.1 + r.2.1 from hr.1))
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c' < r.1.2 + r.2.2 from hr.2))
    refine mem_iUnion.2 ⟨(a, b), ?_⟩
    simp only [aux22, eq_ici, mem_prod, mem_Ici]
    exact ⟨⟨ha'.le, hb'.le⟩, by linarith, by linarith⟩
  · simp only [fn110, recBot_eq_step]
    rw [inf_inf_inf_comm]
    exact inf_le_inf (by simpa using step_le_step_add y z a.1 (c - a.1))
      (by simpa using step_le_step_add y' z' a.2 (c' - a.2))

theorem joint_prod_joint_real_eq_gt_one (c c' : ℝ) :
    ((joint y y').prod (joint z z')).real ((fun r => r.1 + r.2) ⁻¹' (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c')) ≤
      val ((y ⊞₂ z).step c ⊔ (y' ⊞₂ z').step c') := by
  refine le_trans (measureReal_mono fun r hr => ?_) (h.joint_prod_joint_real_aux_le hy hz hy' hz' (J := ℚ ⊕ ℚ)
    (Sum.elim (fun a => (((a : ℝ) : WithBot ℝ), ⊥)) fun a => (⊥, ((a : ℝ) : WithBot ℝ)))
    (Sum.elim (fun a => (((c - a : ℝ) : WithBot ℝ), ⊥)) fun a => (⊥, ((c' - a : ℝ) : WithBot ℝ))) ?_)
  · rcases hr with hr | hr
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c < r.1.1 + r.2.1 from hr.1))
      refine mem_iUnion.2 ⟨.inl a, ?_⟩
      simp only [Sum.elim_inl, aux22, eq_ici, bot_eq_univ, mem_prod, mem_Ici, mem_univ, and_true]
      exact ⟨ha'.le, by linarith⟩
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c' < r.1.2 + r.2.2 from hr.2))
      refine mem_iUnion.2 ⟨.inr a, ?_⟩
      simp only [Sum.elim_inr, aux22, eq_ici, bot_eq_univ, mem_prod, mem_Ici, mem_univ, true_and]
      exact ⟨ha'.le, by linarith⟩
  · rintro (a | a)
    · exact le_sup_of_le_left (by simpa [fn110] using step_le_step_add y z a (c - a))
    · exact le_sup_of_le_right (by simpa [fn110] using step_le_step_add y' z' a (c' - a))

theorem joint_eq_joint_joint_map_eq : joint (y ⊞₂ z) (y' ⊞₂ z') = ((joint y y').prod (joint z z')).map fun r => r.1 + r.2 := by
  have add : Measurable fun r : (ℝ × ℝ) × ℝ × ℝ => r.1 + r.2 := measurable_add
  refine eq122 ?_ ?_ (fun c c' => ?_) fun c c' => ?_
  · rw [joint_map_eq_lawOn2, lawOn_eq_joint_map, h.joint_eq_prod_lawOn hy hz, ← joint_map_eq_lawOn2 y y', ← joint_map_eq_lawOn2 z z',
      Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map measurable_add (measurable_fst.prodMap measurable_fst), Measure.map_map measurable_fst add]
    rfl
  · rw [joint_map_eq_lawOn, lawOn_eq_joint_map, h.joint_eq_prod_lawOn hy' hz', ← joint_map_eq_lawOn y y', ← joint_map_eq_lawOn z z',
      Measure.map_prod_map _ _ measurable_snd measurable_snd,
      Measure.map_map measurable_add (measurable_snd.prodMap measurable_snd), Measure.map_map measurable_snd add]
    rfl
  · rw [map_measureReal_apply add (measurableSet_Ioi.prod measurableSet_Ioi), joint_real_ici_eq_step]
    exact h.joint_prod_joint_real hy hz hy' hz' c c'
  · have shape := ((ExistsFinsetEq.existsFinset_aux (x := y ⊞₂ z) (y := y' ⊞₂ z') (c, ⊥)).aux20 (.existsFinset_aux (⊥, c'))).eq105
    simp only [fn110, aux22, recBot_eq_step, recBot_bot_eq_top, inf_top_eq, top_inf_eq, eq_ici, bot_eq_univ] at shape
    rw [map_measureReal_apply add ((measurableSet_Ioi.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ioi)),
      ← shape]
    exact h.joint_prod_joint_real_eq_gt_one hy hz hy' hz' c c'

theorem dist_pow_eq_dist_pow_add_dist (hm : totalOf L = 1) (h0 : y.average = y'.average) :
    dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 := by
  have zeroLtAnd : ∀ x x' : RFiltration L, IsProbabilityMeasure (joint x x') := fun x x' =>
    isProbabilityMeasure_iff_real.2 (by rw [joint_real_univ_eq, hm])
  have mem : ∀ x x' : RFiltration L, MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (joint x x') := fun x x' =>
    (memLp_eq_gt_one x x').sub (memLp_eq_gt_joint x x')
  have zero : ∫ p, (p.1 - p.2) ∂joint y y' = 0 := by
    rw [integral_sub (integrable_eq_gt_one_joint y y') (integrable_eq_gt_joint y y'), ← average_eq_integral_one_joint, ← average_eq_integral_joint, h0, sub_self]
  have i₁ := (mem y y').integrable_sq.comp_fst (joint z z')
  have i₂ := (mem z z').integrable_sq.comp_snd (joint y y')
  have i₃ := (((mem y y').integrable one_le_two).mul_prod ((mem z z').integrable one_le_two)).const_mul 2
  rw [dist_pow_eq_integral_pow, dist_pow_eq_integral_pow, dist_pow_eq_integral_pow, h.joint_eq_joint_joint_map_eq hy hz hy' hz', integral_map (by fun_prop) (by fun_prop)]
  calc _ = ∫ r, ((r.1.1 - r.1.2) ^ 2 + (r.2.1 - r.2.2) ^ 2 + 2 * ((r.1.1 - r.1.2) * (r.2.1 - r.2.2)))
        ∂(joint y y').prod (joint z z') :=
        integral_congr_ae (.of_forall fun r => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    _ = _ := by
      rw [integral_add (by exact i₁.add i₂) i₃, integral_add i₁ i₂, integral_const_mul,
        integral_prod_mul (fun p : ℝ × ℝ => p.1 - p.2) fun p : ℝ × ℝ => p.1 - p.2, zero,
        integral_fun_fst fun p : ℝ × ℝ => (p.1 - p.2) ^ 2, integral_fun_snd fun p : ℝ × ℝ => (p.1 - p.2) ^ 2]
      simp
end BotMemTop

end CoreLib
