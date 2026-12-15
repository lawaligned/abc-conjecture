module

public import Arithmetic.CoreLib.NSAbsFinEq.ProjectiveVarieties
import Arithmetic.CoreLib.NSAbsFinEq.AbsExpLtAbs

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

namespace CoreLib.NSAbsFinEq

theorem measurable2 {α : Type} [MeasurableSpace α] {f : Omega → α} (h : Loc f) : Measurable f := by
  obtain ⟨I, hI⟩ := h
  have : Nonempty α := ⟨f fun _ => 0⟩
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact Measurable.of_discrete.comp (Measurable.of_eval fun n => measurable_pi_apply n.1)

private theorem loc_omega_eq_gt2 (n : CoordIdx) : Loc fun ω : Omega => ω n :=
  ⟨{n}, fun _ _ h => h n (by simp)⟩

theorem measurable_one_omega_imp (g : RenamingGroup) : Measurable (g.1 : Omega → Omega) :=
  Measurable.of_eval fun n => measurable2 ((loc_omega_eq_gt2 n).permute g⁻¹)

theorem map_one_eq_eqGt (g : RenamingGroup) : eqGt12.map g.1 = eqGt12 := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hl : Loc fun ω : Omega => ω ∈ (s : Set CoordIdx).pi t :=
    ⟨s, fun ω ω' h => propext (forall₂_congr fun n hn => by rw [h n hn])⟩
  have hm : MeasurableSet ((s : Set CoordIdx).pi t) := MeasurableSet.pi s.countable_toSet fun n _ => ht n
  have h : eqGt12.real (g.1 ⁻¹' (s : Set CoordIdx).pi t) = eqGt12.real ((s : Set CoordIdx).pi t) := ModP.prOf_permute_eq_prOf g⁻¹ hl
  rw [Measure.map_apply (measurable_one_omega_imp g) hm,
    (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 h]
  exact Measure.infinitePi_pi _ fun n _ => ht n

instance (z : ℝ) : IsProbabilityMeasure (fn34 z) := NSAbsExpLt.isProbabilityMeasure2 z

section Sec102
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
theorem zero_le_iSup3 (p q : Measure α) : 0 ≤ iSupSetAbs p q := Real.iSup_nonneg fun _ => abs_nonneg _
theorem iSup_eq_iSup6 (p q : Measure α) : iSupSetAbs p q = iSupSetAbs q p := by simp only [iSupSetAbs, abs_sub_comm]
@[simp] theorem iSup_eq_zero2 (p : Measure α) : iSupSetAbs p p = 0 := by simp [iSupSetAbs]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]
theorem abs_real_sub_real (A : Set α) : |p.real A - q.real A| ≤ iSupSetAbs p q := by
  refine le_ciSup (f := fun A : Set α => |p.real A - q.real A|) ⟨1, ?_⟩ A
  rintro _ ⟨A, rfl⟩
  have h₁ : p.real A ≤ 1 := measureReal_le_one
  have h₂ : q.real A ≤ 1 := measureReal_le_one
  have h₃ : 0 ≤ p.real A := measureReal_nonneg
  have h₄ : 0 ≤ q.real A := measureReal_nonneg
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem iSup_le_iSup_add : iSupSetAbs p r ≤ iSupSetAbs p q + iSupSetAbs q r :=
  ciSup_le fun A => (abs_sub_le _ _ _).trans (add_le_add (abs_real_sub_real p q A) (abs_real_sub_real q r A))
theorem iSup_map_le_iSup (f : α → β) : iSupSetAbs (p.map f) (q.map f) ≤ iSupSetAbs p q := by
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  exact abs_real_sub_real p q _

private theorem le_add_ofReal_iSup (A : Set α) : p A ≤ q A + ENNReal.ofReal (iSupSetAbs p q) := by
  have h := (abs_sub_le_iff.1 (abs_real_sub_real p q A)).1
  rw [sub_le_iff_le_add'] at h
  have h₂ := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_add measureReal_nonneg (zero_le_iSup3 p q), ofReal_measureReal, ofReal_measureReal] at h₂

private theorem prod_real_le_prod (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q']
    {A : Set (α × β)} (hA : MeasurableSet A) : (p.prod p').real A ≤ (q.prod q').real A + (iSupSetAbs p q + iSupSetAbs p' q') := by
  have h₁ : (p.prod p') A ≤ (q.prod p') A + ENNReal.ofReal (iSupSetAbs p q) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    refine (lintegral_mono fun y => le_add_ofReal_iSup p q _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₂ : (q.prod p') A ≤ (q.prod q') A + ENNReal.ofReal (iSupSetAbs p' q') := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    refine (lintegral_mono fun x => le_add_ofReal_iSup p' q' _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₃ := ENNReal.toReal_mono (by finiteness) (h₁.trans (add_le_add h₂ le_rfl))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (zero_le_iSup3 _ _), ENNReal.toReal_ofReal (zero_le_iSup3 _ _)] at h₃
  simp only [measureReal_def]
  linarith

theorem iSup_prod_le_iSup [Countable β] (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q'] :
    iSupSetAbs (p.prod p') (q.prod q') ≤ iSupSetAbs p q + iSupSetAbs p' q' := by
  refine ciSup_le fun A => ?_
  have hA : MeasurableSet A := by
    have e : A = ⋃ y, ((fun x => (x, y)) ⁻¹' A) ×ˢ {y} := by
      ext ⟨x, y⟩
      simp
    rw [e]
    exact MeasurableSet.iUnion fun y => MeasurableSet.of_discrete.prod MeasurableSet.of_discrete
  have h₁ := prod_real_le_prod p q p' q' hA
  have h₂ := prod_real_le_prod q p q' p' hA
  rw [iSup_eq_iSup6 q p, iSup_eq_iSup6 q' p'] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem iSup_le_sum_iSup [Countable α] {σ : Type} [Fintype σ] (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)] : iSupSetAbs (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, iSupSetAbs (μ a) (ν a) := by
  revert μ ν
  refine Fintype.induction_empty_option (P := fun σ _ => ∀ (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)], iSupSetAbs (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, iSupSetAbs (μ a) (ν a)) ?_ ?_ ?_ σ
  · intro σ τ _ e ih μ ν _ _
    let : Fintype σ := Fintype.ofEquiv τ e.symm
    have h := iSup_map_le_iSup (Measure.pi fun a => μ (e a)) (Measure.pi fun a => ν (e a))
      fun x b => x (e.symm.toEmbedding b)
    rw [NSAbsExpLt.map_eq_gt_eq_gt, NSAbsExpLt.map_eq_gt_eq_gt] at h
    simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at h
    exact h.trans ((ih _ _).trans_eq (e.sum_comp fun b => iSupSetAbs (μ b) (ν b)))
  · intro μ ν _ _
    simp [Subsingleton.elim μ ν]
  · intro σ _ ih μ ν _ _
    have e : ∀ ρ : Option σ → Measure α, ρ = fun o => o.elim (ρ none) fun a => ρ (some a) :=
      fun ρ => funext fun o => by cases o <;> rfl
    have h := iSup_map_le_iSup ((μ none).prod (Measure.pi fun a => μ (some a)))
      ((ν none).prod (Measure.pi fun a => ν (some a))) fun c (o : Option σ) => o.elim c.1 c.2
    rw [NSAbsExpLt.prod_map_option_eq, NSAbsExpLt.prod_map_option_eq, ← e, ← e] at h
    rw [Fintype.sum_option]
    exact h.trans ((iSup_prod_le_iSup _ _ _ _).trans (add_le_add le_rfl (ih _ _)))

theorem iSup_map_le_real {f g : Omega → α} (hf : Loc f) (hg : Loc g) :
    iSupSetAbs (eqGt12.map f) (eqGt12.map g) ≤ eqGt12.real {ω | f ω ≠ g ω} := by
  have key : ∀ (f g : Omega → α) (A : Set α), eqGt12.real (f ⁻¹' A) ≤ eqGt12.real (g ⁻¹' A) + eqGt12.real {ω | f ω ≠ g ω} := by
    intro f g A
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases h : f ω = g ω
    · exact Or.inl (show g ω ∈ A from h ▸ hω)
    · exact Or.inr h
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply (measurable2 hf) MeasurableSet.of_discrete,
    map_measureReal_apply (measurable2 hg) MeasurableSet.of_discrete]
  have h₁ := key f g A
  have h₂ := key g f A
  simp only [ne_comm (a := g _)] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
end Sec102

theorem measurable_eq_gt2 {σ : Type} {Z : σ → Omega → ℤ} (h : ∀ α, Loc (Z α)) : Measurable fun ω α => Z α ω :=
  Measurable.of_eval fun α => measurable2 (h α)

theorem real_abs_eq_gt {σ : Type} [Fintype σ] (Z Z' : σ → Omega → ℤ) :
    eqGt12.real {ω | (fun α => Z α ω) ≠ fun α => Z' α ω} ≤ ∑ α, eqGt12.real {ω | Z α ω ≠ Z' α ω} := by
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_iUnion_fintype_le _)
  exact Set.mem_iUnion.2 (Function.ne_iff.1 hω)

theorem indepFun_eqGt {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] [Countable α] [Countable β] {f : Omega → α} {g : Omega → β} (h : Indep f g) :
    ProbabilityTheory.IndepFun f g eqGt12 := by
  have hf := measurable2 h.1
  have hg := measurable2 h.2.1
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  refine Measure.ext_of_singleton fun c => ?_
  rw [← measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _), ← Set.singleton_prod_singleton,
    measureReal_prod_prod, map_measureReal_apply (hf.prodMk hg) MeasurableSet.of_discrete,
    map_measureReal_apply hf MeasurableSet.of_discrete, map_measureReal_apply hg MeasurableSet.of_discrete]
  exact h.2.2 c.1 c.2

open Classical in
private theorem map_eq_gt_eq3 {τ : Type} [Fintype τ] {w : τ → ℝ} {E : Omega → ∀ β, NSAbsExpLt.box (w β)} (hE : IsUniform E) :
    eqGt12.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => fn34 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := measurable2 (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [NSAbsExpLt.eq_mem_box_card]
  by_cases hx : ∀ β, x β ∈ NSAbsExpLt.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : eqGt12.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

private theorem loc_and_map_eq {σ τ : Type} [Fintype σ] [Fintype τ] {Z : Omega → σ → ℤ} (h : Loc Z) (w : τ → ℝ) :
    ∃ W : τ → Omega → ℤ, (∀ β, Loc (W β)) ∧ (eqGt12.map (fun ω β => W β ω) = Measure.pi fun β => fn34 (w β)) ∧
      ProbabilityTheory.IndepFun (fun ω β => W β ω) Z eqGt12 := by
  classical
  have : Nonempty (∀ β, NSAbsExpLt.box (w β)) := ⟨fun β => ⟨0, NSAbsExpLt.zero_mem_box _⟩⟩
  obtain ⟨E, hE, hi⟩ := ModP.isUniform_and_indep_of_exists_omega (∀ β, NSAbsExpLt.box (w β)) h
  refine ⟨fun β ω => E ω β, fun β => hE.1.comp fun x => (x β : ℤ), map_eq_gt_eq3 hE, indepFun_eqGt ?_⟩
  exact hi.mono (fun ω ω' e => by simp only [e]) fun _ _ e => e

theorem real_abs_permute_ne {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {f f' : Omega → α} (h : Loc f)
    (h' : Loc f') : ∃ g : RenamingGroup, eqGt12.real {ω | permute g f ω ≠ f' ω} ≤ iSupSetAbs (eqGt12.map f) (eqGt12.map f') := by
  obtain ⟨I, hI⟩ := h.paired h'
  have d : DependsOn f (I : Set CoordIdx) := fun _ _ e => congrArg Prod.fst (hI e)
  have d' : DependsOn f' (I : Set CoordIdx) := fun _ _ e => congrArg Prod.snd (hI e)
  obtain ⟨g, -, hg⟩ := ModP.renaming_one_and_prOf d d' (ε := iSupSetAbs (eqGt12.map f) (eqGt12.map f')) fun A => by
    have := abs_real_sub_real (eqGt12.map f) (eqGt12.map f') A
    rw [map_measureReal_apply (measurable2 h) MeasurableSet.of_discrete,
      map_measureReal_apply (measurable2 h') MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans this
  exact ⟨g, hg⟩

namespace UltrafilterFilterLeAtTopImp
variable {R : UltrafilterFilterLeAtTopImp} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem tendsto_filter_atTop : Tendsto R.J (R.U : Filter ℕ) atTop := R.tendstoAtTop.mono_left R.hU
theorem tendsto_filter {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ C) :
    Tendsto f (R.U : Filter ℕ) (𝓝 (R.eq25 f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (R.U.map f)
    (le_principal_iff.2 (h.mono fun i hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨x, hx⟩
theorem eq521 {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f (R.U : Filter ℕ) (𝓝 x)) : R.eq25 f = x := h.limUnder_eq

private theorem tendsto_eq_gt_div_filter_and_zero {z : ℕ → ℝ} {c : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.fn65 z)) ∧ 0 ≤ R.fn65 z ∧ R.fn65 z ≤ c := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h0, h1, tendsto_filter_atTop.eventually_gt_atTop 0] with i a b tendstoAtTop
    exact ⟨div_nonneg a tendstoAtTop.le, (div_le_iff₀ tendstoAtTop).2 b⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.fn65 z)) :=
    tendsto_filter (C := c) (hb.mono fun i hi => (abs_of_nonneg hi.1).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb.mono fun _ hi => hi.1), le_of_tendsto ht (hb.mono fun _ hi => hi.2)⟩

theorem FilterLeAnd.zero_le29 {z} (h : R.FilterLeAnd z) : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i :=
  h.1.mono fun _ hi => (sq_nonneg _).trans hi
theorem FilterLeAnd.tendsto6 {z} (h : R.FilterLeAnd z) : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.fn65 z)) :=
  (tendsto_eq_gt_div_filter_and_zero h.zero_le29 h.2.choose_spec.2).1
theorem FilterLeAnd.zero_le_and_lt3 {z} (h : R.FilterLeAnd z) : 0 ≤ R.fn65 z ∧ R.fn65 z < 2 :=
  ⟨(tendsto_eq_gt_div_filter_and_zero h.zero_le29 h.2.choose_spec.2).2.1,
    (tendsto_eq_gt_div_filter_and_zero h.zero_le29 h.2.choose_spec.2).2.2.trans_lt h.2.choose_spec.1⟩
theorem filterLe_and_eq {z : ℕ → ℝ} {t : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), R.logPowAbbrev i ≤ z i) (ht : t < 2)
    (h : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) : R.FilterLeAnd z ∧ R.fn65 z = t := by
  refine ⟨⟨h0, (t + 2) / 2, by linarith, ?_⟩, eq521 h⟩
  filter_upwards [h.eventually (gt_mem_nhds (show t < (t + 2) / 2 by linarith)), tendsto_filter_atTop.eventually_gt_atTop 0]
    with i hi tendstoAtTop
  exact ((div_lt_iff₀ tendstoAtTop).1 hi).le

private theorem Exists2.zero_le_and_filter {u : impTheoremOmega} (h : R.Exists2 u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [hC, tendsto_filter_atTop.eventually_ge_atTop 0] with i hi tendstoAtTop
  exact hi.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C) tendstoAtTop))

theorem Exists2.tendsto_eq_gt_log_eq {u : ℕ → ℕ} (h : R.Exists2 (fn274 u)) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.fn65 fun i => Real.log (u i))) ∧ 0 ≤ R.fn65 fun i => Real.log (u i) := by
  obtain ⟨C, x2, hC⟩ := h.zero_le_and_filter
  have hb : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) ≤ C * R.J i := by
    filter_upwards [hC, tendsto_filter_atTop.eventually_ge_atTop 0] with i hi tendstoAtTop
    rcases (u i).eq_zero_or_pos with h0 | h0
    · simpa [h0] using mul_nonneg x2 tendstoAtTop
    · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0)]
      simpa using hi
  have := tendsto_eq_gt_div_filter_and_zero (Eventually.of_forall fun i => Real.log_natCast_nonneg (u i)) hb
  exact ⟨this.1, this.2.1⟩
theorem Exists2.add {u v : impTheoremOmega} (h : R.Exists2 u) (h' : R.Exists2 v) : R.Exists2 (u + v) := by
  obtain ⟨C, x2, hC⟩ := h.zero_le_and_filter
  obtain ⟨D, hD0, hD⟩ := h'.zero_le_and_filter
  refine ⟨C + D + 1, ?_⟩
  filter_upwards [hC, hD, tendsto_filter_atTop.eventually_ge_atTop 1] with i hu fn94 tendstoAtTop
  have h₁ : Real.exp (C * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₂ : Real.exp (D * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₃ : 2 ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
  have h₄ := abs_add_le (u i : ℝ) (v i)
  rw [Pi.add_apply, Int.cast_add, add_mul, one_mul, Real.exp_add]
  nlinarith [Real.exp_pos ((C + D) * R.J i)]
theorem Exists2.mul {u v : impTheoremOmega} (h : R.Exists2 u) (h' : R.Exists2 v) : R.Exists2 (u * v) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := h'
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD] with i hu fn94
  rw [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add]
  gcongr
theorem Exists2.sub6 {u : impTheoremOmega} (h : R.Exists2 u) : R.Exists2 (-u) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun i hi => by simpa using hi⟩
theorem exists_eq_gt (c : ℤ) : R.Exists2 fun _ => c := by
  refine ⟨1, ?_⟩
  filter_upwards [tendsto_filter_atTop.eventually_ge_atTop |(c : ℝ)|] with i hi
  rw [one_mul]
  linarith [Real.add_one_le_exp (R.J i)]

theorem eqFilter_eq_gt_zero : R.EqFilterEq fun _ => 0 := isBigO_zero _ _
theorem EqFilterEq.add {δ δ' : ℕ → ℝ} (h : R.EqFilterEq δ) (h' : R.EqFilterEq δ') : R.EqFilterEq fun i => δ i + δ' i := IsBigO.add h h'
theorem EqFilterEq.eq_gt_mul2 {δ : ℕ → ℝ} (h : R.EqFilterEq δ) (c : ℝ) : R.EqFilterEq fun i => c * δ i := IsBigO.const_mul_left h c
theorem EqFilterEq.aux16 {δ : σ → ℕ → ℝ} (h : ∀ α, R.EqFilterEq (δ α)) : R.EqFilterEq fun i => ∑ α, δ α i :=
  IsBigO.fun_sum fun α _ => h α
theorem EqFilterEq.mono' {δ δ' : ℕ → ℝ} (h : R.EqFilterEq δ') (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ δ i)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), δ i ≤ δ' i) : R.EqFilterEq δ := by
  refine (IsBigO.of_norm_eventuallyLE ?_).trans h
  filter_upwards [h0, hle] with i a b
  exact (Real.norm_of_nonneg a).trans_le b
theorem EqFilterEq.mono {δ δ' : ℕ → ℝ} (h : R.EqFilterEq δ') (h0 : ∀ i, 0 ≤ δ i) (hle : ∀ i, δ i ≤ δ' i) : R.EqFilterEq δ :=
  h.mono' (Eventually.of_forall h0) (Eventually.of_forall hle)
theorem EqFilterEq.congr' {δ δ' : ℕ → ℝ} (h : R.EqFilterEq δ) (e : ∀ᶠ i in (R.U : Filter ℕ), δ i = δ' i) : R.EqFilterEq δ' :=
  IsBigO.congr' h e EventuallyEq.rfl

theorem EqFilterEqGtRealAbs.aux37 (Z : impOmegaImp) : R.EqFilterEqGtRealAbs Z Z := by simpa [EqFilterEqGtRealAbs] using eqFilter_eq_gt_zero
theorem EqFilterEqGtRealAbs.symm {Z Z'} (h : R.EqFilterEqGtRealAbs Z Z') : R.EqFilterEqGtRealAbs Z' Z := by simpa only [EqFilterEqGtRealAbs, ne_comm] using h
theorem EqFilterEqGtRealAbs.comp {Z Z' : σ → impOmegaImp} (h : ∀ α, R.EqFilterEqGtRealAbs (Z α) (Z' α)) (f : ℕ → (σ → ℤ) → ℤ) :
    R.EqFilterEqGtRealAbs (fun i ω => f i fun α => Z α i ω) fun i ω => f i fun α => Z' α i ω :=
  (EqFilterEq.aux16 h).mono (fun _ => measureReal_nonneg) fun i =>
    le_trans (measureReal_mono fun _ hω hc => hω (congrArg (f i) hc)) (real_abs_eq_gt (Z · i) (Z' · i))

theorem EqGt.symm {Z Z' : σ → impOmegaImp} (h : R.EqGt Z Z') : R.EqGt Z' Z :=
  EqFilterEq.congr' h (Eventually.of_forall fun _ => iSup_eq_iSup6 _ _)
theorem eqGt37 {Z Z' : σ → impOmegaImp} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (h : ∀ α, R.EqFilterEqGtRealAbs (Z α) (Z' α)) : R.EqGt Z Z' :=
  (EqFilterEq.aux16 h).mono (fun _ => zero_le_iSup3 _ _) fun i =>
    (iSup_map_le_real (ModP.Loc.piProd (l · i)) (ModP.Loc.piProd (l' · i))).trans (real_abs_eq_gt (Z · i) (Z' · i))
theorem eqGt_eq_gt_smul2 {Z : σ → impOmegaImp} (l : ∀ α i, Loc (Z α i)) (g : ProjectiveVarieties) : R.EqGt (fun α => g • Z α) Z := by
  refine eqFilter_eq_gt_zero.congr' (Eventually.of_forall fun i => ?_)
  have h := Measure.map_map (μ := eqGt12) (measurable_eq_gt2 (l · i)) (measurable_one_omega_imp (g i)⁻¹)
  rw [map_one_eq_eqGt] at h
  rw [h]
  exact (iSup_eq_zero2 _).symm

theorem LocAndFilterLe.aux445 {Z Z' : σ → impOmegaImp} {z} (h : R.LocAndFilterLe Z z) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.EqGt Z Z') : R.LocAndFilterLe Z' z :=
  ⟨l', h.2.1, (EqFilterEq.add hl.symm h.2.2).mono (fun _ => zero_le_iSup3 _ _) fun _ => iSup_le_iSup_add _ _ _⟩
theorem LocAndFilterLe.eqGt34 {Z Z' : σ → impOmegaImp} {z} (h : R.LocAndFilterLe Z z) (h' : R.LocAndFilterLe Z' z) : R.EqGt Z Z' :=
  (EqFilterEq.add h.2.2 h'.2.2).mono (fun _ => zero_le_iSup3 _ _) fun _ =>
    (iSup_le_iSup_add _ _ _).trans_eq (congrArg _ (iSup_eq_iSup6 _ _))
theorem LocAndFilterLe.smul {Z : σ → impOmegaImp} {z} (h : R.LocAndFilterLe Z z) (g : ProjectiveVarieties) : R.LocAndFilterLe (fun α => g • Z α) z :=
  h.aux445 (fun α i => (h.1 α i).permute (g i)) (eqGt_eq_gt_smul2 h.1 g).symm

theorem LocAndFilterLe.eqFilter_eq_gt_iSup_map_eq_gt {Z : σ → impOmegaImp} {z} (h : R.LocAndFilterLe Z z) {β : Type} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (F : ℕ → (σ → ℤ) → β) :
    R.EqFilterEq fun i => iSupSetAbs (eqGt12.map fun ω => F i fun α => Z α i ω) ((Measure.pi fun α => fn34 (z α i)).map (F i)) := by
  refine EqFilterEq.mono h.2.2 (fun _ => zero_le_iSup3 _ _) fun i => ?_
  have := iSup_map_le_iSup (eqGt12.map fun ω α => Z α i ω) (Measure.pi fun α => fn34 (z α i)) (F i)
  rwa [Measure.map_map Measurable.of_discrete (measurable_eq_gt2 (h.1 · i))] at this

theorem LocAndFilterLe.comp {Z : σ → impOmegaImp} {z} (h : R.LocAndFilterLe Z z) (e : τ ↪ σ) : R.LocAndFilterLe (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), by
    simpa only [NSAbsExpLt.map_eq_gt_eq_gt, Function.comp_apply] using h.eqFilter_eq_gt_iSup_map_eq_gt fun _ x β => x (e β)⟩
theorem LocAndFilterLe.pred16 {Z : σ → impOmegaImp} {z} (h : R.LocAndFilterLe Z z) (α : σ) : R.Pred45 (Z α) (z α) :=
  h.comp ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩

theorem Pred45.eqFilter_eq_gt_iSup_map {Z z} (h : R.Pred45 Z z) : R.EqFilterEq fun i => iSupSetAbs (eqGt12.map (Z i)) (fn34 (z i)) := by
  simpa only [NSAbsExpLt.unit_eq_gt_map] using LocAndFilterLe.eqFilter_eq_gt_iSup_map_eq_gt h fun _ x => x ()

theorem pred30 {Z : impOmegaImp} {z} (l : ∀ i, Loc (Z i)) (hz : R.FilterLeAnd z)
    (h : R.EqFilterEq fun i => iSupSetAbs (eqGt12.map (Z i)) (fn34 (z i))) : R.Pred45 Z z := by
  refine ⟨fun _ => l, fun _ => hz, h.mono (fun _ => zero_le_iSup3 _ _) fun i => ?_⟩
  have := iSup_map_le_iSup (eqGt12.map (Z i)) (fn34 (z i)) fun x (_ : Unit) => x
  rwa [Measure.map_map Measurable.of_discrete (measurable2 (l i)), NSAbsExpLt.map_unit_eq_gt] at this

theorem Pred45.fn45 {Z z} (h : R.Pred45 Z z) : R.Pred2 Z fun i => Real.exp (z i) := by
  refine h.eqFilter_eq_gt_iSup_map.mono (fun _ => measureReal_nonneg) fun i => ?_
  have := abs_real_sub_real (eqGt12.map (Z i)) (fn34 (z i)) {x | Real.exp (z i) < |(x : ℝ)|}
  rw [map_measureReal_apply (measurable2 (h.1 () i)) MeasurableSet.of_discrete, measureReal_def (fn34 _),
    NSAbsExpLt.abs_exp_lt_abs, ENNReal.toReal_zero, sub_zero] at this
  exact (le_abs_self _).trans this

theorem LocAndFilterLe.eqFilter_comp {Z : σ → impOmegaImp} {z} (h : R.LocAndFilterLe Z z) (α : σ) (e : τ → σ) (he : ∀ β, e β ≠ α) :
    R.EqFilterEqGt (Z α) (Z ∘ e) := by
  have h₀ := h.eqFilter_eq_gt_iSup_map_eq_gt fun _ x => (x α, fun β => x (e β))
  have h₁ := h.eqFilter_eq_gt_iSup_map_eq_gt fun _ x => x α
  have h₂ := h.eqFilter_eq_gt_iSup_map_eq_gt fun _ x β => x (e β)
  refine (h₀.add (h₁.add h₂)).mono (fun _ => zero_le_iSup3 _ _) fun i => (iSup_le_iSup_add _ _ _).trans (add_le_add le_rfl ?_)
  rw [NSAbsExpLt.map_eq_gt_eq _ α e he, iSup_eq_iSup6]
  exact iSup_prod_le_iSup _ _ _ _
theorem EqFilterEqGt.comp {Z : impOmegaImp} {V : σ → impOmegaImp} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i)) (h : R.EqFilterEqGt Z V)
    (f : τ → ℕ → (σ → ℤ) → ℤ) : R.EqFilterEqGt Z fun β i ω => f β i fun α => V α i ω := by
  refine EqFilterEq.mono h (fun _ => zero_le_iSup3 _ _) fun i => ?_
  have := iSup_map_le_iSup (eqGt12.map fun ω => (Z i ω, fun α => V α i ω)) ((eqGt12.map (Z i)).prod (eqGt12.map fun ω α => V α i ω))
    (Prod.map id fun x β => f β i x)
  rwa [Measure.map_map Measurable.of_discrete ((measurable2 (l i)).prodMk (measurable_eq_gt2 (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_eq_gt2 (l' · i))] at this
theorem eqFilter {Z : impOmegaImp} {V : σ → impOmegaImp} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : ∀ i, ProbabilityTheory.IndepFun (Z i) (fun ω α => V α i ω) eqGt12) : R.EqFilterEqGt Z V := by
  refine eqFilter_eq_gt_zero.congr' (Eventually.of_forall fun i => ?_)
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (measurable2 (l i)).aemeasurable
    (measurable_eq_gt2 (l' · i)).aemeasurable).1 (h i), iSup_eq_zero2]
theorem LocAndFilterLe.option {V : σ → impOmegaImp} {v} (h : R.LocAndFilterLe V v) {Z z} (eqGt5 : R.Pred45 Z z) (hi : R.EqFilterEqGt Z V) :
    R.LocAndFilterLe (fun o : Option σ => o.elim Z V) fun o => o.elim z v := by
  refine ⟨?_, ?_, (EqFilterEq.add hi (eqGt5.eqFilter_eq_gt_iSup_map.add h.2.2)).mono (fun _ => zero_le_iSup3 _ _) fun i => ?_⟩
  · rintro (_ | α)
    exacts [eqGt5.1 (), h.1 α]
  · rintro (_ | α)
    exacts [eqGt5.2.1 (), h.2.1 α]
  have h₁ := iSup_map_le_iSup (eqGt12.map fun ω => (Z i ω, fun α => V α i ω))
    ((fn34 (z i)).prod (Measure.pi fun α => fn34 (v α i))) fun c (o : Option σ) => o.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete ((measurable2 (eqGt5.1 () i)).prodMk (measurable_eq_gt2 (h.1 · i))),
    NSAbsExpLt.prod_map_option_eq] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((iSup_le_iSup_add _ _ _).trans (add_le_add le_rfl (iSup_prod_le_iSup _ _ _ _))))
  congr 2
  · funext ω o
    cases o <;> rfl
  · funext o
    cases o <;> rfl

theorem eqFilter_smul {Z Z' : σ → impOmegaImp} (h : ∀ α i, Loc (Z α i)) (h' : ∀ α i, Loc (Z' α i))
    (hl : R.EqGt Z Z') : ∃ g : ProjectiveVarieties, ∀ α, R.EqFilterEqGtRealAbs (g • Z α) (Z' α) := by
  choose g hg using fun i => real_abs_permute_ne (ModP.Loc.piProd (h · i)) (ModP.Loc.piProd (h' · i))
  refine ⟨g, fun α => EqFilterEq.mono hl (fun _ => measureReal_nonneg) fun i => le_trans ?_ (hg i)⟩
  exact measureReal_mono fun ω hω hc => hω (congrFun hc α)

private theorem impOmega_locAnd_and_map {Z : σ → impOmegaImp} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.FilterLeAnd (w β)) :
    ∃ W : τ → impOmegaImp, R.LocAndFilterLe W w ∧ (∀ i, eqGt12.map (fun ω β => W β i ω) = Measure.pi fun β => fn34 (w β i)) ∧
      ∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) eqGt12 := by
  choose W hl x3 hi using fun i => loc_and_map_eq (ModP.Loc.piProd (h · i)) (w · i)
  refine ⟨fun β i => W i β, ⟨fun β i => hl i β, hw, ?_⟩, x3, hi⟩
  simpa only [x3, iSup_eq_zero2] using eqFilter_eq_gt_zero

theorem aux55 {Z : σ → impOmegaImp} (h : ∀ α i, Loc (Z α i)) {w : ℕ → ℝ} (hw : R.FilterLeAnd w) :
    ∃ W : impOmegaImp, R.Pred45 W w ∧ ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω α => Z α i ω) eqGt12 := by
  obtain ⟨W, hW, -, hi⟩ := impOmega_locAnd_and_map h (w := fun _ : Unit => w) fun _ => hw
  exact ⟨W (), hW.pred16 (), fun i => (hi i).comp (measurable_pi_apply ()) measurable_id⟩
theorem locAnd_elim_eq_gt {Z : σ → impOmegaImp} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.FilterLeAnd (w β)) :
    ∃ W : τ → impOmegaImp, R.LocAndFilterLe W w ∧
      (∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) eqGt12) ∧
      ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ) (y : ρ → ℕ → ℝ),
        R.LocAndFilterLe (fun γ i ω => f γ i fun α => Z α i ω) y →
        R.LocAndFilterLe (Sum.elim (fun γ i ω => f γ i fun α => Z α i ω) W) (Sum.elim y w) := by
  obtain ⟨W, hW, x3, hi⟩ := impOmega_locAnd_and_map h hw
  refine ⟨W, hW, hi, fun {ρ} _ f y hY => ⟨?_, ?_, hY.2.2.mono (fun _ => zero_le_iSup3 _ _) fun i => ?_⟩⟩
  · rintro (γ | β)
    exacts [hY.1 γ, hW.1 β]
  · rintro (γ | β)
    exacts [hY.2.1 γ, hw β]
  have x4 := measurable_eq_gt2 (hY.1 · i)
  have x5 := measurable_eq_gt2 (hW.1 · i)
  have hind : ProbabilityTheory.IndepFun (fun ω γ => f γ i fun α => Z α i ω) (fun ω β => W β i ω) eqGt12 :=
    (hi i).symm.comp (φ := fun x γ => f γ i x) Measurable.of_discrete measurable_id
  have h₁ := iSup_map_le_iSup (eqGt12.map fun ω => (fun γ => f γ i fun α => Z α i ω, fun β => W β i ω))
    ((Measure.pi fun γ => fn34 (y γ i)).prod (Measure.pi fun β => fn34 (w β i))) fun c => Sum.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete (x4.prodMk x5), NSAbsExpLt.prod_map_eq_gt,
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map x4.aemeasurable x5.aemeasurable).1 hind, x3] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((iSup_prod_le_iSup _ _ _ _).trans_eq (by rw [iSup_eq_zero2, add_zero])))
  congr 2
  · funext ω s
    cases s <;> rfl
  · funext s
    cases s <;> rfl

private def carrierEqAbsMemOne (I : Finset CoordIdx) : Subgroup RenamingGroup where
  carrier := {k | ∀ ω, ∀ m ∈ I, k.1 ω m = ω m}
  one_mem' _ _ _ := rfl
  mul_mem' {_ k'} hk hk' ω m hm := (hk (k'.1 ω) m hm).trans (hk' ω m hm)
  inv_mem' {k} hk ω m hm := (hk (k.1.symm ω) m hm).symm.trans (congrFun (k.1.apply_symm_apply ω) m)

theorem ExistsProjectiveVarietiesImp.set_projectiveVarieties_eq {ι : Type} {H : ι → Set ProjectiveVarieties} (h : ExistsProjectiveVarietiesImp H) (a : ι) :
    ∃ K : Subgroup ProjectiveVarieties, (K : Set ProjectiveVarieties) = H a := by
  obtain ⟨g, I, -, hH⟩ := h
  refine ⟨(Subgroup.pi Set.univ fun i => carrierEqAbsMemOne (I a i)).comap (MulAut.conj g⁻¹).toMonoidHom, ?_⟩
  rw [hH]
  ext k
  simp only [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ, forall_const, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]
  rfl
end UltrafilterFilterLeAtTopImp

end CoreLib.NSAbsFinEq
