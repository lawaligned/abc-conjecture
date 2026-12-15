module

public import Arithmetic.CoreLib.RFiltration.IntegralUnivIci

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.RFiltration.Flat
open MetricCone
variable {L : Type*} [ValLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g h : Ω → ℝ} {x y z : RFiltration L} {A B : Set Ω} {S T : L}

theorem nrm_pow_eq (hx : Φ.Rep f x) : nrm x ^ 2 = ∫ ω, f ω ^ 2 ∂ν := by
  rw [← inner__eq_nrm_pow2, Φ.inner__eq hx hx]
  simp only [sq]

theorem dist_pow_eq_integral_pow (hx : Φ.Rep f x) (hy : Φ.Rep g y) : dist x y ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂ν := by
  have i₁ := (Φ.memLp hx).integrable_sq
  have i₂ := (Φ.memLp hy).integrable_sq
  have i₃ : Integrable (fun ω => 2 * (f ω * g ω)) ν := ((Φ.memLp hx).integrable_mul (Φ.memLp hy)).const_mul 2
  have i₄ : Integrable (fun ω => f ω ^ 2 + g ω ^ 2) ν := i₁.add i₂
  rw [dist_pow_eq_pow_add, nrm_pow_eq hx, nrm_pow_eq hy, Φ.inner__eq hx hy, ← integral_add i₁ i₂, ← integral_const_mul,
    ← integral_sub i₄ i₃]
  congr 1
  ext ω
  ring

theorem eq301 (hx : Φ.Rep f x) (hy : Φ.Rep f y) : x = y := by
  simpa using dist_pow_eq_integral_pow hx hy

theorem trivObj (Φ : Flat L ν) : Φ.Rep (fun _ => 0) 0 := by
  obtain ⟨x, hx⟩ := Φ.ex (f := fun _ => 0) measurable_const MemLp.zero'
  simpa using Φ.smul 0 hx

theorem real_univ_eq (Φ : Flat L ν) : ν.real univ = totalOf L := by
  rw [← real_univ_eq_totalOf 0, Φ.law Φ.trivObj, map_measureReal_apply measurable_const .univ, preimage_univ]

theorem aux450 (hx : Φ.Rep f x) (a : ℝ) : val (x.step a) = ν.real (f ⁻¹' Ici a) := by
  rw [← real_ici_eq_step, Φ.law hx, map_measureReal_apply (Φ.field91 hx) measurableSet_Ici]

theorem integral_lawOn_eq_integral2 (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) : ∫ t, F t ∂x.lawOn = ∫ ω, F (f ω) ∂ν := by
  rw [Φ.law hx, integral_map (Φ.field91 hx).aemeasurable hF.aestronglyMeasurable]

theorem integrable_eq_gt_lawOn (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    Integrable F x.lawOn ↔ Integrable (fun ω => F (f ω)) ν := by
  rw [Φ.law hx, integrable_map_measure hF.aestronglyMeasurable (Φ.field91 hx).aemeasurable]
  rfl

structure Indic (Φ : Flat L ν) (A : Set Ω) (S : L) : Prop where
  field91 : MeasurableSet A
  rep : Φ.Rep (A.indicator 1) (indic S)

theorem Indic.inner__eq (hS : Φ.Indic A S) (hx : Φ.Rep f x) : inner_ (indic S) x = ∫ ω in A, f ω ∂ν := by
  rw [Φ.inner__eq hS.rep hx, ← integral_indicator hS.field91]
  simp only [← indicator_mul_left, Pi.one_apply, one_mul]

theorem Indic.eq_real_inter (hS : Φ.Indic A S) (hT : Φ.Indic B T) : val (S ⊓ T) = ν.real (A ∩ B) := by
  rw [← inner__indic_eq, hS.inner__eq hT.rep, integral_indicator_one hT.field91, measureReal_restrict_apply hT.field91, inter_comm]

theorem Indic.eq105 (hS : Φ.Indic A S) : val S = ν.real A := by simpa using hS.eq_real_inter hS

theorem Indic.mono (hS : Φ.Indic A S) (hT : Φ.Indic B T) (h : A ⊆ B) : S ≤ T :=
  inf_eq_left.1 (ModularVal.eq179 inf_le_left (by rw [hS.eq_real_inter hT, inter_eq_left.2 h, hS.eq105]))

variable [IsFiniteMeasure ν]
theorem indic2 (Φ : Flat L ν) (hA : MeasurableSet A) : ∃ S, Φ.Indic A S := by
  obtain ⟨x, hx⟩ := Φ.ex (measurable_one.indicator hA) ((memLp_const (1 : ℝ)).indicator hA)
  refine ⟨x.step 1, hA, ?_⟩
  have one : ∀ {a : ℝ}, 0 < a → a ≤ 1 → A.indicator (1 : Ω → ℝ) ⁻¹' Ici a = A := fun h₀ h₁ => by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω, h₀, h₁]
  have range : ∀ ω, A.indicator (1 : Ω → ℝ) ω ∈ Icc (0 : ℝ) 1 := fun ω => by by_cases hω : ω ∈ A <;> simp [hω]
  convert hx
  ext1
  funext a
  rcases le_or_gt a 0 with h₀ | h₀
  · rw [indic_step_eq_top _ h₀, eq_comm]
    refine ValLattice.eq_top6 ?_
    rw [aux450 hx, eq_univ_of_forall (s := _ ⁻¹' Ici a) fun ω => h₀.trans (range ω).1, Φ.real_univ_eq]
  rcases le_or_gt a 1 with h₁ | h₁
  · rw [indic_step_eq _ h₀ h₁]
    exact ModularVal.eq179 (x.anti h₁) (by rw [aux450 hx, aux450 hx, one h₀ h₁, one one_pos le_rfl])
  · rw [indic_step_eq_bot _ h₁, eq_comm]
    refine ValLattice.eq_bot6 ?_
    rw [aux450 hx, eq_empty_of_forall_notMem (s := _ ⁻¹' Ici a) fun ω hω => ((range ω).2.trans_lt h₁).not_ge hω,
      measureReal_empty]

theorem Indic.aux41 (hS : Φ.Indic A S) (hT : Φ.Indic B T) : Φ.Indic (A ∩ B) (S ⊓ T) := by
  obtain ⟨U, hU⟩ := Φ.indic2 (hS.field91.inter hT.field91)
  rwa [← ModularVal.eq179 (le_inf (hU.mono hS inter_subset_left) (hU.mono hT inter_subset_right))
    (by rw [hS.eq_real_inter hT, hU.eq105])]

theorem Indic.aux20 (hS : Φ.Indic A S) (hT : Φ.Indic B T) : Φ.Indic (A ∪ B) (S ⊔ T) := by
  obtain ⟨U, hU⟩ := Φ.indic2 (hS.field91.union hT.field91)
  have modular := ModularVal.modular S T
  rw [hS.eq_real_inter hT, hS.eq105, hT.eq105, ← measureReal_union_add_inter hT.field91, ← hU.eq105] at modular
  rwa [ModularVal.eq179 (sup_le (hS.mono hU subset_union_left) (hT.mono hU subset_union_right))
    (by linarith)]

theorem indic_inv_ici_step (hx : Φ.Rep f x) (a : ℝ) : Φ.Indic (f ⁻¹' Ici a) (x.step a) := by
  obtain ⟨S, hS⟩ := Φ.indic2 (Φ.field91 hx measurableSet_Ici)
  have int : Integrable f ν := (Φ.memLp hx).integrable one_le_two
  have i₁ : Integrable (fun p : ℝ × ℝ => max (p.2 - a) 0) (joint (indic S) x) :=
    ((integrable_eq_gt_joint _ _).sub (integrable_const a)).pos_part
  have i₂ : Integrable (fun p : ℝ × ℝ => a * p.1) (joint (indic S) x) := (integrable_eq_gt_one_joint _ _).const_mul a
  have i₃ : Integrable (fun p : ℝ × ℝ => p.1 * p.2 - a * p.1) (joint (indic S) x) :=
    (integrable_eq_gt_one_mul_joint _ _).sub i₂
  have e₁ : ∫ p, max (p.2 - a) 0 ∂joint (indic S) x = ∫ ω in f ⁻¹' Ici a, (f ω - a) ∂ν := by
    rw [← integral_map (f := fun t => max (t - a) 0) measurable_snd.aemeasurable (by fun_prop), joint_map_eq_lawOn,
      integral_lawOn_eq_integral2 hx (by fun_prop), ← integral_indicator hS.field91]
    congr 1
    ext ω
    by_cases hω : a ≤ f ω
    · rw [indicator_of_mem (s := f ⁻¹' Ici a) hω, max_eq_left (sub_nonneg.2 hω)]
    · rw [indicator_of_notMem (s := f ⁻¹' Ici a) hω, max_eq_right (sub_nonpos.2 (not_le.1 hω).le)]
  have e₂ : ∫ p, (p.1 * p.2 - a * p.1) ∂joint (indic S) x = ∫ ω in f ⁻¹' Ici a, (f ω - a) ∂ν := by
    rw [integral_sub (integrable_eq_gt_one_mul_joint _ _) i₂, integral_const_mul, ← RFiltration.inner__eq, ← average_eq_integral_one_joint, indic_average_eq,
      hS.inner__eq hx, hS.eq105, integral_sub int.integrableOn (integrable_const a).integrableOn, setIntegral_const,
      smul_eq_mul, mul_comm]
  have range : ∀ᵐ p ∂joint (indic S) x, p.1 ∈ Icc (0 : ℝ) 1 := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    rw [joint_map_eq_lawOn2, Φ.law hS.rep]
    refine (ae_map_iff (Φ.field91 hS.rep).aemeasurable measurableSet_Icc).2 (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ f ⁻¹' Ici a <;> simp only [hω, indicator_of_mem, indicator_of_notMem, not_false_eq_true] <;> simp
  have le : (fun p : ℝ × ℝ => p.1 * p.2 - a * p.1) ≤ᵐ[joint (indic S) x] fun p => max (p.2 - a) 0 :=
    range.mono fun p hp => by
      nlinarith [mul_nonneg hp.1 (sub_nonneg.2 (le_max_left (p.2 - a) 0)),
        mul_nonneg (sub_nonneg.2 hp.2) (le_max_right (p.2 - a) 0)]
  have sub : Ici (1 : ℝ) ×ˢ (univ : Set ℝ) ≤ᵐ[joint (indic S) x] Ici (1 : ℝ) ×ˢ Ici a := by
    filter_upwards [range, (integral_eq_iff_of_ae_le i₃ i₁ le).1 (e₂.trans e₁.symm)] with p hp eq mem
    have one : p.1 = 1 := le_antisymm hp.2 mem.1
    rw [one] at eq
    exact ⟨mem.1, mem_Ici.2 (by linarith [le_max_right (p.2 - a) 0])⟩
  have below : S ≤ x.step a := inf_eq_left.1 (ModularVal.eq179 inf_le_left (by
    have := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
    rwa [← Measure.real, ← Measure.real, joint_real_ici_eq_step, joint_real_ici_univ, indic_step_one_eq] at this))
  rwa [← ModularVal.eq179 below (by rw [aux450 hx, hS.eq105])]

theorem eq420 (hx : Φ.Rep f x) (hy : Φ.Rep g y) : joint x y = ν.map fun ω => (f ω, g ω) :=
  joint_eq _ _ fun a b => by
    rw [map_measureReal_apply ((Φ.field91 hx).prodMk (Φ.field91 hy)) (measurableSet_Ici.prod measurableSet_Ici),
      (indic_inv_ici_step hx a).eq_real_inter (indic_inv_ici_step hy b)]
    rfl

theorem integral_mul_eq_zero2 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z)
    (inf : ∀ a b, 0 ≤ inner_ (indic (y.step a ⊓ z.step b)) x) (sup : ∀ a b, 0 ≤ inner_ (indic (y.step a ⊔ z.step b)) x)
    (hy0 : ∀ a, inner_ (indic (y.step a)) x = 0) (h6 : ∀ b, inner_ (indic (z.step b)) x = 0) {F : ℝ × ℝ → ℝ}
    (hF : Measurable F) (integralIn2 : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have int : Integrable f ν := (Φ.memLp hx).integrable one_le_two
  refine integral_mul_eq_zero (Φ.field91 hx) int ((Φ.field91 hy).prodMk (Φ.field91 hz)) (fun a b => ?_) hF integralIn2
  have field77 := indic_inv_ici_step hy a
  have field80 := indic_inv_ici_step hz b
  have h₁ := inf a b
  have h₂ := sup a b
  have h₃ := hy0 a
  have h₄ := h6 b
  rw [(field77.aux41 field80).inner__eq hx] at h₁
  rw [(field77.aux20 field80).inner__eq hx] at h₂
  rw [field77.inner__eq hx] at h₃
  rw [field80.inner__eq hx] at h₄
  have modular := Measure.restrict_union_add_inter (μ := ν) (g ⁻¹' Ici a) field80.field91
  have := congrArg (fun m => ∫ ω, f ω ∂m) modular
  simp only [integral_add_measure int.integrableOn int.integrableOn] at this
  change ∫ ω in g ⁻¹' Ici a ∩ h ⁻¹' Ici b, f ω ∂ν = 0
  linarith

theorem integralUniv_eq_integral_inv (hx : Φ.Rep f x) (hy : Φ.Rep g y) (a : ℝ) : integralUnivIci x y a = ∫ ω in g ⁻¹' Ici a, f ω ^ 2 ∂ν := by
  rw [integralUnivIci, eq420 hx hy, setIntegral_map (MeasurableSet.univ.prod measurableSet_Ici) (by fun_prop)
    ((Φ.field91 hx).prodMk (Φ.field91 hy)).aemeasurable]
  simp [mk_preimage_prod]

theorem integralUniv_smul_eq_pow (hx : Φ.Rep f x) (hy : Φ.Rep g y) (c : ℝ≥0) (a : ℝ) : integralUnivIci (c • x) y a = c ^ 2 * integralUnivIci x y a := by
  simp only [integralUniv_eq_integral_inv (Φ.smul c hx) hy, integralUniv_eq_integral_inv hx hy, mul_pow, integral_const_mul]

theorem integralUniv_eq_integralUniv_add_integralUniv (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ)
    (h0 : ∫ ω in h ⁻¹' Ici a, f ω * g ω ∂ν = 0) : integralUnivIci (x ⊞₂ y) z a = integralUnivIci x z a + integralUnivIci y z a := by
  have i₁ := (Φ.memLp hx).integrable_sq.integrableOn (s := h ⁻¹' Ici a)
  have i₂ := (Φ.memLp hy).integrable_sq.integrableOn (s := h ⁻¹' Ici a)
  have i₃ : Integrable (fun ω => 2 * (f ω * g ω)) ν := ((Φ.memLp hx).integrable_mul (Φ.memLp hy)).const_mul 2
  have i₄ : IntegrableOn (fun ω => f ω ^ 2 + g ω ^ 2) (h ⁻¹' Ici a) ν := i₁.add i₂
  have e : ∀ ω, (f ω + g ω) ^ 2 = f ω ^ 2 + g ω ^ 2 + 2 * (f ω * g ω) := fun ω => by ring
  simp only [integralUniv_eq_integral_inv (Φ.add hx hy) hz, integralUniv_eq_integral_inv hx hz, integralUniv_eq_integral_inv hy hz, e]
  rw [integral_add i₄ i₃.integrableOn, integral_add i₁ i₂, integral_const_mul, h0, mul_zero, add_zero]

theorem aux170 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ) :
    |√(integralUnivIci x z a) - √(integralUnivIci y z a)| ≤ dist x y := by
  have hA : MeasurableSet (h ⁻¹' Ici a) := Φ.field91 hz measurableSet_Ici
  have cut : ∀ {f x}, Φ.Rep f x → ∃ u, Φ.Rep ((h ⁻¹' Ici a).indicator f) u ∧ √(integralUnivIci x z a) = nrm u := fun hx => by
    obtain ⟨u, hu⟩ := Φ.ex ((Φ.field91 hx).indicator hA) ((Φ.memLp hx).indicator hA)
    refine ⟨u, hu, ?_⟩
    rw [← Real.sqrt_sq (zero_le_nrm u), nrm_pow_eq hu, integralUniv_eq_integral_inv hx hz, ← integral_indicator hA]
    simp only [sq, ← indicator_mul_left, ← indicator_mul_right, indicator_indicator, inter_self]
  obtain ⟨u, hu, h6⟩ := cut hx
  obtain ⟨v, fn94, ev⟩ := cut hy
  rw [h6, ev]
  refine (abs_dist_sub_le u v 0).trans ((sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_)
  rw [dist_pow_eq_integral_pow hu fn94, dist_pow_eq_integral_pow hx hy]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((Φ.memLp hx).sub (Φ.memLp hy)).integrable_sq
    (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ h ⁻¹' Ici a
  · simp only [indicator_of_mem hω, le_refl]
  · simpa only [indicator_of_notMem hω, sub_self, zero_pow two_ne_zero] using sq_nonneg _

theorem integral_pow_mul_eq (hx : Φ.Rep f x) (hy : Φ.Rep g y) {c : ℝ} (hc : ∀ a, integralUnivIci x y a = val (y.step a) * c)
    {F : ℝ → ℝ} (hF : Measurable F) (i₁ : Integrable (fun ω => f ω ^ 2 * F (g ω)) ν)
    (i₂ : Integrable (fun ω => F (g ω)) ν) : ∫ ω, f ω ^ 2 * F (g ω) ∂ν = c * ∫ ω, F (g ω) ∂ν := by
  have int := (Φ.memLp hx).integrable_sq
  have := integral_mul_eq_zero (f := fun ω => f ω ^ 2 - c) (G := fun ω => (g ω, g ω))
    (((Φ.field91 hx).pow_const 2).sub_const c) (int.sub (integrable_const c)) ((Φ.field91 hy).prodMk (Φ.field91 hy))
    (fun a b => ?_) (hF.comp measurable_fst) (by simp only [sub_mul]; exact i₁.sub (i₂.const_mul c))
  · simp only [sub_mul, Function.comp_apply] at this
    rwa [integral_sub i₁ (i₂.const_mul c), integral_const_mul, sub_eq_zero] at this
  · rw [mk_preimage_prod, ← preimage_inter, Ici_inter_Ici,
      integral_sub int.integrableOn (integrable_const c).integrableOn, ← integralUniv_eq_integral_inv hx hy, hc, setIntegral_const,
      aux450 hy, smul_eq_mul, sub_self]

end CoreLib.RFiltration.Flat
