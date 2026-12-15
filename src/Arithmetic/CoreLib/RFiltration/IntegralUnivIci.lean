module

public import Arithmetic.CoreLib.RFiltration.Lemmas
public import Arithmetic.CoreLib.RFiltration.InnerIndicStepEqInnerIndicStep

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib

theorem integral_mul_eq_zero {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f : Ω → ℝ}
    {G : Ω → ℝ × ℝ} (hf : Measurable f) (int : Integrable f ν) (hG : Measurable G)
    (h : ∀ a b, ∫ ω in G ⁻¹' (Ici a ×ˢ Ici b), f ω ∂ν = 0) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (integralIn2 : Integrable (fun ω => f ω * F (G ω)) ν) : ∫ ω, f ω * F (G ω) ∂ν = 0 := by
  let part : (Ω → ℝ) → Measure (ℝ × ℝ) := fun u => (ν.withDensity fun ω => (u ω).toNNReal).map G
  have integral5 : ∀ u, Measurable u → ∀ F : ℝ × ℝ → ℝ, Measurable F →
      ∫ p, F p ∂part u = ∫ ω, max (u ω) 0 * F (G ω) ∂ν := fun u hu F hF => by
    rw [integral_map hG.aemeasurable hF.aestronglyMeasurable, integral_withDensity_eq_integral_smul hu.real_toNNReal]
    rfl
  have split : ∀ F : ℝ × ℝ → ℝ, Measurable F → Integrable (fun ω => f ω * F (G ω)) ν →
      ∫ ω, f ω * F (G ω) ∂ν = ∫ p, F p ∂part f - ∫ p, F p ∂part (-f) := fun F hF hi => by
    have dom : ∀ u : Ω → ℝ, Measurable u → (∀ ω, |u ω| = |f ω|) →
        Integrable (fun ω => max (u ω) 0 * F (G ω)) ν := fun u hu e =>
      hi.mono ((hu.max measurable_const).mul (hF.comp hG)).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs (f ω), ← e]
        exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (norm_nonneg _))
    rw [integral5 f hf F hF, integral5 (-f) hf.neg F hF,
      ← integral_sub (dom f hf fun _ => rfl) (dom (-f) hf.neg fun _ => abs_neg _)]
    simp only [← sub_mul, Pi.neg_apply, max_zero_sub_max_neg_zero_eq_self]
  have fin : ∀ u, Integrable u ν → IsFiniteMeasure (part u) := fun u hu =>
    have : IsFiniteMeasure (ν.withDensity fun ω => (u ω).toNNReal) := isFiniteMeasure_withDensity_ofReal hu.2
    inferInstanceAs (IsFiniteMeasure (Measure.map _ _))
  have := fin f int
  have := fin (-f) int.neg
  have eq : part f = part (-f) := RFiltration.eq91 fun a b => by
    have hs : MeasurableSet (Ici a ×ˢ Ici b) := measurableSet_Ici.prod measurableSet_Ici
    have e : ∀ ω, f ω * (Ici a ×ˢ Ici b).indicator 1 (G ω) = (G ⁻¹' (Ici a ×ˢ Ici b)).indicator f ω := fun ω => by
      by_cases hω : G ω ∈ Ici a ×ˢ Ici b
      · rw [indicator_of_mem hω, indicator_of_mem (mem_preimage.2 hω), Pi.one_apply, mul_one]
      · rw [indicator_of_notMem hω, indicator_of_notMem (mt mem_preimage.1 hω), mul_zero]
    have := split ((Ici a ×ˢ Ici b).indicator 1) (measurable_one.indicator hs)
      (by simpa only [e] using int.indicator (hG hs))
    simp only [e] at this
    rw [integral_indicator (hG hs), h, integral_indicator_one hs, integral_indicator_one hs] at this
    linarith
  rw [split F hF integralIn2, eq, sub_self]

namespace RFiltration
open MetricCone
variable {L : Type*} [ValLattice L]

private theorem eq_zero16 {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  refine tendsto_nhds_unique_of_frequently_eq cont tendsto_const_nhds
    ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  by_contra! x2
  have := measure_mono_null (s := Ioo l a) (fun b hb => x2 b hb) ae
  simp [hl.not_ge] at this

theorem inner__indic_step_eq {x y : RFiltration L} (hx : x.average = 0) (h : ∀ a, 0 ≤ inner_ (indic (y.step a)) x) (h0 : inner_ y x = 0)
    (a : ℝ) : inner_ (indic (y.step a)) x = 0 := by
  have int := integrable_eq_gt3 y x
  rw [inner__eq_inner__indic_step_sub] at h0
  simp only [hx, ite_self, sub_zero] at int h0
  exact eq_zero16 ((integral_eq_zero_iff_of_nonneg h int).1 h0)
    (((continuous_eq_gt_inner__one.comp (Continuous.prodMk_left x)).tendsto _).comp (tendsto_eq_gt_indic_step_lt_indic y a))

theorem smul_lawOn_eq_map (c : ℝ≥0) (x : RFiltration L) : (c • x).lawOn = x.lawOn.map fun t : ℝ => c * t :=
  lawOn_eq _ fun a => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
    rcases eq_or_ne c 0 with rfl | hc
    · rw [MetricCone.zero_ge_zero_smul, zero_rFiltration_step_zero]
      split_ifs with h
      · rw [eq_univ_of_forall (s := _ ⁻¹' Ici a) fun t => by simpa using h, real_univ_eq_totalOf, totalOf]
      · rw [eq_empty_of_forall_notMem (s := _ ⁻¹' Ici a) fun t => by simpa using h, measureReal_empty, ValLattice.val_bot]
    · rw [smul_step_step hc, ← real_ici_eq_step, preimage_const_mul_Ici₀ _ (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc))]

theorem joint_eq_prod_lawOn {x y : RFiltration L} (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b)) :
    joint x y = x.lawOn.prod y.lawOn :=
  joint_eq _ _ fun a b => by rw [measureReal_prod_prod, real_ici_eq_step, real_ici_eq_step, h]

def integralUnivIci (x y : RFiltration L) (a : ℝ) : ℝ := ∫ p in univ ×ˢ Ici a, p.1 ^ 2 ∂joint x y

theorem zero_le_integralUniv (x y : RFiltration L) (a : ℝ) : 0 ≤ integralUnivIci x y a := integral_nonneg fun _ => sq_nonneg _

theorem integralUniv_le_nrm_pow (x y : RFiltration L) (a : ℝ) : integralUnivIci x y a ≤ nrm x ^ 2 := by
  rw [nrm_pow_eq_integral, ← joint_map_eq_lawOn2 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
  exact setIntegral_le_integral (memLp_eq_gt_one x y).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)

theorem integralUniv_eq_step_mul {x y : RFiltration L} (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b))
    (a : ℝ) : integralUnivIci x y a = val (y.step a) * nrm x ^ 2 := by
  have := setIntegral_prod_mul (μ := x.lawOn) (ν := y.lawOn) (fun s : ℝ => s ^ 2) (fun _ : ℝ => (1 : ℝ)) univ (Ici a)
  simp only [mul_one, setIntegral_univ, setIntegral_const, smul_eq_mul] at this
  rw [integralUnivIci, joint_eq_prod_lawOn h, this, real_ici_eq_step, nrm_pow_eq_integral, mul_comm]

structure Flat (L : Type*) [ValLattice L] {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) where
  Rep : (Ω → ℝ) → RFiltration L → Prop
  field91 : ∀ {f x}, Rep f x → Measurable f
  memLp : ∀ {f x}, Rep f x → MemLp f 2 ν
  ex : ∀ {f}, Measurable f → MemLp f 2 ν → ∃ x, Rep f x
  add : ∀ {f g x y}, Rep f x → Rep g y → Rep (fun ω => f ω + g ω) (x ⊞₂ y)
  smul : ∀ (c : ℝ≥0) {f x}, Rep f x → Rep (fun ω => c * f ω) (c • x)
  inner__eq : ∀ {f g x y}, Rep f x → Rep g y → inner_ x y = ∫ ω, f ω * g ω ∂ν
  law : ∀ {f x}, Rep f x → x.lawOn = ν.map f

theorem Struct48.aux349 {J : Type} [Fintype J] {x x' : J → RFiltration L} (h : Struct48 x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Flat L ν), ∀ j, Φ.Rep (fun ω => ω j) (x j) := by
  obtain ⟨ν, fin, fn162, iso, add, smul, coord, law, -⟩ := h.zero_zero
  have zero : fn162 0 = 0 := by simpa using smul 0 0
  have inner__eq_inner : ∀ f g, inner_ (fn162 f) (fn162 g) = ∫ ω, f ω * g ω ∂ν := fun f g => by
    have : inner_ (fn162 f) (fn162 g) = inner ℝ g f := by
      rw [inner_, nrm, nrm, ← zero, iso.dist_eq, iso.dist_eq, iso.dist_eq, dist_zero_right, dist_zero_right,
        dist_eq_norm, norm_sub_sq_real, real_inner_comm]
      ring
    rw [this, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
  refine ⟨ν, fin, ⟨fun f y => Measurable f ∧ ∃ F : Lp ℝ 2 ν, F =ᵐ[ν] f ∧ fn162 F = y, fun h => h.1, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, fun j => ⟨measurable_pi_apply j, (coord j).imp fun F hF => ⟨hF.1, hF.2.1⟩⟩⟩
  · rintro f _ ⟨-, F, e, rfl⟩
    exact (Lp.memLp F).ae_eq e
  · exact fun hf h2 => ⟨_, hf, h2.toLp _, h2.coeFn_toLp, rfl⟩
  · rintro f g _ _ ⟨hf, F, e, rfl⟩ ⟨hg, G, e', rfl⟩
    exact ⟨hf.add hg, F + G, (Lp.coeFn_add F G).trans (e.add e'), add F G⟩
  · rintro c f _ ⟨hf, F, e, rfl⟩
    exact ⟨hf.const_mul _, (c : ℝ) • F, (Lp.coeFn_smul _ F).trans (e.const_smul (c : ℝ)), smul c F⟩
  · rintro f g _ _ ⟨-, F, e, rfl⟩ ⟨-, G, e', rfl⟩
    exact (inner__eq_inner F G).trans (integral_congr_ae (e.mul e'))
  · rintro f _ ⟨-, F, e, rfl⟩
    rw [law, Measure.map_congr e]

end RFiltration
end CoreLib
