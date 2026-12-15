module

public import Arithmetic.CoreLib.DegreeFn.OneNamespaceGlobalSystem
public import Arithmetic.CoreLib.GlobalSystem.RelInclNe
public import Arithmetic.CoreLib.NSAntiAntitoneTop.AntiAntitoneTop
import Arithmetic.CoreLib.StepEqStep.AntiAntitoneEqGtStepMulAndStep
import Arithmetic.CoreLib.GlobalSystem.ConvEqGt
import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

theorem stepEq_one_iff_integralIn {K : Type} [Field K] {M : FinSystem.{0} K} {y : M.F} {R : ℕ} :
    StepEqStep y 1 R ↔ ProjLine.IntegralIn y R := by
  simp only [StepEqStep, ProjLine.IntegralIn, div_one, one_mul]
  refine and_congr_right fun h => and_congr_right fun _ => ⟨fun h' => h' _ (lt_add_one _), fun h' a ha => ?_⟩
  have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact le_bot_iff.1 ((h a).le.trans ((y.anti (by exact_mod_cast this)).trans h'.le))
theorem StepEqStep.box {L : Type} [ValLattice L] {y z : RFiltration L} {δ R R' : ℝ} (hδ : 0 < δ) (hy : StepEqStep y δ R) (hz : StepEqStep z δ R') :
    StepEqStep (y ⊞₂ z) δ (R + R') := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [hy.step_eq_conv_div hδ hz, hy.step_eq_conv_div hδ hz, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [RFiltration.step_eq_step7]
    refine top_le_iff.1 (le_iInf₂ fun c hc => le_iSup_of_le (-R) (le_inf hy.2.1.ge (hz.2.1.ge.trans (z.anti ?_))))
    linarith [Set.mem_Iio.1 hc]
  · obtain ⟨c, h₁, h₂⟩ := exists_between ha
    rw [RFiltration.step_eq_step7]
    refine le_bot_iff.1 (iInf₂_le_of_le c h₂ (iSup_le fun b => ?_))
    rcases lt_or_ge R b with h | h
    · exact inf_le_of_left_le (hy.2.2 b h).le
    · exact inf_le_of_right_le (hz.2.2 _ (by linarith)).le
theorem StepEqStep.step_eq_step7 {L : Type} [ValLattice L] {y z : RFiltration L} {δ R : ℝ} (hδ : 0 < δ) (hy : StepEqStep y δ R) (hz : StepEqStep z δ R)
    (i : ℤ) : (y ⊞₂ z).step (i * δ) =
      (Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ) := by
  rw [hy.step_eq_conv_div hδ hz, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast, NSAntiAntitoneTop.conv]
theorem StepEqStep.integral_eq {L : Type} [ValLattice L] {y : RFiltration L} {δ R : ℝ} (hδ : 0 < δ) (hy : StepEqStep y δ R) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {r : ℕ} (hr : R ≤ r * δ) :
    ∫ a, χ (y.step a) = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (y.step (i * δ)) := by
  obtain ⟨hY, htop⟩ := hy.antiAntitone_eq_gt_step_mul_and_step hδ (Nat.floor_le_of_le ((div_le_iff₀ hδ).2 hr))
  rw [← integral_div_eq_mul hδ (fun i => χ (y.step (i * δ))) _ fun i hi => ?_]
  · simp only [← hy.eq_mul4]
  · rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
    · rw [top_le_iff.1 (htop.ge.trans (hY.anti (not_lt.1 h))), h₁]
    · rw [hY.bot i (not_le.1 h), h₀]

namespace GlobalSystem
variable {A : GlobalSystem} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
theorem zero_le_along (y z : A.M.F) : 0 ≤ A.along ℓ y z := integral_nonneg fun _ => ENNReal.toReal_nonneg

private def iInfFinsetRel (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.inclOf ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.inclOf ℓ (y.step a ⊓ z.step (c - a)))

private theorem along_eq_integral_iInf (y z : A.M.F) : A.along ℓ y z = ∫ c, (iInfFinsetRel ℓ y z c).toReal := rfl

private theorem iInf_eq_iInf8 {y' z' : A.M.F} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : iInfFinsetRel ℓ y' z' c = iInfFinsetRel ℓ y z (θ c) := by
  simp only [iInfFinsetRel, RFiltration.step_eq_step5 θ hφ hy hz h, hy, hz, h]
  exact iInf_finset_sup_eq _ (fun a => A.inclOf ℓ (y.step a ⊓ z.step (θ c - a))) hφ

private theorem iInf_eq_convEq_div (hδ : 0 < δ) (hy : StepEqStep y δ R) (hz : StepEqStep z δ R) (c : ℝ) : iInfFinsetRel ℓ y z c =
    (convEqGt ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).indic ℓ := by
  classical
  rw [iInfFinsetRel, Pred20.indic, convEq_one_eq_conv, ← hy.step_eq_conv_div hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.pl ℓ).T.rel_le_rel3 _ (Finset.sup_le fun a _ => ?_))
  · simp only [convEq_eq_icc_sub, Finset.sup_image, Function.comp_def, hz.step_sub_mul_eq hδ, le_refl]
  · refine ((A.inclOf ℓ).mono (hy.step_sub_le_step hδ c a)).trans ?_
    rw [hz.step_sub_mul_eq hδ, inclOf_eq_inclOf3]
    exact (NSAntiAntitoneTop.sub_le_conv (antiAntitone_eq_gt_eqGt (hy.antiAntitone_eq_gt_step_mul_and_step hδ le_rfl).1) (antiAntitone_eq_gt_eqGt (hz.antiAntitone_eq_gt_step_mul_and_step hδ le_rfl).1).anti _ _).2 ℓ

private theorem along_eq_mul_sum (hδ : 0 < δ) (hy : StepEqStep y δ R) (hz : StepEqStep z δ R) :
    A.along ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((convEqGt ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).indic ℓ).toReal := by
  obtain ⟨hY, hy'⟩ := hy.antiAntitone_eq_gt_step_mul_and_step hδ le_rfl
  obtain ⟨eqGt5, hz'⟩ := hz.antiAntitone_eq_gt_step_mul_and_step hδ le_rfl
  simp only [along_eq_integral_iInf, iInf_eq_convEq_div ℓ hδ hy hz]
  refine integral_div_eq_mul hδ (fun i => ((convEqGt _ _ _ i).indic ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.pl ℓ).T.rel2 ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((NSAntiAntitoneTop.sub_le_conv (antiAntitone_eq_gt_eqGt hY) (antiAntitone_eq_gt_eqGt eqGt5).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.inclOf ℓ).mono (le_top.trans hy'.ge))
      ((A.inclOf ℓ).mono (le_top.trans (hz'.ge.trans (eqGt5.anti (by omega)))))
  · rw [convEq_one_eq_conv, NSAntiAntitoneTop.conv_eq_bot eqGt5 (not_le.1 h), inclOf_bot_eq_bot]
    exact bot_le

private theorem convEq_div_eq_gt_step_mul_eq (hδ : 0 < δ) (hy : StepEqStep y δ R) (hz : StepEqStep z δ R) (i : ℤ) :
    (convEqGt ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).indic ℓ =
      (A.pl ℓ).T.rel (A.inclOf ℓ ((y ⊞₂ z).step (i * δ))) ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.inclOf ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) := by
  rw [Pred20.indic, convEq_one_eq_conv, convEq_eq_icc_sub, hy.step_eq_step7 hδ hz, NSAntiAntitoneTop.conv]

theorem along_aux_eq_along (y z : A.M.F) (c c' : ℝ) : A.along ℓ (y.aux30 c) (z.aux30 c') = A.along ℓ y z := by
  have h := iInf_eq_iInf8 ℓ (y := y) (z := z) (OrderIso.subRight (c + c')) (Equiv.subRight c).surjective
    (y.aux_step_eq_step_sub c) (z.aux_step_eq_step_sub c') fun a b => by simp; ring
  simp only [along_eq_integral_iInf, h]
  exact integral_sub_right_eq_self (fun a => (iInfFinsetRel ℓ y z a).toReal) (c + c')

theorem along_smul_eq_mul (ξ : ℝ≥0) (y z : A.M.F) : A.along ℓ (ξ • y) (ξ • z) = ξ * A.along ℓ y z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.zero_smul', MetricCone.zero_smul', along_eq_mul_sum ℓ one_pos StepEqStep.trivObj StepEqStep.trivObj]
    simp
  have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 hξ.pos
  have h := iInf_eq_iInf8 ℓ (y := y) (z := z) (OrderIso.divRight₀ (ξ : ℝ) hpos)
    (OrderIso.divRight₀ (ξ : ℝ) hpos).surjective (RFiltration.smul_step_step hξ y) (RFiltration.smul_step_step hξ z) fun a b => sub_div a b _
  simp only [along_eq_integral_iInf, h]
  exact (Measure.integral_comp_div (fun a => (iInfFinsetRel ℓ y z a).toReal) ξ).trans (by rw [abs_of_pos hpos, smul_eq_mul])

theorem along_eq_mul_sum_mem_ioc_sub (hδ : 0 < δ) (hy : StepEqStep y δ R) (hz : StepEqStep z δ R) :
    A.along ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((A.pl ℓ).T.rel (A.inclOf ℓ ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.inclOf ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  simp only [along_eq_mul_sum ℓ hδ hy hz, convEq_div_eq_gt_step_mul_eq ℓ hδ hy hz]
end GlobalSystem

namespace DegreeFn
variable {A : GlobalSystem} (d : DegreeFn A) {y z : A.M.F} {δ R : ℝ}
include d
open GlobalSystem

private theorem convEq_div_eq_gt (r3 : A.RangeStepFinite y) (r4 : A.RangeStepFinite z) (i : ℤ) :
    (convEqGt ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).And3 :=
  convEq_and d (fun _ => ⟨r3.2 _, r4.2 _⟩) i

private theorem hasSum_eq_gt_mul (hδ : 0 < δ) (r3 : A.RangeStepFinite y) (r4 : A.RangeStepFinite z) (hy : StepEqStep y δ R) (hz : StepEqStep z δ R)
    {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.along ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), ∑' ℓ, w ℓ *
      ((convEqGt ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).indic ℓ).toReal) := by
  refine ((hasSum_sum fun i _ => ((d.convEq_div_eq_gt r3 r4 i).fin.summable_eq_gt_mul hw).hasSum).mul_left δ).congr_fun
    fun ℓ => ?_
  rw [along_eq_mul_sum ℓ hδ hy hz, mul_left_comm, Finset.mul_sum _ _ (w ℓ)]

theorem rel_inclOf_step_mul (hδ : 0 < δ) (r3 : A.RangeStepFinite y) (r4 : A.RangeStepFinite z) (hy : StepEqStep y δ R) (hz : StepEqStep z δ R)
    (ℓ : Nat.Primes) (i : ℤ) : (A.pl ℓ).T.rel (A.inclOf ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.inclOf ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) ≠ ∞ :=
  convEq_div_eq_gt_step_mul_eq ℓ hδ hy hz i ▸ (d.convEq_div_eq_gt r3 r4 i).fin.ne8 ℓ
theorem summable_primes_eq_gt_log_mul_along (hδ : 0 < δ) (r3 : A.RangeStepFinite y) (r4 : A.RangeStepFinite z) (hy : StepEqStep y δ R) (hz : StepEqStep z δ R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.along ℓ y z :=
  (d.hasSum_eq_gt_mul hδ r3 r4 hy hz (c := 1) fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]).summable

theorem fn25 (hδ : 0 < δ) (hR : δ ≤ R) (r3 : A.RangeStepFinite y) (r4 : A.RangeStepFinite z) (hy : StepEqStep y δ R) (hz : StepEqStep z δ R)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (w : Nat.Primes → ℝ) (c : ℝ) (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ)
    (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.Struct70 S → A.Struct70 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.relInclOfToReal ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.along ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ)) := by
  obtain ⟨hY, hy'⟩ := hy.antiAntitone_eq_gt_step_mul_and_step hδ le_rfl
  obtain ⟨eqGt5, hz'⟩ := hz.antiAntitone_eq_gt_step_mul_and_step hδ le_rfl
  obtain ⟨q, hq, x2⟩ := mul_le_pow_and ((one_le_div hδ).2 hR)
  have x3 := sum_mem_ioc_sub_add_sum_mem d hY eqGt5 hq (hy'.trans hz'.symm) (fun _ => ⟨r3.2 _, r4.2 _⟩) χ h₀ hw hχ
  have h6 : δ * (2 ^ q * (q + 1) * e) ≤ 24 * R * Real.log (2 * R / δ) * e := by
    calc δ * (2 ^ q * (q + 1) * e) ≤ δ * (24 * (R / δ) * Real.log (2 * (R / δ)) * e) := by gcongr
      _ = _ := by rw [mul_div_assoc 2]; field_simp
  have := mul_le_mul_of_nonneg_left x3 hδ.le
  simp only [(d.hasSum_eq_gt_mul hδ r3 r4 hy hz hw).tsum_eq, hy.step_eq_step7 hδ hz]
  simp only [NSAntiAntitoneTop.conv, mul_sub, mul_add] at this
  linarith

end DegreeFn
end CoreLib
