module

public import Arithmetic.CoreLib.ModP.StepSubImpStepSubSmul
public import Arithmetic.CoreLib.FieldSystem.FieldSystemImports
import Arithmetic.CoreLib.ModP.InPolarOfRV
import Arithmetic.CoreLib.RFiltration.AverageEqZero
import Arithmetic.CoreLib.RFiltration.DistAuxEqAbs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone

variable {A : GlobalSystem}

abbrev Struct65 (d : DegreeFn A) (C : ℝ) : Prop := d.Struct65 C

structure IsRat (d : DegreeFn A) (y : A.M.F) (R B : ℝ) : Prop where
  fin : A.RangeStepFinite y
  mean : y.average = 0
  range : StepSubEq y R
  ht : d.D y ≤ B

theorem isDense (A : GlobalSystem) : A.toFieldSystem.IsDense :=
  ⟨fun ι _ => Set.eq_univ_of_forall (A.dense ι), 2, by norm_num, by norm_num⟩
instance : A.toFieldSystem.IsDense := isDense A

theorem totalOf_sub_unit_eq2 (A : GlobalSystem) : totalOf (A.M.Sub Unit) = 1 := A.mass
theorem pushforwardEq_smul_eq_smul_pushforwardEq (P) (g : Ren) (y : A.M.F) : A.pushforwardEqRes P (g • y) = g • A.pushforwardEqRes P y := GlobalSystem.pushforwardEq_eqEq_eq_res P g y
theorem pushforwardEq_average_eq_average (P) (y : A.M.F) : (A.pushforwardEqRes P y).average = y.average ∧ nrm (A.pushforwardEqRes P y) = nrm y :=
  ⟨GlobalSystem.pushforwardEq_average_eq_average P y, GlobalSystem.nrm_pushforwardEq_eq_nrm P y⟩
theorem pushforwardEq (P) (y z : A.M.F) : dist (A.pushforwardEqRes P y) (A.pushforwardEqRes P z) ≤ dist y z := by
  simpa using (GlobalSystem.pushforwardEq P).dist_le_mul y z
theorem stepSub_imp_stepSub_pushforwardEq (P) {y : A.M.F} {δ R : ℝ} :
    (StepSubEq y R → StepSubEq (A.pushforwardEqRes P y) R) ∧ (StepEqStepMulDiv y δ R → StepEqStepMulDiv (A.pushforwardEqRes P y) δ R) :=
  stepSub_imp_stepSub_pushforward _ (A.fintypeSubDimOfEq P) (A.red_top_sub_unit P)
theorem pushforwardEq_ofRV_tow058570_eq (P) {Γ : Type} {Z : Omega → Γ} (h : Loc Z) : A.pushforwardEqRes P (ofRV A.toFieldSystem Z) = ofRV (A.res P) Z :=
  A.pushforwardEq_eq_res P (ker_isTame h)
theorem pushforwardEq_leSub_tow058570_eq (P) (I : Finset CoordIdx) : A.pushforwardEqRes P (leSubTopDef A.toFieldSystem I) = leSubTopDef (A.res P) I :=
  A.pushforwardEq_eq_res P (leSub_top_isTame I)
theorem supportedIn2 {y : A.M.F} (h : A.RangeStepFinite y) : ∃ I, SupportedIn I y :=
  h.aux258.imp fun I hI => supportedIn3 fun t => FinSystem.mem_exists3 (hI I subset_rfl t)
theorem inPolar3 {y : A.M.F} (h : y.average = 0) : InPolar y := inPolar5 A.prod h

variable {d : DegreeFn A} {C : ℝ}
private theorem aux_eq9 (y : A.M.F) (c : ℝ) : d.D (y.aux30 c) = d.D y := by simpa using d.smul_eq_mul2 1 c y
namespace IsRat
variable {y : A.M.F} {R B : ℝ}
theorem mono (h : IsRat d y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : IsRat d y R' B' :=
  ⟨h.fin, h.mean, h.range.mono hR, h.ht.trans hB⟩
set_option linter.unusedVariables false
theorem trivObj (hA : Struct65 d C) : IsRat d 0 0 0 :=
  ⟨.trivObj, RFiltration.zero_average_eq_zero, ⟨RFiltration.const_rFiltration_step_eq_top (by simp), fun _ => RFiltration.const_rFiltration_step_eq⟩, d.zero_eq8.le⟩
theorem g (hA : Struct65 d C) (h : IsRat d y R B) (g : Ren) : IsRat d (g • y) R B :=
  ⟨h.fin.eqEq9 g, (smul_lawOn_eq_lawOn g y).2.trans h.mean, (stepSub_imp_stepSub_smul (δ := 0) g).1 h.range, (d.eqEq_eq5 g h.fin).trans_le h.ht⟩
theorem smul (hA : Struct65 d C) (h : IsRat d y R B) (c : ℝ≥0) : IsRat d (c • y) (c * R) (c * B) :=
  ⟨h.fin.smul c, by rw [RFiltration.smul_average_eq_mul, h.mean, mul_zero], h.range.smul c, by
    rw [← aux_eq9 _ 0, d.smul_eq_mul2]
    exact mul_le_mul_of_nonneg_left h.ht c.2⟩
theorem average2 (hA : Struct65 d C) (h : A.RangeStepFinite y) (hR : StepSubEq y R) : IsRat d y.average2 (R + |y.average|) (d.D y) :=
  ⟨h.aux30 _, RFiltration.average_eq_zero5 (totalOf_sub_unit_eq2 A) y, abs_neg y.average ▸ hR.aux30 _, (aux_eq9 y _).le⟩
theorem aux11 (hA : Struct65 d C) (h : IsRat d y R B) (a : ℝ≥0) :
    IsRat d (y.aux11 a).average2 (a + |(y.aux11 a).average|) B :=
  (average2 hA (h.fin.aux11 a) (stepSub_aux a y)).mono le_rfl ((d.aux_le2 h.fin a).trans h.ht)
theorem aux26 (hA : Struct65 d C) (h : IsRat d y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, A.RangeStepFinite w ∧ StepEqStepMulDiv w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.average| ≤ 2 * δ := by
  obtain ⟨θ, ⟨h6, θ₁⟩, hD⟩ := d.aux265 h.fin hδ
  have step : ∀ a, ((y.aux26 δ θ hδ).aux30 (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := fun a => by simp
  have imp2 : dist ((y.aux26 δ θ hδ).aux30 (-θ)) y ≤ 2 * δ := by
    have shift := RFiltration.dist_aux_eq_abs (totalOf_sub_unit_eq2 A) (y.aux26 δ θ hδ) (-θ)
    have round := RFiltration.dist_aux_le_mul_sqrt_totalOf (θ := θ) hδ y
    rw [totalOf_sub_unit_eq2 A, Real.sqrt_one, mul_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg h6] at shift
    linarith [dist_triangle ((y.aux26 δ θ hδ).aux30 (-θ)) (y.aux26 δ θ hδ) y]
  refine ⟨_, (h.fin.aux26 θ hδ).aux30 _, ⟨fun a => ?_, ?_, fun a ha => ?_⟩, ?_, imp2,
    (dist_average_le_dist_average (totalOf_sub_unit_eq2 A) _ h.mean).2.trans imp2⟩
  · rw [step, step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (-R' / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    exact top_le_iff.1 (h.range.1.ge.trans ((y.anti (by linarith)).trans (step _).ge))
  · have := mul_le_mul_of_nonneg_left (Int.le_ceil (a / δ)) hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at this
    exact (step a).trans (h.range.2 _ (by linarith))
  · exact (aux_eq9 _ _).trans_le (hD.trans h.ht)
end IsRat
set_option linter.unusedVariables false in
theorem rangeStep_indic_step_and (hA : Struct65 d C) {z : A.M.F} (h : A.RangeStepFinite z) {ϑ : ℝ} (h6 : 0 < ϑ) {r : ℕ} (hz : StepEqStepMulDiv z ϑ (r * ϑ)) :
    (∀ a, A.RangeStepFinite (RFiltration.indic (z.step a))) ∧
    ϑ * ∑ v : Fin (2 * r), d.D (RFiltration.indic (z.step (((v : ℕ) + 1 - r) * ϑ))) = d.D z := by
  refine ⟨fun a => .indic (h.2 a), ?_⟩
  rw [DegreeFn.D, StepEqStep.integral_eq h6 hz d.deg d.deg_bot_sub_eq_zero d.deg_top_sub_eq_zero le_rfl, ← mul_neg, ← Finset.sum_neg_distrib]
  simp only [d.indic_eq_sub_deg]
  refine congrArg _ (Finset.sum_bij (fun v _ => (v : ℕ) + 1 - (r : ℤ)) (fun v _ => ?_) (fun v _ w _ e => ?_)
    (fun i hi => ?_) fun v _ => by push_cast; rfl)
  · rw [Finset.mem_Ioc]
    omega
  · exact Fin.ext (by omega)
  · rw [Finset.mem_Ioc] at hi
    exact ⟨⟨(i + r - 1).toNat, by omega⟩, Finset.mem_univ _, by simp only; omega⟩

theorem dist_le_mul_and_dist_le_mul (hA : Struct65 d C) {y z : A.M.F} {R R' B B' δ S : ℝ} (hy : IsRat d y R B) (hz : IsRat d z R' B')
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) : ∃ (y' z' : A.M.F) (f : Nat.Primes → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ A.RangeStepFinite (y' ⊞₂ z') ∧ StepSubEq (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + C * S * (2 * S / δ) ∧ (∀ P, 0 ≤ f P) ∧
      (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ B + B' + C * S * (2 * S / δ)) ∧
      ∀ P, dist (A.pushforwardEqRes P (y' ⊞₂ z')) (A.pushforwardEqRes P y' ⊞₂ A.pushforwardEqRes P z') ^ 2 ≤ 8 * S * f P ∧
        dist y' z' ^ 2 ≤ dist (A.pushforwardEqRes P y') (A.pushforwardEqRes P z') ^ 2 + 8 * S * f P := by
  obtain ⟨y', h6, my, x2, ny, -⟩ := hy.aux26 hA hδ le_rfl
  obtain ⟨z', x3, impPolynomialMvPolynomial2, x4, nz, -⟩ := hz.aux26 hA hδ le_rfl
  have s3 : StepEqStep y' δ S := ⟨my.1, my.2.mono hR⟩
  have s4 : StepEqStep z' δ S := ⟨impPolynomialMvPolynomial2.1, impPolynomialMvPolynomial2.2.mono hR'⟩
  have hS : δ ≤ S := by linarith [hy.range.zero_le31 (totalOf_sub_unit_eq2 A)]
  have h8 : 0 ≤ S := hδ.le.trans hS
  have box := hA.box y' z' δ S hδ hS h6 x3 s3 s4
  have log : C * S * Real.log (2 * S / δ) ≤ C * S * (2 * S / δ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (mul_nonneg hA.nonneg h8)
  have part : ∀ T : Finset Nat.Primes, ∑ P ∈ T, A.along P y' z' * Real.log (P : ℕ) + d.D (y' ⊞₂ z') ≤
      B + B' + C * S * (2 * S / δ) := fun T => by
    have := (d.summable_primes_eq_gt_log_mul_along hδ h6 x3 s3 s4).sum_le_tsum T fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (GlobalSystem.zero_le_along ℓ y' z')
    simp only [DegreeFn.addSubSum] at box
    simp only [mul_comm (A.along _ y' z')]
    linarith
  refine ⟨y', z', fun P => A.along P y' z', ny, nz, h6.box x3, (my.2.box impPolynomialMvPolynomial2.2).mono (by linarith),
    by simpa using part ∅, fun P => GlobalSystem.zero_le_along P y' z',
    fun T => by linarith [part T, d.zero_le2 (h6.box x3)], fun P => ?_⟩
  obtain ⟨gp, prod⟩ := d.dist_pushforwardEq_pow_le hδ h6 x3 s3 s4 P
  refine ⟨gp, ?_⟩
  rw [dist_pow_eq_pow_add, dist_pow_eq_pow_add, GlobalSystem.nrm_pushforwardEq_eq_nrm, GlobalSystem.nrm_pushforwardEq_eq_nrm]
  linarith

end CoreLib.ModP
