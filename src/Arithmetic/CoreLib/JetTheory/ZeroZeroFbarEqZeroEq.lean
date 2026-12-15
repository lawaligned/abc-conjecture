module
public import Arithmetic.CoreLib.JetTheory.NrmEqGtPowEq

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.NSAddEq2
open MetricCone ModP
variable {p m : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} {X Y : Omega → ZMod (p ^ (m + 1))}
  (hE : IsUniform (paired X Y))
include hE

theorem eqZero_eq_eqZero_and_eqGt_eq_eqGt {x x' y y' : OmegaImpZMod W (m + 1)} (hx : ∀ E, IsUniform E → x E = x' E) (hy : ∀ E, IsUniform E → y E = y' E) :
    eqZeroEqGt x y X Y = eqZeroEqGt x' y' X Y ∧ eqGtAddDefEqGt x y X Y = eqGtAddDefEqGt x' y' X Y ∧ ∀ s, eqGtAddZModPow x y X Y s = eqGtAddZModPow x' y' X Y s := by
  obtain ⟨hX, hY, -⟩ := isUniform_paired_iff_isUniform.1 hE
  have hS := (isUniform_paired_iff_isUniform.1 (isUniform_paired_eq_gt_add2 hE)).1
  refine ⟨?_, ?_, fun s => ?_⟩
  · rw [eqZeroEqGt, eqZeroEqGt, hx X hX, hx Y hY, hy Y hY, hx _ hS]
  · rw [eqGtAddDefEqGt, eqGtAddDefEqGt, hx X hX, hx Y hY, hy Y hY, hx _ hS]
  · rw [eqGtAddZModPow, eqGtAddZModPow, hx X hX, hx Y hY, hy Y hY, hx _ (isUniform_paired_iff_isUniform.1 (NSGeneralPosition2.isUniform_paired_eq_gt_add_mul hE _)).1]

variable [W.IsDense] (S : ImpImp4 D) {η l : ℝ}

theorem zero_zeroFbar_eqZero_eq (h : ModP.Struct39 p η l) (hI : window η l ⊆ iooDivDef p) :
    zero7 p (zeroFbarOnePoint p) (eqZeroAddOne S (eq21 η l) X Y) = zero7 p (zeroFbarOnePoint p) (one9 S (eq21 η l) X Y) ∧
      ∀ s : ZMod p, dist (frobLimit p (zeroFbarOnePoint p) (eqZeroAddOne S (eq21 η l) X Y) (ptEmb p s)) (eqGtAddOne S (eq21 η l) X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * logRatio η := by
  obtain ⟨L⟩ := zero_zero (D := D) h
  have top : ∀ E, IsUniform E → S.G (eq21 η l) (m + 1) (m + 1) E = OmegaImpZMod.mul (lo η l).toNNReal (L.G (m + 1)) E :=
    fun E hE => by rw [S.smul_eq_smul3 (admissibleWt_windowInd3 hI) _ le_rfl hE, S.eq340, S.link η l h hI L _ E hE]
  have low : ∀ E, IsUniform E → S.G (eq21 η l) (m + 1) m E = OmegaImpZMod.mul (lo η l).toNNReal ((L.G m).up (m + 1)) E :=
    fun E hE => (S.smul_eq_smul3 (admissibleWt_windowInd3 hI) _ m.le_succ hE).trans
      (congrArg _ (S.link η l h hI L m _ (hE.comp (cardDiv_truncMod_zMod_pow m.le_succ))))
  obtain ⟨eA, eB, x2⟩ := eqZero_eq_eqZero_and_eqGt_eq_eqGt hE top low
  simp only [eqZeroAddOne, one9, eqGtAddOne, eA, eB, x2]
  exact aux381 h L m hE

variable {ξ : CurveReduction p W.M} (s : ZMod p)

theorem mul_add_sub_mul_nrm_add_mul (h : ModP.Struct39 p η l) (hI : window η l ⊆ iooDivDef p) {t : ℝ} (ht : 0 < t) (h6 : t ≤ 1) (hη : η ≤ t ^ 2)
    (test : nrm (zero7 p (zeroFbarOnePoint p) (eqZeroAddOne S (eq21 η l) X Y)) ^ 2 ≤ inner_ (zero7 p (zeroFbarOnePoint p) (eqZeroAddOne S (eq21 η l) X Y)) ξ) :
    (8 * m + 5 - (12 * nrm ξ + 8) * t) * integralMulRestrictIco p (eq21 η l) (eq21 η l) ≤
      inner_ (ξ.eq20 (ptEmb p s)) (eqGtAddOne S (eq21 η l) X Y s) := by
  have fib := test.trans (ProjLine.DefEqEq.inner__le_inner_6 _ _ (ptEmb p s))
  rw [nrm_zero_eq_nrm p _ _ (ptEmb p s), zero_eq_frobLimit] at fib
  have imp2 := (zero_zeroFbar_eqZero_eq hE S h hI).2 s
  obtain ⟨e₁, e₂⟩ := sqrt_mul_pow_mul h ht h6 hη
  have key := nrm_pow_sub_mul_nrm_mul_sub fib le_rfl (y := eqGtAddOne S (eq21 η l) X Y s)
  rw [nrm_eqGt_pow_eq S hE ((admissibleWt_windowInd3 hI).smul _), ProjLine.DefEqEq.nrm_eq_nrm14] at key
  have lin := mul_le_mul_of_nonneg_left ((Real.le_sqrt_of_sq_le imp2).trans e₁) (zero_le_nrm ξ)
  linarith

theorem mul_add_mul_integralMul {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ iooDivDef p)
    (test : ∀ η l, ModP.Struct39 p η l → window η l ⊆ U →
      nrm (zero7 p (zeroFbarOnePoint p) (eqZeroAddOne S (eq21 η l) X Y)) ^ 2 ≤ inner_ (zero7 p (zeroFbarOnePoint p) (eqZeroAddOne S (eq21 η l) X Y)) ξ) :
    (8 * m + 5) * integralMulRestrictIco p (fn231 U) (fn231 U) ≤ inner_ (ξ.eq20 (ptEmb p s)) (eqGtAddOne S (fn231 U) X Y s) := by
  have pf := admissibleWt6 hU.measurableSet hI
  have one : (1 : ℝ) ≤ 8 * m + 5 := by linarith [m.cast_nonneg (α := ℝ)]
  have x2 := zero_le_nrm ξ
  rw [← nrm_eqGt_pow_eq S hE pf s]
  refine nrm_pow_le_inner_ (8 * m + 5 + (12 * nrm ξ + 8)) fun t ht h6 => ?_
  obtain ⟨η, Λ, hη, eq57, sub, imp2⟩ := lt_and_parMem_and S.le20 hU hI (pow_pos ht 2)
  have h8 : ∀ l ∈ Λ, AdmissibleWtAndNot_mem p (eq21 η l) := fun l hl => (admissibleWt_windowInd3 ((sub l hl).trans hI)).smul _
  refine ⟨eqGtAddOne S (∑ l ∈ Λ, eq21 η l) X Y s, ?_, ?_⟩
  · refine le_trans (b := (8 * m + 5) * t) (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      (mul_le_mul_of_nonneg_right (by linarith) ht.le)
    rw [dist_comm, dist_eqGt_pow_eq S hE pf (AdmissibleWtAndNot_mem.aux16 h8), mul_pow]
    exact mul_le_mul (le_self_pow₀ one two_ne_zero) imp2.le
      (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  · have sum := (Finset.sum_le_sum fun l hl => mul_add_sub_mul_nrm_add_mul hE S s (eq57.par l hl) ((sub l hl).trans hI) ht h6 hη.le
      (test η l (eq57.par l hl) (sub l hl))).trans (sum_mem_inner__eqGt S hE h8 s _)
    rw [← Finset.mul_sum, ← integralMul_sum_mem_sum eq57 fun l hl => (sub l hl).trans hI] at sum
    rw [nrm_eqGt_pow_eq S hE (AdmissibleWtAndNot_mem.aux16 h8), ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (MeasureTheory.integral_nonneg fun _ => by positivity)) sum
    have : 0 ≤ (12 * nrm ξ + 8) * t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left one this, mul_nonneg (sq_nonneg (8 * m + 5 : ℝ)) ht.le]

end CoreLib.JetTheory.NSAddEq2
