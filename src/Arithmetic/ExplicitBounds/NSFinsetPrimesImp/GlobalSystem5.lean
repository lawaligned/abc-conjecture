import Arithmetic.ExplicitBounds.NSFinsetPrimesImp.AbsAtomEqGtOne
import Arithmetic.CoreLib.RFiltration.RealIciEqStep
import Arithmetic.CoreLib.NSStruct.ContinuousAtEqGtGaussianReal
import Arithmetic.CoreLib.ModularVal.ZeroLeRel

open scoped NNReal

noncomputable section

namespace ExplicitBounds2.NSFinsetPrimesImp
open CoreLib ModularVal

open MeasureTheory ProbabilityTheory Set

private theorem gaussianReal_zero_one_ico (a a' : ℝ) :
    gaussianReal 0 1 (Ico a a') ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Ico a a', gaussianPDF 0 1 x
      ≤ ∫⁻ _ in Ico a a', ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        rw [neg_div]
        exact neg_nonpos.2 (by positivity)
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
        rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]

private theorem aux172 {d b b' : ℝ} (hd : 0 < d) (h : b ≤ b') :
    |gaussianRealZeroOneRealAbs d b - gaussianRealZeroOneRealAbs d b'| ≤ (b' - b) / (d * Real.sqrt (2 * Real.pi)) := by
  have h6 : ∀ c : ℝ, {z : ℝ | c ≤ d * z} = Ici (c / d) := fun c => by
    ext z
    simp only [mem_ofPred_eq, mem_Ici, div_le_iff₀ hd, mul_comm z d]
  have h8 : b / d ≤ b' / d := div_le_div_of_nonneg_right h hd.le
  have split : gaussianReal 0 1 (Ici (b / d)) =
      gaussianReal 0 1 (Ico (b / d) (b' / d)) + gaussianReal 0 1 (Ici (b' / d)) := by
    rw [← Ico_union_Ici_eq_Ici h8]
    exact measure_union (disjoint_left.2 fun z h1 h2 => (not_le.2 h1.2) h2) measurableSet_Ici
  have e : gaussianRealZeroOneRealAbs d b - gaussianRealZeroOneRealAbs d b' = (gaussianReal 0 1 (Ico (b / d) (b' / d))).toReal := by
    simp only [gaussianRealZeroOneRealAbs, h6, measureReal_def, split]
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hnn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (b' / d - b / d) :=
    mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (sub_nonneg.2 h8)
  rw [e, abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_le_of_le_ofReal hnn (gaussianReal_zero_one_ico _ _)).trans (le_of_eq ?_)
  field_simp

theorem zeroLt15 : ZeroLtImpAbsGaussianReal := by
  intro d b b' hd
  rcases le_total b b' with h | h
  · rw [abs_sub_comm b b', abs_of_nonneg (sub_nonneg.2 h)]
    exact aux172 hd h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact aux172 hd h

theorem valLattice : ValLatticeRFiltrationGeZeroLt := by
  intro L _ y v _ law c
  have scale : (gaussianReal 0 1).map (Real.sqrt v * ·) = gaussianReal 0 v := by
    convert gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt v) using 2
    · simp
    · ext
      simp
  rw [← RFiltration.real_ici_eq_step, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici,
    gaussianRealZeroOneRealAbs]
  rfl

theorem valLattice2 : ValLatticeRFiltrationGe := by
  intro L _ x w v e r b fn94 hr law hd
  have h6 : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast fn94)
  have x2 := valLattice L w v fn94 law
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul v.coe_nonneg]
  have field32 : ∀ a : ℝ, rel (w.step (a - r)) (w.step a) ≤ r / Real.sqrt (2 * Real.pi * v) := by
    intro a
    rw [rel, inf_eq_right.2 (w.anti (by linarith)), x2, x2, e1]
    have h := zeroLt15 (Real.sqrt v) (a - r) a h6
    rw [show a - r - a = -r by ring, abs_neg, abs_of_pos hr] at h
    exact (le_abs_self _).trans h
  have h8 : ∀ (p q : RFiltration L) (a : ℝ), dist p q ≤ e →
      rel (p.step a) (q.step (a - r)) ≤ (e / r) ^ 2 := by
    intro p q a h
    have c := RFiltration.pow_mul_rel_step p q a hr
    have h2 : dist p q ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ dist_nonneg h 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h1 := (rel_le_rel_add_rel _ (w.step (b - r)) _).trans (add_le_add (h8 x w b hd) (field32 b))
  have t := rel_le_rel_add_rel (w.step b) (w.step (b + r)) (x.step b)
  have c2 := h8 w x (b + r) (by rwa [dist_comm])
  have g2 := field32 (b + r)
  rw [add_sub_cancel_right] at c2 g2
  rw [spread_eq_rel_add, mul_div_assoc]
  linarith

theorem globalSystem77 : GlobalSystemPrimesRes :=
  fun A P y w v e r b fn94 hr law hd =>
    valLattice2 _ (A.pushforwardEqRes P y) w v e r b fn94 hr law hd

end ExplicitBounds2.NSFinsetPrimesImp
