import Arithmetic.E.NSIsUniformP.EqCastSuccAdd
import Arithmetic.CoreLib.ModP.ZModSymmComp

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone

namespace FactPrimeNeZero27

theorem dist_pow_le_pow {K : Type} [Field K] {W : FieldSystem K} {u v : W.M.F} {d : ℝ}
    (h : nrm v ^ 2 - d * nrm v ≤ inner_ v u) : dist u v ^ 2 ≤ nrm u ^ 2 - nrm v ^ 2 + 2 * d * nrm v := by
  rw [inner_, dist_comm] at h
  linarith

end FactPrimeNeZero27

open FactPrimeNeZero27 in
theorem aux126 : FactPrimeNeZero27 := by
  intro p _ _ W _ j l d η η' ν D L L' y h h' hw hw' hy hlo x2 hν E hE
  set a := nrm (L.G j E)
  set b := nrm (L'.G j E)
  have ha : a ^ 2 = j * logRatio η := (L.good j).nrm_pow_eq h hE
  have hb : b ^ 2 = j * logRatio η' := (L'.good j).nrm_pow_eq h' hE
  have ha0 : 0 ≤ a := dist_nonneg
  have h6 : 0 ≤ b := dist_nonneg
  have h8 : a ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have hl : (0 : ℝ) ≤ l := l.2
  have hn := nrm_le_nrm_add hy (NSFn2.eqvIs_eq_gt_smul2 (L.good j).eqvIsEqvIsEqvIs l) x2 hE
  rw [nrm_smul_eq_mul_nrm] at hn
  have hp0 : nrm (projAbsRenSmul (y E)) ≤ ν := hν E hE
  have h9 : 0 ≤ nrm (y E) := dist_nonneg
  have hp1 : 0 ≤ nrm (projAbsRenSmul (y E)) := dist_nonneg
  have hip := nrm_comp_pow_sub (NSFn2.eqvIs_eq_gt_smul2 (L'.good j).eqvIsEqvIsEqvIs l) (((L'.good j).ofRV4 h').smul l) hE.1
    (f := id) hE (hy.dependsOnRV hE) (isUniform_of_isUniform_iff.1 hlo E hE)
  have hd : dist (y E) (l • L'.G j E) ^ 2 ≤ nrm (y E) ^ 2 - (l * b) ^ 2 + 2 * d * (l * b) := by
    simpa only [Function.id_comp, nrm_smul_eq_mul_nrm] using dist_pow_le_pow hip
  obtain ⟨E', x3, ind⟩ := isUniform_and_indep_of_exists_omega (ZMod (p ^ j)) hE.1
  have h10 : 0 ≤ d := dist_nonneg.trans (hlo E' E (isUniform_paired_iff_isUniform.2 ⟨x3, hE, ind⟩))
  have hsq : nrm (y E) ^ 2 ≤ (l * a + ν + d) ^ 2 := pow_le_pow_left₀ h9 (by linarith) 2
  have h11 : 0 ≤ l * (d + ν) * (1 - a) := mul_nonneg (mul_nonneg hl (by linarith)) (by linarith)
  have h14 : 0 ≤ l * d * (1 - b) := mul_nonneg (mul_nonneg hl h10) (by linarith)
  have h15 : 0 ≤ l * ν := mul_nonneg hl (by linarith)
  rw [mul_sub, ← ha, ← hb]
  nlinarith

end Arithmetic2.E.NSIsUniformP
