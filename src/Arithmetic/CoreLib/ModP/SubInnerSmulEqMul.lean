module

public import Arithmetic.CoreLib.ModP.InnerEqDiv

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.AbcSetup
open MetricCone Convexity ProjLine VecImpCovec
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} {A B C A' B' G L Y : VecImpCovec a}

theorem zeroAnd_smul (h : ZeroAndZero A B) (s : ℝ≥0) : ZeroAndZero (s • A) B := by
  simpa only [VecImpCovec.one_ge_zero_smul] using h.smul s 1

theorem zeroAnd_smul2 (h : ZeroAndZero A B) (s : ℝ≥0) : ZeroAndZero A (s • B) := by
  simpa only [VecImpCovec.one_ge_zero_smul] using h.smul 1 s

theorem inv_smul_eq2 {s : ℝ≥0} (hs : s ≠ 0) (A : VecImpCovec a) : s⁻¹ • s • A = A := by
  rw [VecImpCovec.smul_eq_mul_smul, inv_mul_cancel₀ hs, VecImpCovec.one_ge_zero_smul]

theorem smul_inv_smul_eq2 {s : ℝ≥0} (hs : s ≠ 0) (A : VecImpCovec a) : s • s⁻¹ • A = A := by
  rw [VecImpCovec.smul_eq_mul_smul, mul_inv_cancel₀ hs, VecImpCovec.one_ge_zero_smul]

theorem zeroAnd8 {s : ℝ≥0} (hs : s ≠ 0) (h : ZeroAndZero (s • A) B) : ZeroAndZero A B := by
  simpa only [inv_smul_eq2 hs] using zeroAnd_smul h s⁻¹

theorem zeroAnd5 (h : Eq4 A B C) : ZeroAndZero C A := h.zeroAnd11 A.zeroAnd13 h.1.symm

theorem zeroAnd2 (h : Eq4 A B C) : ZeroAndZero C B := h.zeroAnd11 h.1 B.zeroAnd13

theorem aux148 (h : Eq4 A B C) : Le A C := ⟨B, h⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

theorem zeroAnd4 {c : ℝ≥0} (h : Le G (c • L)) : ZeroAndZero G L := by
  by_cases hc : c = 0
  · subst hc
    have h₁ : eq63 G G ≤ 0 := by
      simpa [smul_eq_mul10] using h.le246 G.zeroAnd13 h.zeroAnd11.symm
    have h₂ : nrm (G.f 0) = 0 := by
      rw [eq519] at h₁
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))
    have h₃ : nrm (G.h 0) = 0 := by rw [G.nrm_eq_nrm6 (isFinCovec_coordFn 0), h₂]
    refine (L.zeroAnd13.smul 0 1).congr ⟨?_, ?_⟩ ⟨by simp, by simp⟩
    · rw [nrm_eq_zero_iff.1 h₂]; simp
    · rw [nrm_eq_zero_iff.1 h₃]; simp
  · exact (zeroAnd8 hc h.zeroAnd11.symm).symm

theorem subInner_eq_sub_div (h : Le A B) (hA : ZeroAndZero A Y) (hB : ZeroAndZero B Y) : subInner_One B A Y = (eq63 B Y - eq63 A Y) / 2 := by
  obtain ⟨D, hD⟩ := h
  have z1 : ZeroAndZero D Y := hD.zeroAnd14 hA hB
  rw [subInner_eq_div hD z1, hD.eq63 hA z1]
  ring

theorem subInner_smul_eq_abs (h : ZeroAndZero L Y) (s t : ℝ≥0) : subInner_One (s • L) (t • L) Y = |(s : ℝ) - t| * eq63 L Y / 2 := by
  wlog hst : t ≤ s generalizing s t
  · rw [subInner_eq_subInner, this t s (le_of_not_ge hst), abs_sub_comm]
  rw [subInner_eq_sub_div (smul12 L hst) (zeroAnd_smul h t) (zeroAnd_smul h s), smul_eq_mul10, smul_eq_mul10,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]
  ring

theorem subInner_smul_eq_mul (s : ℝ≥0) (A B Y : VecImpCovec a) : subInner_One (s • A) (s • B) Y = s * subInner_One A B Y := by
  simpa only [VecImpCovec.one_ge_zero_smul, NNReal.coe_one, mul_one] using subInner_smul_eq_mul2 s 1 A B Y

theorem subInner_smul_eq_mul_subInner (t : ℝ≥0) (A B Y : VecImpCovec a) : subInner_One A B (t • Y) = t * subInner_One A B Y := by
  simpa only [VecImpCovec.one_ge_zero_smul, NNReal.coe_one, one_mul] using subInner_smul_eq_mul2 1 t A B Y

theorem subInner_le_subInner_add (hAB : ZeroAndZero A B) (hBC : ZeroAndZero B C) (hAC : ZeroAndZero A C) (Y : VecImpCovec a) :
    subInner_One A C Y ≤ subInner_One A B Y + subInner_One B C Y := by
  rw [← subInner_eq_subInner2 (box3 hAB) (box3 hBC.symm) hAC]
  exact subInner_le_subInner_add_subInner (box3 hAB) (box3 hBC.symm).symm hAB hAC B.zeroAnd13 hBC Y

theorem add_le_pow_add_one2 (hA : Eq4 A C A') (hB : Eq4 B C B') (h : Le A B) : Le A' B' := by
  have hAB := h.zeroAnd11
  have hA' : ZeroAndZero A A' := (zeroAnd5 hA).symm
  have hB' : ZeroAndZero B A' := (hA.zeroAnd11 hAB hB.1.symm).symm
  have hC' : ZeroAndZero C A' := (zeroAnd2 hA).symm
  refine aux315 (hB.zeroAnd11 hB' hC').symm ?_
  rw [subInner_eq_subInner2 hB hA hAB.symm, subInner_eq_sub_div h hA' hB', hB.eq63 hB' hC', hA.eq63 hA' hC']
  linarith

theorem aux435 (hA : Eq4 A C A') (hB : Eq4 B C B') (hAB : ZeroAndZero A B) (h : Le A' B') : Le A B := by
  have hC : ZeroAndZero C A := hA.1.symm
  refine aux315 hAB ?_
  rw [← subInner_eq_subInner2 hB hA hAB.symm, subInner_eq_sub_div h (zeroAnd5 hA) (hB.zeroAnd11 hAB.symm hC), hB.eq63 hAB.symm hC,
    hA.eq63 A.zeroAnd13 hC]
  linarith

theorem aux415 (l2 : Le A L) (hAB : ZeroAndZero A B) (hB : ZeroAndZero B L)
    (h : subInner_One B A L ≤ (eq63 B L - eq63 A L) / 2) : Le A B := by
  have hA := l2.zeroAnd11
  obtain ⟨D, hD⟩ := l2
  have hBD : ZeroAndZero B D := (hD.zeroAnd14 hAB hB.symm).symm
  have hDL : ZeroAndZero D L := (zeroAnd2 hD).symm
  refine aux435 hD (box3 hBD) hAB (aux315 ((box3 hBD).zeroAnd11 hB hDL).symm ?_)
  rw [subInner_eq_subInner2 (box3 hBD) hD hAB.symm, (box3 hBD).eq63 hB hDL]
  linarith [hD.eq63 hA hDL]

end CoreLib.ModP.AbcSetup
