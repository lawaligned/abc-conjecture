import Arithmetic.E.Lifting.Lifts

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.Lifting
open CoreLib CoreLib.ModP MetricCone

namespace DefGlobalSystemDegreeFn8

theorem sum_add_add_div (k : ℕ) : ∑ v : Fin (k + 2), (fn71 v : ℝ) = 2 + k / 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [fn71, Fin.val_succ]
  ring

end DefGlobalSystemDegreeFn8

theorem defGlobal11 : DefGlobalSystemDegreeFn8 := by
  intro K A d C n j s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hs hj x2 x3
  have ok := hs.ok
  obtain ⟨C', rfl, x4⟩ := Arithmetic2.NSDef.isRat_add_add_abs (C₀ := 10) hA le_rfl 1 (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
  have x4 := Arithmetic2.NSDef.of_abs_iff.1 x4 s ok
  have hw := Arithmetic2.NSDef.of_abs_iff.1 Arithmetic2.NSDef.zero_invPow_lam s ok
  have h6 := Arithmetic2.NSDef.of_abs_iff.1 (Arithmetic2.NSDef.mul_pow_le_lam 8 1 (Arithmetic2.NSDef.le204 (by norm_num))
    (Arithmetic2.NSDef.fn261 (by intro _ _; omega))) s ok
  obtain ⟨ht, x5, x6⟩ := Arithmetic2.NSDef.of_abs_iff.1 Arithmetic2.NSDef.aux494 s ok
  rw [pow_one] at h6
  have hlo : 0 ≤ lo (Arithmetic2.NSDef.invPow s) s.lam := by linarith [hw.divLe]
  have e : (toNNRealDefAddMul (Arithmetic2.NSDef.invPow s) s.lam : ℝ) = lo (Arithmetic2.NSDef.invPow s) s.lam := Real.coe_toNNReal _ hlo
  have tendstoAtTop : 1 ≤ s.J := by linarith
  obtain ⟨w, hw₀, -, x7⟩ := x4 U.y₁ U.y₂ _ _ _ _ U.isRatAddOne U.isRatAddOne2 (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  set c := toNNRealDefAddMul (Arithmetic2.NSDef.invPow s) s.lam
  have hz := hw₀.smul hA c
  set R := ⌈(c : ℝ) * (Arithmetic2.NSDef.fn284 s + 1 + (Arithmetic2.NSDef.fn284 s + 1) + 1) + 2⌉₊
  have round : ∀ v : Fin (fn122 (Arithmetic2.NSDef.fn284 s) + 2), ∃ u, A.RangeStepFinite u ∧ StepEqStepMulDiv u 1 R ∧
      d.D u ≤ fn71 v * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) ∧ dist u (fn71 v • c • w) ≤ 2 ∧ |u.average| ≤ 2 := by
    intro v
    have fn94 : (fn71 v : ℝ) ≤ 1 := by unfold fn71; split_ifs <;> norm_num
    obtain ⟨u, fin, fn130, hD, imp2, mean⟩ := (hz.smul hA (fn71 v)).aux26 hA one_pos
      (R' := R) (by
        refine le_trans ?_ (Nat.le_ceil _)
        have : 0 ≤ (c : ℝ) * (Arithmetic2.NSDef.fn284 s + 1 + (Arithmetic2.NSDef.fn284 s + 1) + 1) := by positivity
        nlinarith [(fn71 v).2])
    exact ⟨u, fin, fn130, hD, by simpa using imp2, by simpa using mean⟩
  choose u fin fn130 hD imp2 mean using round
  have h8 : ∀ v, (fn71 v • U.g v • c • w).average = 0 := fun v => by
    rw [RFiltration.smul_average_eq_mul, (smul_lawOn_eq_lawOn _ _).2, hz.mean, mul_zero]
  have h9 : ∀ v, dist (U.g v • u v) (fn71 v • U.g v • c • w) ≤ 2 := fun v => by
    rw [← smul_comm (U.g v) (fn71 v), _root_.dist_smul]
    exact imp2 v
  refine ⟨fun v => U.g v • c • w, fun v => U.g v • u v, R, nrm (c • w), ?_, fun v => ⟨(fin v).eqEq9 _,
    stepEq_one_iff_integralIn.1 ((stepSub_imp_stepSub_smul (U.g v)).2 (fn130 v)), by rw [(smul_lawOn_eq_lawOn _ _).2]; exact mean v, by rw [nrm, nrm, ← _root_.dist_smul (U.g v) (c • w) 0, smul_zero_eq_zero3], h9 v,
    (dist_average_le_dist_average (totalOf_sub_unit_eq2 A) _ (h8 v)).1.trans (h9 v)⟩, ?_, ?_⟩
  · have hc : (c : ℝ) ≤ s.lam := e ▸ hw.lo_le
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith
  · calc ∑ v, d.D (U.g v • u v) = ∑ v, d.D (u v) := Finset.sum_congr rfl fun v _ => d.eqEq_eq5 _ (fin v)
      _ ≤ ∑ v, (fn71 v : ℝ) * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) := Finset.sum_le_sum fun v _ => hD v
      _ = _ := by
        rw [← Finset.sum_mul, DefGlobalSystemDegreeFn8.sum_add_add_div, e, fn20]
        push_cast
        ring
  · have hti : lo (Arithmetic2.NSDef.invPow s) s.lam * s.lamInvPow 1 ≤ 1 := by
      rw [Sc.lamInvPow, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    refine ((U.eqGtAddOne2.eq_gt_and U.lift₂).eq_gt_and x7).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [pushforwardEq_smul_eq_smul_pushforwardEq]
    refine NSImpImp2.dist_smul2 (𝒮 p) hj ⟨zero_le_one, le_rfl⟩ U.loc3 U.loc4 (fun E E' hE x8 => ?_) _ (U.hat p v).1
      (U.hat p v).2
    rw [NSImpImp2.fn225, Struct63.smul_eq_smul43, Struct63.eq539, GlobalSystem.pushforwardEq_smul_eq_smul, MetricCone.dist_smul_eq_mul_dist, e]
    have h₄ := (dist_triangle _ _ _).trans (add_le_add h₃ (dist_dist2 _ _ ((𝒮 p).fn271 ((𝒮 p).T.addOne2 j 1 E))
      ((𝒮 p).fn271 ((𝒮 p).T.G j E'))))
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo, h₁ E hE, h₂ E' x8]

end Arithmetic2.E.Lifting
