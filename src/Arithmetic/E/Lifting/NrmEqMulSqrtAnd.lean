import Arithmetic.E.Lifting.Lifts
import Arithmetic.CoreLib.ModP.AverageEqZero

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.Lifting
open CoreLib CoreLib.ModP MetricCone

private theorem injective_fin_eq_gt {p : ℕ} (K : Type*) [Ring K] [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ) + 1 : ℤ) : K) := fun v w h => by
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, add_left_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

private theorem dist_field_le_mul {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x y : X) : dist (field6 α x y) x ≤ α * dist y x := by
  have one : (1 - α).toNNReal + α.toNNReal = 1 := by
    rw [← Real.toNNReal_add (by linarith [hα.2]) hα.1, sub_add_cancel, Real.toNNReal_one]
  calc dist (field6 α x y) x
        = dist ((1 - α).toNNReal • x ⊞₂ α.toNNReal • y) ((1 - α).toNNReal • x ⊞₂ α.toNNReal • x) := by
        rw [smul_eq_add_smul5, one, one_smul, field6]
    _ ≤ dist ((1 - α).toNNReal • x) ((1 - α).toNNReal • x) + dist (α.toNNReal • y) (α.toNNReal • x) :=
        dist_dist2 _ _ _ _
    _ = α * dist y x := by rw [dist_self, zero_add, MetricCone.dist_smul_eq_mul_dist, Real.coe_toNNReal _ hα.1]

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {n j : ℕ} {t l η : ℝ} (T : TowerConstants2 W n l η) (hj : j < n)
  {E₁ E₂ : Omega → ZMod (p ^ n)} (hE : IsUniform (paired E₁ E₂))
include hj hE

private theorem nrm_eq_mulSqrt_and (hl : 0 ≤ lo η l) (σ : ℤ) :
    nrm (fn215 T j E₁ E₂ σ) = mulSqrtMulAddOne η l j ∧ (fn215 T j E₁ E₂ σ).average = 0 := by
  have hL := NSImpImp2.isUniform_paired_addMul hE σ
  have h₂ := (isUniform_paired_iff_isUniform.1 hE).2.1
  have sq := EqEq.nrm_eq_add_pow (T.eqvIs3 (j + 1) hj) (T.eqvIs3 j hj.le).eqv hE σ
  rw [(T.leIsUniformImpNrmPow (j + 1) hj E₁ (isUniform_paired_iff_isUniform.1 hE).1).1, (T.leIsUniformImpNrmPow j hj.le E₂ h₂).1] at sq
  have hsq : nrm (T.G (j + 1) (addMul E₁ E₂ σ) ⊞₂ T.G j E₂) = √((2 * j + 1) * logRatio η) := by
    rw [show (2 * j + 1) * logRatio η = ((j + 1 : ℕ) : ℝ) * logRatio η + j * logRatio η by push_cast; ring, ← sq,
      Real.sqrt_sq (zero_le_nrm _)]
  have h9 : fn215 T j E₁ E₂ σ = toNNRealDefAddMul η l • (T.G (j + 1) (addMul E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [fn215, NSImpImp2.fn225, NSImpImp2.addOne_one_eq_add]
  refine ⟨by rw [h9, nrm_smul_eq_mul_nrm, toNNRealDefAddMul, Real.coe_toNNReal _ hl, hsq, mulSqrtMulAddOne], ?_⟩
  rw [h9, RFiltration.smul_average_eq_mul, RFiltration.average_eq_average_add_average, average_eq_zero ((T.eqvIs3 (j + 1) hj).inPolar _ hL),
    average_eq_zero ((T.eqvIs3 j hj.le).inPolar _ h₂), add_zero, mul_zero]

private theorem aux490 (le_mul_pow_mul_and : Holds p n t η l) : NrmEqAnd W t η l (mulSqrtMulAddOne η l j) (fn215 T j E₁ E₂) := by
  have hw := NSImpImp2.window le_mul_pow_mul_and.par.zeroLt6 le_mul_pow_mul_and.par.ltOneDiv (by linarith [le_mul_pow_mul_and.par.field51])
  have h9 : 0 < lo η l := by linarith [hw.divLe, le_mul_pow_mul_and.par.field51]
  have t1 : 1 ≤ t := by linarith [le_mul_pow_mul_and.le24]
  have addOneMulAddField : (3 : ℝ) ≤ l := by
    have : t ≤ t ^ 20 := le_self_pow₀ t1 (by norm_num)
    linarith [le_mul_pow_mul_and.pow, le_mul_pow_mul_and.le24]
  have h10 : 3 ≤ ⌈l⌉₊ := by
    have : (3 : ℝ) ≤ ⌈l⌉₊ := addOneMulAddField.trans (Nat.le_ceil l)
    exact_mod_cast this
  have imp4 : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [le_mul_pow_mul_and.par.lp, le_mul_pow_mul_and.par.field51])
  have h11 : (0 : ℝ) < ⌈l⌉₊ := by positivity
  intro σ
  obtain ⟨h6, h8⟩ := nrm_eq_mulSqrt_and T hj hE h9.le σ
  refine ⟨h6, h8, fun g hg => ?_⟩
  have hα : 2 * Real.exp (logRatio η) / ⌈l⌉₊ ≤ 1 := by
    rw [div_le_one h11]
    have : (3 : ℝ) ≤ ⌈l⌉₊ := by exact_mod_cast h10
    linarith [hw.expLogRatioLe, hw.small]
  obtain ⟨norm, imp2⟩ := T.field107 j hj ⌈l⌉₊ (fun v => ((v : ℕ) : ℤ) + 1) σ 1 E₁ E₂ h10
    (injective_fin_eq_gt (ZMod p) imp4) hα le_rfl hE
  have h₁ : ∀ v : Fin ⌈l⌉₊, (⌈l⌉₊ * nrm (fn215 T j E₁ E₂ (((v : ℕ) : ℤ) + 1))) ^ 2 - nrm g ^ 2 ≤
      2 * ⌈l⌉₊ * lo η l * (upperEnd η l - lo η l) := by
    subst hg
    exact norm
  have h₂ : dist (((⌈l⌉₊ : ℝ≥0) * toNNRealDefAddMul η l)⁻¹ • g)
      (T.addOne2 j (1 - 1 / ⌈l⌉₊) (addMul E₁ E₂ σ) ⊞₂ T.addOne2 j (1 / ⌈l⌉₊) E₂) ≤ η * √(2 * logRatio η) / ⌈l⌉₊ := by
    subst hg
    exact imp2
  refine ⟨?_, ?_⟩
  · have := h₁ ⟨0, by omega⟩
    rw [(nrm_eq_mulSqrt_and T hj hE h9.le _).1] at this
    rw [mulUpperEndSub]
    linarith
  have hL := NSImpImp2.isUniform_paired_addMul hE σ
  have x2 := (isUniform_paired_iff_isUniform.1 hE).2.1
  have h14 : (1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one h11).2 (by exact_mod_cast (show 1 ≤ ⌈l⌉₊ by omega))⟩
  have h15 : (1 - 1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [h14.2], by linarith [h14.1]⟩
  have d₁ : dist (T.addOne2 j (1 - 1 / ⌈l⌉₊) (addMul E₁ E₂ σ)) (T.addOne2 j 1 (addMul E₁ E₂ σ)) = 1 / ⌈l⌉₊ * √(logRatio η) := by
    rw [NSImpImp2.addOne_one_eq_add, NSImpImp2.dist_addOne_add_one T hj h15 hL, sub_sub_cancel]
  have step : dist (T.G (j + 1) E₂) (T.G j E₂) = √(logRatio η) := by
    have := NSImpImp2.dist_addOne_add_one T hj (α := 0) ⟨le_rfl, zero_le_one⟩ x2
    rwa [show T.addOne2 j 0 E₂ = T.G j E₂ by simp [TowerConstants2.addOne2, field6], sub_zero, one_mul, dist_comm] at this
  have d₂ : dist (T.addOne2 j (1 / ⌈l⌉₊) E₂) (T.G j E₂) ≤ 1 / ⌈l⌉₊ * √(logRatio η) :=
    (dist_field_le_mul h14 _ _).trans_eq (by rw [step])
  set c : ℝ≥0 := (⌈l⌉₊ : ℝ≥0) * toNNRealDefAddMul η l with hc
  have eq_sub_sum_mem : (c : ℝ) = ⌈l⌉₊ * lo η l := by rw [hc, NNReal.coe_mul, toNNRealDefAddMul, Real.coe_toNNReal _ h9.le]; rfl
  have c0 : c ≠ 0 := by
    intro h
    have := congrArg NNReal.toReal h
    rw [eq_sub_sum_mem, NNReal.coe_zero] at this
    exact (mul_pos h11 h9).ne' this
  have hq : (⌈l⌉₊ : ℝ≥0) • fn215 T j E₁ E₂ σ = c • (T.addOne2 j 1 (addMul E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [fn215, NSImpImp2.fn225, smul_smul]
  have field35 : dist (c⁻¹ • g) (T.addOne2 j 1 (addMul E₁ E₂ σ) ⊞₂ T.G j E₂) ≤
      η * √(2 * logRatio η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(logRatio η) + 1 / ⌈l⌉₊ * √(logRatio η)) :=
    (dist_triangle _ _ _).trans (add_le_add h₂ ((dist_dist2 _ _ _ _).trans (add_le_add d₁.le d₂)))
  have absTrueInl : √(logRatio η) ≤ t⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ t)), ← le_mul_pow_mul_and.width]
    exact Real.sqrt_le_sqrt hw.logRatio_le
  have h16 : 0 ≤ √(logRatio η) := Real.sqrt_nonneg _
  have r2 : √(2 * logRatio η) = √2 * √(logRatio η) := Real.sqrt_mul (by norm_num) _
  have s2 : √2 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ηs : η * √2 ≤ 1 := by nlinarith [hw.small, hw.pos, Real.sqrt_nonneg 2]
  calc dist g ((⌈l⌉₊ : ℝ≥0) • fn215 T j E₁ E₂ σ)
        = dist (c • (c⁻¹ • g)) (c • (T.addOne2 j 1 (addMul E₁ E₂ σ) ⊞₂ T.G j E₂)) := by
        rw [hq, smul_smul, mul_inv_cancel₀ c0, one_smul]
    _ = c * dist (c⁻¹ • g) (T.addOne2 j 1 (addMul E₁ E₂ σ) ⊞₂ T.G j E₂) := MetricCone.dist_smul_eq_mul_dist _ _ _
    _ ≤ ⌈l⌉₊ * lo η l * (η * √(2 * logRatio η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(logRatio η) + 1 / ⌈l⌉₊ * √(logRatio η))) := by
        rw [← eq_sub_sum_mem]
        exact mul_le_mul_of_nonneg_left field35 c.coe_nonneg
    _ = lo η l * ((η * √2 + 2) * √(logRatio η)) := by
        rw [r2]
        field_simp
        ring
    _ ≤ l * (3 * t⁻¹) := by
        refine mul_le_mul hw.lo_le ?_ (mul_nonneg (by nlinarith [Real.sqrt_nonneg 2, hw.pos]) h16)
          (by linarith [le_mul_pow_mul_and.par.field51])
        nlinarith
    _ = 3 * l / t := by ring
end Tower

theorem fn107 : FactPrimeNeZero31 := by
  intro p _ _ field54 n j t η l S E₁ E₂ le_mul_pow_mul_and hj hE
  have eq37 := aux490 S.T hj hE le_mul_pow_mul_and
  refine ⟨eq37, fun σ => ?_⟩
  obtain ⟨h6, h8, aux46⟩ := eq37 σ
  refine ⟨by rw [(S.average_eq_average_and _).2, h6], by rw [(S.average_eq_average_and _).1, h8], fun g hg => ?_⟩
  have imp4 : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [le_mul_pow_mul_and.par.lp, le_mul_pow_mul_and.par.field51])
  obtain ⟨le24, imp2⟩ := aux46 _ rfl
  rw [hg, ← S.eqGt_eq_eqGt_eq (injective_fin_eq_gt _ imp4), (S.average_eq_average_and _).2, ← S.smul_eq_smul43, S.dist_eq_dist9]
  exact ⟨le24, imp2⟩

end Arithmetic2.E.Lifting
