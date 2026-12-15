import Arithmetic.ExplicitBounds.ZeroZero.SqrtEqLevelGeZero
import Arithmetic.ExplicitBounds.ZeroZero.PredEqGtDepPow
import Arithmetic.ExplicitBounds.ZeroZero.EqGtLevelZeroAnd
import Arithmetic.ExplicitBounds.NSGlobalSystemDegree.Lipschitz

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone

variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem dist_ge_zero_smul_ge_zero_smul (q : Nat.Primes) (m : ℕ) (y y' : A.M.F) :
    dist ((A.pl q).eq55 ((m : ℝ≥0) • y)) ((A.pl q).eq55 ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.pl q).of_dist_le _ _).1.trans ?_
  rw [RFiltration.smul_average_eq_smul, RFiltration.smul_average_eq_smul, MetricCone.dist_smul_eq_mul_dist, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (RFiltration.dist_average_le_dist_average (A.pl q).totalOf_eq_one y y') (Nat.cast_nonneg m)

private theorem dist_smul_ge_zero (q : Nat.Primes) (g : RenamingGroup) (m : ℕ) (y : A.M.F) :
    dist (g • (A.pl q).eq55 ((m : ℝ≥0) • y)) ((A.pl q).eq55 ((m : ℝ≥0) • y)) ≤
      m * dist (g • y) y := by
  rw [← (A.smul_eq_smul39 q g _ y ((A.pl q).eq55 y)).1, A.toFieldSystem.eqEq_smul_eq_smul]
  exact dist_ge_zero_smul_ge_zero_smul q m (g • y) y

private theorem mul_log_mul_le {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have h6 : Real.log (2 * R) ≤ 2 * R :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := by gcongr
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

omit [Fintype ι] [DecidableEq ι] in
private theorem one_add_one_le_pow (h : K.LeZeroLt) : 1 + 1 ≤ K.Q ^ 59 := by
  have := h.mul_pow_le_pow3 (i := 0) (j := 59) (by norm_num)
  rw [pow_zero] at this
  omega

namespace MemPosZero
variable {R : FinsetCoordIdxFinset K dep τ} {q : Nat.Primes} {m : ℕ}

theorem eqGt29 (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (hg : MemPosZero R q m) :
    R.EqGtDepPow q m := by
  have hloc : ∀ α, Loc (R.Z α) := R.locAnd.1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have x2 := (K.eqGt_level_zero_and h (Z' := R.Z) 1 R.locAnd (fun α => (absInl_dep_mem_sizes h α).2)
    (card_depBool_dep_le_pow_and_card h hs).1).2.1
  have hc := one_add_one_le_pow h
  have hy := (LevelDefImp.AndLevelMul.aux434 h x2 R.andLevelAbsInlDep R.integralInAndAndLevel.2 (by norm_num) (by norm_num)
    hc).1
  have hd : dist ((A.pl q).eq55 ((m : ℝ≥0) • R.yp)) (R.fn77 q m) ≤
      m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lamDefEq + (K.fn171 60 + K.fn171 60 + 1)) := by
    refine (dist_ge_zero_smul_ge_zero_smul q m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left ?_ hm)
    rw [dist_comm]
    linarith [(abs_le.1 hy).2, sqrtEq_level_absInl_dep h hs]
  have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
    rw [h.pow_mul_div_pow K.π (a := 15) (i := 5) (j := 20) rfl]
    have := h.mul_pow_le_pow2 (i := 0) (j := 5) (by norm_num)
    rw [pow_zero] at this
    exact div_le_div_of_nonneg_left h.zeroLtAnd.1.le (by norm_num) (by linarith)
  have e1 : (K.Q : ℝ) ^ 15 * (m * K.fn171 59) = m * K.fn171 44 := by
    rw [mul_left_comm, h.pow_mul_eq (a := 15) (i := 44) rfl]
  have x3 := h.mul_pow_le_pow2 (i := 0) (j := 2) (by norm_num)
  have h6 := h.le256 (i := 0) (j := 44) (by norm_num)
  have h8 := h.le256 (i := 0) (j := 60) (by norm_num)
  rw [K.zero_eq_lamDef] at h6 h8
  have hunit : K.fn171 44 +
      2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lamDefEq + (K.fn171 60 + K.fn171 60 + 1)) ≤
      2 * (K.Q : ℝ) ^ 2 * K.lamDefEq := by
    nlinarith [h.one_le_lamDef]
  refine ((pred_eqGt_dep_pow h hs hloc (div_nonneg h.zeroLtAnd.1.le (h.zero_lt_pow3 20).le)
    (mul_nonneg hm (h.zero_lt27 59).le) hg.step).aux4 (R.fn77 q m)).mono hp ?_
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left hunit hm]

theorem dist_smul_le_mul2 (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ)
    (hg : MemPosZero R q m) (g : RenamingGroup) (hoff : Pred48 (permuteDefUpdateEq g (R.Z ∘ Sum.inl)) (R.Z ∘
        Sum.inl) K.π) :
    dist (g • R.fn77 q m) (R.fn77 q m) ≤ m * (3 * K.fn171 60) := by
  have l2 : LocAndISupMapEqEq (R.Z ∘ Sum.inl) (absInlEq20 K dep ∘ Sum.inl) 0 :=
    fintypeImp39.1 R.Z (absInlEq20 K dep) 0 R.locAnd ⟨Sum.inl, Sum.inl_injective⟩
  have x2 := (K.eqGt_level_zero_and h (Z' := R.Z ∘ Sum.inl) 1 l2 (fun α => (absInl_dep_mem_sizes h _).2)
    (card_depBool_dep_le_pow_and_card h hs).2.1).2.1
  have hc := one_add_one_le_pow h
  have x3 := (R.andLevelCompInl.smul h g fun α => R.locAnd.1 (Sum.inl α)).andLevel2 h (i := 99) hoff
  have hy := (LevelDefImp.AndLevelMul.aux434 h x2 x3 R.andLevelCompInl (by norm_num) (by norm_num) hc)
  have : dist (g • R.y₀) R.y₀ ≤ 3 * K.fn171 60 := by
    linarith [(abs_le.1 hy.1).2, hy.2.2.2.2, h.one_le25 (i := 60) le_rfl]
  exact (dist_smul_ge_zero q g m R.y₀).trans (mul_le_mul_of_nonneg_left this m.cast_nonneg)

theorem logMul (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (hg : MemPosZero R q m) :
    LogMulDist K q (R.fn77 q m) := by
  have x2 := (K.eqGt_level_zero_and h (Z' := R.Z) 1 R.locAnd (fun α => (absInl_dep_mem_sizes h α).2)
    (card_depBool_dep_le_pow_and_card h hs).1).2.1
  have hc := one_add_one_le_pow h
  have hy := (LevelDefImp.AndLevelMul.aux434 h x2 R.andLevelAbsInlDep R.andLevelAbsInlDep (by norm_num) (by norm_num)
    hc).2.2.1
  have hN : 0 ≤ nrm R.y₀.average2 := by
    rw [← Place2.dist_eq_nrm_average (A.pl q)]
    exact dist_nonneg
  have hlu : m * Real.log (q : ℕ) ≤ K.divPowDef := by linarith [hg.hi, h.field165.1]
  have h6 : K.fn171 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lamDefEq / 2 * K.J := by
    have h1 := h.le256 (i := 0) (j := 73) (by norm_num)
    have h2 := h.mul_pow_le_pow2 (i := 0) (j := 8) (by norm_num)
    rw [K.zero_eq_lamDef, pow_zero] at *
    exact mul_le_mul_of_nonneg_right (by nlinarith [h.zero_lt_lamDef]) h.zero_lt24.le
  unfold LogMulDist FinsetCoordIdxFinset.fn77
  rw [Place2.dist_eq_nrm_average, RFiltration.smul_average_eq_smul, nrm_smul_eq_mul_nrm, NNReal.coe_natCast]
  calc Real.log (q : ℕ) * (m * nrm R.y₀.average2) = (m * Real.log (q : ℕ)) * nrm R.y₀.average2 := by ring
    _ ≤ K.divPowDef * (NSEqGtExists.sqrtEqGt K.level (absInlEqGtDep K dep τ) 0 + K.fn171                                60) :=
        by
        gcongr
        · exact h.zero_lt_divPow.le
        · linarith [(abs_le.1 hy).2]
    _ = K.divPowDef * NSEqGtExists.sqrtEqGt K.level (absInlEqGtDep K dep τ) 0 + K.fn171                                 73 *
        K.J := by
        rw [mul_add, K.divPow_mul_eq_add]
    _ ≤ (K.Q : ℝ) ^ 8 * K.lamDefEq * K.J := by
        linarith [divPow_mul_sqrtEq_level h hs]

theorem fn75 (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (hg : MemPosZero R q m) :
    NSEqGtImp.Imp3 K.level R.I (fun y => -NSGlobalSystemDegree.subLogMul d q (R.fn77 q m) y)
      ((K.Q : ℝ) ^ 8 * K.lamDefEq * K.J) (K.fn171 60 * K.J) (K.J / (K.Q : ℝ) ^ 60) := by
  have hvol : (A.pl q).fn269 (R.fn77 q m) = 0 := ((A.pl q).of_dist_le _ 0).2.1
  refine ⟨fun y z hy hz => ?_, fun g y hg' hy => ?_, fun y hy => ?_⟩
  · have := (NSGlobalSystemDegree.lipschitz2.aux14 A d q (R.fn77 q m) hvol).2 K.level.field105 y z
      K.level.field9 K.level.structField.box
      K.level.oneLeField hy.1 hz.1 hy.2.1 hz.2.1
    have := mul_log_mul_le K.level.structField.nonneg K.level.oneLeField
    linarith [h.mul_mul_add]
  · obtain ⟨I', hdisj, x3⟩ := hg'
    have p3 : Pred48 (permuteDefUpdateEq g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π := by
      rw [show permuteDefUpdateEq g (R.Z ∘ Sum.inl) = R.Z ∘ Sum.inl from
        funext fun x => ModP.Renaming.permute_eq4 x3 hdisj.symm (R.dependsOnInlSet x)]
      exact (show Pred48 (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) 0 by simp [Pred48, ModP.prOf]).trans
        h.zeroLtAnd.1.le
    have hd := hg.dist_smul_le_mul2 h hs g p3
    have e1 := (NSGlobalSystemDegree.lipschitz2.field115 A d q g (g⁻¹ • R.fn77 q m)).2.2.1 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (NSGlobalSystemDegree.lipschitz2.lipschitz A d q (g⁻¹ • R.fn77 q m) (R.fn77 q m)
      ((A.smul_eq_smul_eq q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.fn77 q m) (R.fn77 q m) =
        dist (g • R.fn77 q m) (R.fn77 q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have hn : 0 ≤ nrm y.average2 := dist_nonneg
    have h6 : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have := h.mul_pow_le_pow2 (i := 0) (j := 13) (by norm_num)
      have := h.pow_mul_divPow_eq
      nlinarith [hg.hi, h.field165.1, h.zero_lt_divPow]
    have l2 : Real.log ((q : ℕ) : ℝ) * (nrm y.average2 * dist (g⁻¹ • R.fn77 q m) (R.fn77 q m))
        ≤ K.fn171 60 * K.J * nrm y.average2 := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (nrm y.average2 * dist (g • R.fn77 q m) (R.fn77 q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (nrm y.average2 * (m * (3 * K.fn171 60))) := by gcongr
        _ = K.fn171 60 * nrm y.average2 * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.fn171 60 * nrm y.average2 * K.J := by
          gcongr
          exact mul_nonneg (h.zero_lt27 60).le hn
        _ = K.fn171 60 * K.J * nrm y.average2 := by ring
    change -NSGlobalSystemDegree.subLogMul d q (R.fn77 q m) y - K.fn171 60 * K.J * nrm y.average2 ≤
      -NSGlobalSystemDegree.subLogMul d q (R.fn77 q m) (A.toFieldSystem.eqEq9 g y)
    rw [e1]
    linarith [(abs_le.1 e2).2]
  · calc -NSGlobalSystemDegree.subLogMul d q (R.fn77 q m) y
        ≤ Real.log ((q : ℕ) : ℝ) * dist (R.fn77 q m) PosPath.o * nrm y.average2 :=
          (NSGlobalSystemDegree.lipschitz2.lipschitz A d q _ _ hvol hvol).2.2.2.1 y hy.1
      _ ≤ (K.Q : ℝ) ^ 8 * K.lamDefEq * K.J * nrm y.average2 :=
          mul_le_mul_of_nonneg_right (hg.logMul h hs) dist_nonneg

end MemPosZero

end ExplicitBounds2.ZeroZero2
