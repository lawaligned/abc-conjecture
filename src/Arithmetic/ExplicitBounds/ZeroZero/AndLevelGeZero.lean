import Arithmetic.ExplicitBounds.ZeroZero.SqrtEqLevelGeZero
import Arithmetic.ExplicitBounds.ZeroZero.EqGtLevelZeroAnd
import Arithmetic.ExplicitBounds.NSGlobalSystemDegree.Lipschitz

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2
open Arithmetic2.G (Struct4 bool)

variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem sqrt_mul_le_mul {a b m c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 1 ≤ m)
    (hc : 2 * c ≤ 2 * m * a ^ 2 + m ^ 2 * b ^ 2) : √(2 * c) ≤ m * (2 * a + b) := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg m),
    mul_nonneg (sq_nonneg a) (sub_nonneg.2 hm)]

namespace MemPosZero
variable {R : FinsetCoordIdxFinset K dep τ} {q : Nat.Primes} {m : ℕ}

theorem andLevel_geZero (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (hg : MemPosZero R q m)
    (ω : ι → ℝ≥0) (hω : ∀ l, ω l = τ l ∨ ω l = 0) (hc : R.AlongPowGe q ω) :
    AndLevelDepZero K q (R.fn77 q m) R.fn116 ω (R.geZeroSmul q m ω) := by
  intro x hx
  have eq37 := (LevelDefImp.eqGt_level_zero_and h (Z' := R.fn116) 1 R.locAndCompAbsFalse (fun α => (absInl_dep_mem_sizes h _).2)
    (card_depBool_dep_le_pow_and_card h hs).2.2).2.1
  have h6 : ∀ β : Struct4 dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.Struct4.eq38 β) ≤ 1 := fun β =>
    ⟨zero_le_one, by rcases hω (G.Struct4.eq38 β) with e | e <;> simp [e, hs.leOne]⟩
  have h8 : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.mul_pow_le_pow3 (show 23 < 59 by norm_num)
    have := h.one_le_pow4 10
    have : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [h.le7]) (by norm_num)
    have : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    linarith
  have h9 : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.mul_pow_le_pow3 (show 10 < 59 by norm_num)
    omega
  have h10 := ((R.andLevelCompAbsFalse ω).aux434 h eq37 (hx.smul_mul2 h (K.Q ^ 13)) (by norm_num) le_rfl h8).1
  have hxx := (hx.aux434 h eq37 hx le_rfl le_rfl h9).2.2.1
  have x2 := sqrtEq_level_absTrue_dep_pow_ge_zero h hs ω hω
  have hwt := (sqrtEq_level_ge_zero h hs 1 0 _ h6).1
  simp only [Nat.cast_one, one_smul, one_mul] at hwt
  have tendstoAtTop := h.zero_lt24
  have isHomogeneousSubOne2 := h.one_le_lamDef
  have hL := h.zero_lt_divPow
  have hQl {i : ℕ} (hi : 0 < i) : 100 * K.lamDefEq ≤ (K.Q : ℝ) ^ i * K.lamDefEq := by
    have := h.mul_pow_le_pow2 hi
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have invPowDefDef (i : ℕ) : K.fn171 i ≤ K.lamDefEq :=
    (h.le256 (Nat.zero_le i)).trans_eq K.zero_eq_lamDef
  have h11 : ((K.Q ^ 13 : ℕ) : ℝ) * K.fn171 50 = K.fn171 37 := by
    rw [Nat.cast_pow]; exact h.pow_mul_eq rfl
  have h14 : K.divPowDef * ((K.Q : ℝ) ^ 2 * K.lamDefEq) = K.fn171 11 * K.J := by
    simp only [LevelDefImp.divPowDef, LevelDefImp.eq_lamDef_div_pow]; field_simp
  have h15 : 100 * K.fn171 11 ≤ K.fn171 10 := h.mul_le17 (by norm_num)
  have x3 := h.zero_lt27 11
  have ha : nrm x.average2 ≤ K.Q * K.lamDefEq := by
    linarith [(abs_le.1 hxx).2, invPowDefDef 50, pow_one (K.Q : ℝ) ▸ hQl one_pos]
  have hδ : dist (R.Θ ω).average2 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.average2) ≤ (K.Q : ℝ) ^ 2 * K.lamDefEq := by
    rw [← RFiltration.smul_average_eq_smul]
    refine (RFiltration.dist_average_le_dist_average (show CoreLib.totalOf (A.M.Sub Unit) = 1 from A.mass) _ _).trans ?_
    linarith [(abs_le.1 h10).2, invPowDefDef 60, invPowDefDef 37, hQl two_pos]
  have ht : nrm (R.Θ ω).average2 ≤ (K.Q : ℝ) ^ 13 * nrm x.average2 + (K.Q : ℝ) ^ 2 * K.lamDefEq := by
    have h₁ : nrm (R.Θ ω).average2 ≤ dist (R.Θ ω).average2 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.average2) +
        nrm (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.average2) := dist_triangle _ _ _
    rw [MetricCone.nrm_smul_eq_mul_nrm, NNReal.coe_natCast] at h₁
    push_cast at h₁ hδ
    linarith
  have h16 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have h17 : (m : ℝ) * Real.log (q : ℕ) ≤ K.divPowDef :=
    hg.hi.trans (sub_le_self _ h.field165.1)
  have h18 : (K.Q : ℝ) ^ 13 * K.divPowDef = K.J := h.pow_mul_divPow_eq
  have h19 : K.fn171 11 * K.J ≤ K.fn171 10 * K.J :=
    mul_le_mul_of_nonneg_right (by linarith) tendstoAtTop.le
  constructor
  ·
    have hd : dist (R.geZeroSmul q m ω) (R.fn77 q m) ≤ m * nrm (R.Θ ω).average2 := by
      unfold FinsetCoordIdxFinset.geZeroSmul FinsetCoordIdxFinset.fn77
      rw [MetricCone.smul_eq_smul]
      refine ((A.pl q).of_dist_le _ _).1.trans_eq ?_
      rw [← NSAverageEqAverage.average_eq_average6, dist_comm, MetricCone.dist_eq_nrm2, RFiltration.smul_average_eq_smul, MetricCone.nrm_smul_eq_mul_nrm,
        NNReal.coe_natCast]
    calc Real.log (q : ℕ) * dist (R.geZeroSmul q m ω) (R.fn77 q m)
        ≤ m * Real.log (q : ℕ) * nrm (R.Θ ω).average2 := by
          rw [mul_comm (m : ℝ), mul_assoc]; exact mul_le_mul_of_nonneg_left hd h16.le
      _ ≤ K.divPowDef * ((K.Q : ℝ) ^ 13 * nrm x.average2 + (K.Q : ℝ) ^ 2 * K.lamDefEq) :=
          mul_le_mul h17 ht (zero_le_nrm _) hL.le
      _ = K.J * nrm x.average2 + K.fn171 11 * K.J := by rw [mul_add, h14, ← h18]; ring
      _ ≤ K.J * (nrm x.average2 + K.fn171 10) := by linarith
  ·
    intro v
    have fn94 := zero_le_nrm v.average2
    unfold FinsetCoordIdxFinset.geZeroSmul FinsetCoordIdxFinset.fn77
    rw [MetricCone.smul_eq_smul]
    have g1 := NSGlobalSystemDegree.lipschitz2.fn201 A q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [RFiltration.smul_average_eq_smul, MetricCone.inner__smul_eq_mul_inner_2, NNReal.coe_natCast] at g1
    have g2 := NSGlobalSystemDegree.lipschitz2.fn223 A d q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0)
        R.andLevelCompInl.1.1
      (R.andLevelCompAbsFalse ω).1.1 R.andLevelCompInl.1.2.1 (R.andLevelCompAbsFalse ω).1.2.1 (h.one_le_pow4 24)
    push_cast at g2
    have hcol : A.along q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ (1 / (K.Q : ℝ) ^ 30) ^ 2 := by
      refine hc.trans (h.trace.2.trans_eq ?_)
      rw [div_pow, one_pow, ← pow_mul]
    push_cast at hcol
    have hcd : 2 * NSGlobalSystemDegree.fn223 q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m * (1 / (K.Q : ℝ) ^ 30) ^ 2 + m ^ 2 * (nrm (R.Θ ω).average2 / (K.Q : ℝ) ^ 12) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (add_le_add_right hcol
        ((m : ℝ) * nrm (R.Θ ω).average2 ^ 2 / (2 * (K.Q : ℝ) ^ 24))) (Nat.cast_nonneg (α := ℝ) m)
      have e : 2 * ((m : ℝ) * ((1 / (K.Q : ℝ) ^ 30) ^ 2 +
          m * nrm (R.Θ ω).average2 ^ 2 / (2 * (K.Q : ℝ) ^ 24))) =
          2 * m * (1 / (K.Q : ℝ) ^ 30) ^ 2 + m ^ 2 * (nrm (R.Θ ω).average2 / (K.Q : ℝ) ^ 12) ^ 2 := by
        field_simp
      linarith
    have x4 := zero_le_nrm (R.Θ ω).average2
    have hsq := sqrt_mul_le_mul (by positivity) (by positivity) hm1 hcd
    have hb : 2 * (1 / (K.Q : ℝ) ^ 30) + nrm (R.Θ ω).average2 / (K.Q : ℝ) ^ 12 ≤
        3 * ((K.Q : ℝ) ^ 2 * K.lamDefEq) := by
      have h20 : 1 / (K.Q : ℝ) ^ 30 ≤ 1 := (div_le_one (h.zero_lt_pow3 30)).2 (h.one_le_pow2 30)
      have h12 : nrm (R.Θ ω).average2 / (K.Q : ℝ) ^ 12 ≤ 2 * ((K.Q : ℝ) ^ 2 * K.lamDefEq) := by
        rw [div_le_iff₀ (h.zero_lt_pow3 12)]
        have := mul_le_mul_of_nonneg_left ha (h.zero_lt_pow3 13).le
        have := mul_le_mul_of_nonneg_right (h.pow_le_pow2 (show 2 ≤ 14 by norm_num))
          (show 0 ≤ K.lamDefEq by linarith)
        linarith
      linarith [hQl two_pos]
    have h22 :
        Real.log (q : ℕ) * (nrm v.average2 * √(2 * NSGlobalSystemDegree.fn223 q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0)
            • R.y₀))) ≤
          3 * (nrm v.average2 * (K.fn171 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg h16.le fn94)
      have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul h17 hb (by positivity) hL.le) fn94
      rw [← h14]
      linarith
    have hip := MetricCone.inner__sub_inner__le_nrm_mul_dist v.average2 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.average2) (R.Θ ω).average2
    rw [MetricCone.inner__smul_eq_mul_inner_2, NNReal.coe_natCast, dist_comm] at hip
    have h24 := mul_le_mul_of_nonneg_left hip hu0
    have hdist := (mul_le_mul h17 (mul_le_mul_of_nonneg_left hδ fn94) (mul_nonneg fn94 dist_nonneg)
      hL.le).trans_eq (show _ = nrm v.average2 * (K.fn171 11 * K.J) by rw [← h14]; ring)
    have hN : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 := by
      have e : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
        h.pow_mul_div_pow _ rfl
      have h₁ := mul_le_mul_of_nonneg_left hg.lo (h.zero_lt_pow3 13).le
      have h₂ := mul_le_mul_of_nonneg_left h17 (h.zero_lt_pow3 13).le
      rw [mul_sub] at h₁
      rw [abs_le]; constructor <;> linarith
    have hε : K.J / (K.Q : ℝ) ^ 47 * (K.Q * K.lamDefEq) ≤ K.fn171 11 * K.J := by
      calc _ = K.fn171 46 * K.J := by rw [LevelDefImp.eq_lamDef_div_pow]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (h.le256 (by norm_num)) tendstoAtTop.le
    have h25 : -(nrm v.average2 * (K.fn171 11 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * inner_ v.average2 x.average2 := by
      refine neg_le_of_abs_le ((abs_mul _ _).trans_le ?_)
      calc _ ≤ K.J / (K.Q : ℝ) ^ 47 * (nrm v.average2 * (K.Q * K.lamDefEq)) :=
            mul_le_mul hN ((MetricCone.abs_inner__abs_le_nrm_mul_nrm _ _).trans (mul_le_mul_of_nonneg_left ha fn94))
              (abs_nonneg _) (by positivity)
        _ = nrm v.average2 * (K.J / (K.Q : ℝ) ^ 47 * (K.Q * K.lamDefEq)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hε fn94
    have x5 := mul_le_mul_of_nonneg_left h15 (mul_nonneg fn94 tendstoAtTop.le)
    have x6 := mul_le_mul_of_nonneg_left g1 h16.le
    have x7 := mul_nonneg fn94 (mul_pos x3 tendstoAtTop).le
    push_cast at h24 hdist
    linarith

end MemPosZero

end ExplicitBounds2.ZeroZero2
