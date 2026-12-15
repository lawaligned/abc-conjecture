import Arithmetic.ExplicitBounds.ZeroZero.SqrtEqLevelGeZero
import Arithmetic.ExplicitBounds.ZeroZero.EqGtLevelZeroAnd
import Arithmetic.ExplicitBounds.NSGlobalSystemDegree.Lipschitz

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2
open Arithmetic2.G (Struct4 bool)

namespace PrimesFrameDep
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : PrimesFrameDep K dep τ)

theorem mul_sumTotal_boolDep_dep (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (N : ℕ)
    (s t : Struct4 dep → ℝ≥0) (y : A.M.F) (hN : 0 < N) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hy : K.AndLevelMul a.frame ((N : ℝ≥0) • G.wt dep s t) y (N * K.fn171 50) 10 (K.Q ^ 10)) :
    N * (K.sumTotalOfEq a.boolDepImp (G.wt dep s t) - 3 * K.fn171 9 * K.lamDefEq * K.J) ≤
      d.D y := by
  have h6 := a.mul2 N s t y hN hst hy
  have e3 : NSEqGtImp.EqGtImp K.level a.frame y (N * K.fn171 50) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    simpa using hy.eqGt_level_mul h
  have htop := a.top y _ (hy.1.andIntegral h le_rfl)
    (mul_nonneg N.cast_nonneg (h.zero_lt27 50).le) e3
  unfold NSGlobalSystemDegree.subLogMul at htop
  have x2 := (LevelDefImp.eqGt_level_zero_and (Z' := a.frame) h 1 a.locAnd (fun α => (a.size α).2)
    (card_depBool_dep_le_pow_and_card h hs).2.2).2.1
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.mul_pow_le_pow3 (show 10 < 59 by norm_num)
    omega
  have x3 := (abs_le.1 (hy.aux434 h x2 hy le_rfl le_rfl hc).2.2.1).2
  have hgd := (sqrtEq_level_ge_zero h hs N s t hst).1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have tendstoAtTop := h.zero_lt24
  have isHomogeneousSubOne2 := h.one_le_lamDef
  have hP : 0 ≤ (N : ℝ) * K.J * K.lamDefEq := by positivity
  have h8 : K.Q * K.fn171 10 = K.fn171 9 := h.mul_add_one_eq 9
  have h9 := h.pow_mul_eq (a := 11) (i := 39) (j := 50) rfl
  have h10 : K.fn171 50 ≤ K.lamDefEq := h.le256 (Nat.zero_le 50) |>.trans_eq
    K.zero_eq_lamDef
  have x4 := h.mul_le17 (show 9 < 10 by norm_num)
  have x5 := h.mul_le17 (show 9 < 39 by norm_num)
  have x6 := h.mul_le17 (show 9 < 40 by norm_num)
  have x7 := h.zero_lt27 10
  have h11 := h.zero_lt27 40
  have a1 : K.fn171 10 * K.J * nrm y.average2 ≤
      9 / 10 * K.fn171 9 * (N * K.J * K.lamDefEq) +
        K.fn171 10 * (N * K.J * K.lamDefEq) :=
    calc K.fn171 10 * K.J * nrm y.average2
        ≤ K.fn171 10 * K.J * (N * (9 / 10 * K.Q * K.lamDefEq) + N * K.lamDefEq) := by
          gcongr
          linarith [mul_le_mul_of_nonneg_left h10 (N.cast_nonneg (α := ℝ))]
      _ = 9 / 10 * (K.Q * K.fn171 10) * (N * K.J * K.lamDefEq) +
          K.fn171 10 * (N * K.J * K.lamDefEq) := by ring
      _ = _ := by rw [h8]
  have a2 : (K.Q : ℝ) ^ 11 * K.lamDefEq * K.J * (N * K.fn171 50) =
      K.fn171 39 * (N * K.J * K.lamDefEq) := by
    rw [← h9]; ring
  have a3 : K.fn171 40 * K.J ≤ K.fn171 40 * (N * K.J * K.lamDefEq) :=
    mul_le_mul_of_nonneg_left (by nlinarith [one_le_mul_of_one_le_of_one_le hN1 isHomogeneousSubOne2]) h11.le
  nlinarith [mul_le_mul_of_nonneg_right x4 hP, mul_le_mul_of_nonneg_right x5 hP,
    mul_le_mul_of_nonneg_right x6 hP, mul_nonneg (h.zero_lt27 9).le hP]

theorem le_and_le_add (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ)
    (w : bool dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ)
    (hx : K.AndLevelMul a.frame w x (K.fn171 60) 100 1) (hn : nrm x.average2 ≤ K.Q * K.lamDefEq)
    (hD : NSGlobalSystemDegree.subLogMul d a.q a.Λ x ≤ 2 * K.fn171 9 * K.lamDefEq * K.J) :
    ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.fn171 4 ∧
      -(K.fn171 4 * K.J) ≤ NSGlobalSystemDegree.def3 d a.q a.Λ (x.step l) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, x4, hComp⟩ :=
    NSEqGtImp.omegaImp4 fintypeImp39 oneLe15 NSEqGtExists.globalSystem107
  obtain ⟨x5, hL2, h9, x6⟩ := h.le_and_le_mul
  set L : ℕ := ⌈K.fn171 4⌉₊
  obtain ⟨hfin, x7, h10⟩ := hx.1
  obtain ⟨hrf, x8, x9, hrn, -, c, hc1, h11, h14⟩ :=
    NSGlobalSystemDegree.lipschitz2.globalSystem2 A d a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.fn269 hfin x7 h9
  set r := zero2.Pred41 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have hr : K.RangeStepAndIntegralIn 2 r :=
    ⟨hrf, x8.mono (by omega), by push_cast at h10 ⊢; linarith [h.zero_lt17]⟩
  have e3 : NSEqGtImp.EqGtImp K.level a.frame r (K.fn171 60) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    refine x4 K.level a.frame r _ _ _ _ _ _ (hComp K.level a.frame x _ _ _ _
      (zero2.struct_maxMin _ _) (zero2.lipschitzWith_one_maxMin _ _) (hx.eqGt_level_mul h)) le_rfl ?_ ?_
    · push_cast; linarith [h.zeroLtAnd.1]
    · push_cast; nlinarith [h.zero_le40, h.one_le_pow2 10]
  have htop := a.top r _ (hr.andIntegral h
    (le_trans (by norm_num) (h.le7.trans (Nat.le_self_pow (by norm_num) _))))
    (h.zero_lt27 60).le e3
  have tendstoAtTop := h.zero_lt24
  have isHomogeneousSubOne2 := h.one_le_lamDef
  have hP : 0 ≤ K.lamDefEq * K.J := by positivity
  have h8 : K.Q * K.fn171 10 = K.fn171 9 := h.mul_add_one_eq 9
  have h15 := h.pow_mul_eq (a := 11) (i := 49) (j := 60) rfl
  have h16 : K.fn171 4 * K.fn171 4 = K.fn171 8 * K.lamDefEq :=
    K.mul_eq_add_mul_lamDef 4 4
  have t1 : K.fn171 10 * K.J * nrm r.average2 ≤ K.fn171 9 * (K.lamDefEq * K.J) :=
    calc K.fn171 10 * K.J * nrm r.average2 ≤ K.fn171 10 * K.J * (K.Q * K.lamDefEq) := by
          gcongr
          · exact mul_nonneg (h.zero_lt27 10).le tendstoAtTop.le
          · exact hrn.trans hn
      _ = K.fn171 9 * (K.lamDefEq * K.J) := by rw [← h8]; ring
  have t2 : (K.Q : ℝ) ^ 11 * K.lamDefEq * K.J * K.fn171 60 =
      K.fn171 49 * (K.lamDefEq * K.J) := by
    rw [← h15]; ring
  have h17 : K.fn171 40 * K.J ≤ K.fn171 40 * (K.lamDefEq * K.J) := by
    nlinarith [mul_le_mul_of_nonneg_left isHomogeneousSubOne2 (mul_nonneg (h.zero_lt27 40).le tendstoAtTop.le)]
  have x10 := mul_le_mul_of_nonneg_right (h.mul_le17 (show 9 < 49 by norm_num)) hP
  have x11 := mul_le_mul_of_nonneg_right (h.mul_le17 (show 9 < 40 by norm_num)) hP
  have x12 := mul_le_mul_of_nonneg_right (h.mul_le17 (show 8 < 9 by norm_num)) hP
  refine ⟨c, ?_, ?_, ?_⟩
  · have : (⌊b⌋ : ℝ) + 1 ≤ c := by exact_mod_cast hc1
    linarith [Int.lt_floor_add_one b]
  · have : (c : ℝ) ≤ ⌊b⌋ + L := by exact_mod_cast h11
    linarith [Int.floor_le b]
  · by_contra hlt
    push Not at hlt
    have h18 : (0 : ℝ) < L := by exact_mod_cast h9
    have h1 : (L : ℝ) * NSGlobalSystemDegree.def3 d a.q a.Λ (x.step c) ≤ -(K.fn171 8 * (K.lamDefEq
        * K.J)) :=
      calc (L : ℝ) * NSGlobalSystemDegree.def3 d a.q a.Λ (x.step c) ≤ L * -(K.fn171 4 * K.J) :=
          by gcongr
        _ ≤ K.fn171 4 * -(K.fn171 4 * K.J) :=
          mul_le_mul_of_nonpos_right x5 (by nlinarith [h.zero_lt27 4])
        _ = -(K.fn171 4 * K.fn171 4 * K.J) := by ring
        _ = _ := by rw [h16]; ring
    unfold NSGlobalSystemDegree.subLogMul at htop hD h14
    linarith [mul_pos (h.zero_lt27 9) (mul_pos h.zero_lt_lamDef tendstoAtTop)]

private theorem eq103 (h : K.LeZeroLevelDefDef) (hs : ZeroLtDep K dep τ) (s t : Struct4 dep → ℝ≥0) :
    ∃ y : A.M.F, A.RangeStepFinite y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.IntegralInAndLe y ∧
      K.AndLevelMul a.frame (G.wt dep s t) y (K.fn171 60) 100 1 ∧
      d.D y ≤ K.sumTotalOfEq a.boolDepImp (G.wt dep s t) + K.fn171 60 * K.lamDefEq * K.J ∧
      nrm y.average2 ≤ K.Q * K.lamDefEq ∧
      NSGlobalSystemDegree.subLogMul d a.q a.Λ y ≤ 2 * K.fn171 9 * K.lamDefEq * K.J) := by
  have hK := h.leZero3
  by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
  swap
  · exact ⟨0, (LevelDefImp.rangeStep_zero hK).1, fun h' => absurd h' hst⟩
  have hw := sqrtEq_level_ge_zero hK hs 1 s t hst
  have x4 : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have := hK.mul_pow_le_pow2 (show 1 < 28 by norm_num)
    rw [pow_one] at this
    linarith [hw.2, hK.zero_lt26]
  have hcard := (card_depBool_dep_le_pow_and_card hK hs).2.2
  obtain ⟨y, x5, hy, hD⟩ := h.fintypeDecidable3 a.frame a.boolDepImp (G.wt dep s t)
    (fun α => ⟨(a.size α).1, fintypeImp39.2.1 a.frame a.boolDepImp 0 a.locAnd α⟩) hcard x4
  have x2 := (LevelDefImp.eqGt_level_zero_and (Z' := a.frame) hK 1 a.locAnd (fun α => (a.size α).2)
    hcard).2.1
  have hc : 1 + 1 ≤ K.Q ^ 59 := by
    have := hK.mul_pow_le_pow3 (show 0 < 59 by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have x3 := (abs_le.1 (hy.aux434 hK x2 hy (by norm_num) (by norm_num) hc).2.2.1).2
  have hgd : NSEqGtExists.sqrtEqGt K.level (G.wt dep s t) 0 ≤ 9 / 10 * K.Q * K.lamDefEq :=
      by simpa using hw.1
  have hy' : K.AndLevelMul a.frame (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.fn171 50) 10
      (K.Q ^ 10) := by
    simpa using hy.mono hK (hK.le256 (show 50 ≤ 60 by norm_num)) (by norm_num)
      (hK.one_le_pow4 10)
  have h6 := a.mul2 1 s t y one_pos hst hy'
  simp only [Nat.cast_one, one_mul] at h6
  have h9 : K.fn171 60 ≤ K.lamDefEq :=
    (hK.le256 (Nat.zero_le 60)).trans_eq K.zero_eq_lamDef
  have h10 : K.fn171 60 * K.lamDefEq * K.J ≤ K.fn171 9 * K.lamDefEq * K.J := by
    gcongr
    · exact hK.zero_lt24.le
    · exact hK.zero_lt_lamDef.le
    · exact hK.le256 (by norm_num)
  refine ⟨y, hy.1.1, fun _ => ⟨x5, hy, hD, ?_, ?_⟩⟩
  · nlinarith [hK.le197, hK.zero_lt_lamDef]
  · unfold NSGlobalSystemDegree.subLogMul
    linarith

theorem nonempty_repStruct (h : K.LeZeroLevelDefDef) (hs : ZeroLtDep K dep τ) : Nonempty a.RepStructDep := by
  choose x hxf hxr using a.eq103 h hs
  have hl : ∀ s t (b : ℝ), ∃ l : ℤ, b * K.sqrtDefEq ≤ l ∧
      l ≤ b * K.sqrtDefEq + 2 * K.fn171 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.fn171 4 * K.J) ≤ NSGlobalSystemDegree.def3 d a.q a.Λ ((x s
          t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hy, -, hn, hD⟩ := hxr s t hst
      obtain ⟨l, hl⟩ := a.le_and_le_add h.leZero3 hs _ _ (b * K.sqrtDefEq) hy hn hD
      exact ⟨l, hl.1, hl.2.1, fun _ => hl.2.2⟩
    · refine ⟨⌈b * K.sqrtDefEq⌉, Int.le_ceil _, ?_, fun h' => absurd h' hst⟩
      linarith [Int.ceil_lt_add_one (b * K.sqrtDefEq),
        h.leZero3.one_le25 (show 4 ≤ 60 by norm_num)]
  choose level x4 x5 x6 using hl
  exact ⟨⟨x, level, hxf, hxr, fun s t b => ⟨x4 s t b, x5 s t b⟩, x6⟩⟩

end PrimesFrameDep

end ExplicitBounds2.ZeroZero2
