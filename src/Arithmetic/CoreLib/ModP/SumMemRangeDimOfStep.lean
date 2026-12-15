module

public import Arithmetic.CoreLib.ProjLine.StepEqTheoremPred
public import Arithmetic.CoreLib.ModP.DefFieldMatrix
public import Arithmetic.CoreLib.ProjLine.PowCoeffTheorem

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP.NSMapEndLe
open ProjLine FinSystem MetricCone
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem le29 {c : ℕ → ℕ → ℝ} (hc : ∀ s d, 0 ≤ c s d) {T s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ T)
    {S : ℝ} (hS : ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range (t + 1), c s (t + 1 - s) ≤ S) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) ≤ S := by
  by_contra hcon
  push Not at hcon
  have ne : (Finset.range W).Nonempty := Finset.nonempty_range_iff.2 hW.ne'
  have h₁ : ∑ _a ∈ Finset.range W, ∑ _u ∈ Finset.range W, S <
      ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) :=
    Finset.sum_lt_sum_of_nonempty ne fun a ha => Finset.sum_lt_sum_of_nonempty ne fun u hu =>
      hcon a (Finset.mem_range.1 ha) u (Finset.mem_range.1 hu)
  have h₂ : ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, c (s₀ + a) (u + 1) ≤ S := by
    refine le_trans ?_ hS
    simp only [Finset.range_eq_Ico]
    rw [← Finset.sum_Ico_Ico_comm]
    calc ∑ a ∈ Finset.Ico 0 W, ∑ u ∈ Finset.Ico 0 W, c (s₀ + a) (u + 1)
        = ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ u ∈ Finset.range W, c s (u + 1) := by
          rw [← Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      _ ≤ ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ t ∈ Finset.Ico s T, c s (t + 1 - s) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs := Finset.mem_Ico.1 hs
          rw [Finset.sum_Ico_eq_sum_range]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega : W ≤ T - s))
            fun u _ _ => hc _ _).trans_eq (Finset.sum_congr rfl fun u _ => ?_)
          rw [show s + u + 1 - s = u + 1 by omega]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) (by omega))
          fun s _ _ => Finset.sum_nonneg fun t _ => hc _ _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h₁
  nlinarith [sq_nonneg (W : ℝ)]

structure Pred8 (M : FinSystem.{0} K) where
  x₀ : M.F
  x' : M.F
  x₁ : M.F
  R : ℕ
  integralIn3 : IntegralIn x₀ R
  integralIn2 : IntegralIn x' R
  integralIn : IntegralIn x₁ R
  compl : ∀ m : ℤ, IsCompl (x₀.step m) (x'.step (1 - m))

namespace Pred8
variable (T : Pred8 M)

def fn6 (K : Type) [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem det2 (v : Fin 3) : (fn6 K v).det ≠ 0 := by fin_cases v <;> simp [fn6, Matrix.det_fin_two]

theorem pairwise_eq_gt_zero : Pairwise fun v w => fn6 K v 0 0 * fn6 K w 0 1 ≠ fn6 K v 0 1 * fn6 K w 0 0 := by
  intro v w h
  fin_cases v <;> fin_cases w <;> simp_all [fn6]

theorem integralIn12 (v : Fin 3) : IntegralIn (![T.x₀, T.x', T.x₁] v) T.R := by
  fin_cases v
  exacts [T.integralIn3, T.integralIn2, T.integralIn]

def eq27 : Data2 M 3 := ⟨fn6 K, det2, pairwise_eq_gt_zero, ![T.x₀, T.x', T.x₁], fun _ => T.R, T.integralIn12⟩
def A (i : ℕ) : M.Sub Unit := T.x₀.step (T.R - i)
def A' (i : ℕ) : M.Sub Unit := T.x'.step (T.R - i)
def P (l : ℤ) : M.Sub Unit := T.x₁.step l

theorem monotone21 : Monotone T.A := fun i j h => T.x₀.anti (by gcongr)
theorem monotone19 : Monotone T.A' := fun i j h => T.x'.anti (by gcongr)
theorem eqAdd_eq_mul2 : T.eq27.eq_add = 3 * T.R := by simp [Data2.eq_add, eq27]

theorem sub_one_sub_eq {e i : ℕ} (he : e ≤ 2 * T.R) (hi : i < e) : T.A i ⊓ T.A' (e - 1 - i) = ⊥ := by
  have h := (T.compl (T.R - i)).inf_eq_bot
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
  refine le_bot_iff.1 ((inf_le_inf_left _ (T.x'.anti ?_)).trans h.le)
  have : e - 1 - i + i + 1 ≤ 2 * T.R := by omega
  have : ((e - 1 - i : ℕ) : ℝ) + i + 1 ≤ 2 * T.R := by exact_mod_cast this
  linarith

theorem average_add_average_eq : T.x₀.average + T.x'.average = 0 := by
  have h₀ := T.integralIn3.average_eq2
  have h' := T.integralIn2.average_eq2
  rw [← Finset.sum_range_reflect] at h'
  have sum : ∑ i ∈ Finset.range (2 * T.R), dimOf (T.x₀.step (T.R - i)) +
      ∑ i ∈ Finset.range (2 * T.R), dimOf (T.x'.step (T.R - (2 * T.R - 1 - i : ℕ))) = 2 * T.R * M.totalOf := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => M.totalOf) fun i hi => ?_]
    · simp
    · have hi := Finset.mem_range.1 hi
      have h := T.compl (T.R - i)
      have e : ((2 * T.R - 1 - i : ℕ) : ℝ) = 2 * T.R - 1 - i := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        show 1 - ((T.R : ℝ) - i) = T.R - (2 * T.R - 1 - i) by ring, ← e] at h
      rw [← dimOf_add_dimOf_eq_dimOf_add_dimOf, h.sup_eq_top, h.inf_eq_bot, dimOf_bot_sub_eq, add_zero, FinSystem.totalOf]
  linarith

theorem actOn_linFactor_one_eq (e : ℕ) (y : Fin e → M.W) (i : Fin e) : actOn M.W (linFactorZeroPow (fn6 K 1) e) y i = y i.rev := by
  rw [actOn_eq_sum_smul, Finset.sum_eq_single i.rev (fun j _ hj => ?_) (by simp)]
  · have : e - 1 - (e - (i + 1)) = i := by have := i.2; omega
    simp [linFactorZeroPow, linFactor, fn6, this]
  · have : (i : ℕ) ≠ e - 1 - j := fun h => hj (Fin.ext (by have := j.2; rw [Fin.val_rev]; omega))
    simp [linFactorZeroPow, linFactor, fn6, coeff_X_pow, this]

theorem defField_mul_linFactor_eq (e : ℕ) : defFieldMatrix K e * linFactorZeroPow (fn6 K 2) e = 1 := by
  ext j k
  have bas : ExistsFinFintypeEq.linFactorZeroPowMulLinFactor (fn6 K 2) e k = (X - C 1) ^ (k : ℕ) := by simp [ExistsFinFintypeEq.linFactorZeroPowMulLinFactor, linFactor, fn6, sub_eq_add_neg]
  have h := ExistsFinFintypeEq.sum_fin_pow_coeff (taylor (1 : K)) (ExistsFinFintypeEq.linFactor_degree_lt (fn6 K 2) k.2) j
  have h6 : taylor (1 : K) (ExistsFinFintypeEq.linFactorZeroPowMulLinFactor (fn6 K 2) e k) = X ^ (k : ℕ) := by
    rw [bas, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right]
  simp only [h6, taylor_X_pow, C_1, coeff_X_add_one_pow] at h
  refine h.trans ?_
  simp [coeff_X_pow, Matrix.one_apply, Fin.val_inj]

theorem le225 (e : ℕ) : T.eq27.fn138 e ≤ Struct38 T.A T.A' T.P e T.R := by
  intro f hf
  have mem : ∀ v, ∃ y : Fin e → M.W, (∀ j : Fin e, y j ∈ oneComapEqGt ((T.eq27.z v).step (T.R - j))) ∧
      actOn M.W (linFactorZeroPow (fn6 K v) e) y = f := fun v => by
    obtain ⟨y, hy, h⟩ := iInf_le (fun v => (boxProd fun j : Fin e =>
      (T.eq27.z v).step (T.eq27.R v - j)).map (linFactorZeroPow (T.eq27.g v) e)) v hf
    exact ⟨y, (mem_boxProd_one_iff_eq_gt_mem _ _).1 hy, h⟩
  refine ⟨(mem_boxProd_one_iff_eq_gt_mem _ _).2 fun i => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem 0
    rw [show fn6 K 0 = 1 from rfl, linFactor_one_matrix_fin_eq_one, actOn_one_matrix_eq2]
    exact hy i
  · obtain ⟨y, hy, rfl⟩ := mem 1
    rw [actOn_linFactor_one_eq, show e - 1 - i = i.rev by rw [Fin.val_rev]; omega]
    exact hy i.rev
  · obtain ⟨y, hy, rfl⟩ := mem 2
    rw [LatticeSystem.Sub.pullback_one_eq_one, SetLike.mem_coe, Submodule.mem_comap, actOn_eq_actOn_mul, defField_mul_linFactor_eq, actOn_one_matrix_eq2]
    refine (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun j => ?_
    rw [P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact hy j

def along (s d : ℕ) : ℝ := dimOf (T.P (T.R - s)) - dimOf (Val T.A T.A' T.P (2 * T.R + d) (T.R - s))

theorem zero_le_along (s d : ℕ) : 0 ≤ T.along s d := sub_nonneg.2 (dimOf_le_dimOf2 (val_le _ _))

def sumMemRangeDimOfStep (e : ℕ) : ℝ := ∑ j ∈ Finset.range e, dimOf (T.x₁.step ((3 * T.R : ℕ) - j)) - dimOf (T.eq27.fn138 e)

theorem zero_le_sumMem8 {e : ℕ} (he : e ≤ 2 * T.R) : 0 ≤ T.sumMemRangeDimOfStep e := by
  have := dimOf_le_dimOf2 (T.le225 e)
  rw [struct_eq_bot fun i hi => T.sub_one_sub_eq he hi, dimOf_bot_sub_eq] at this
  exact sub_nonneg.2 (this.trans (Finset.sum_nonneg fun _ _ => zero_le_dimOf _))

theorem sum_mem_along_le (t : ℕ) : ∑ s ∈ Finset.range t, T.along s (t - s) ≤ T.sumMemRangeDimOfStep (2 * T.R + t) := by
  have h := (dimOf_le_dimOf2 (T.le225 (2 * T.R + t))).trans
    (dimOf_struct_add_le T.monotone21 T.monotone19 (fun i hi => T.sub_one_sub_eq le_rfl hi) t T.R)
  simp only [along, Finset.sum_sub_distrib, sumMemRangeDimOfStep, Finset.sum_range_add]
  refine sub_le_sub (le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => zero_le_dimOf _) (le_of_eq ?_)) h
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [P]
  congr 2
  push_cast
  ring

variable [Infinite K]

theorem sum_mem_range_mul_sum_mem_range {z : M.F} {ρ : ℕ} (hz : IntegralIn z ρ) :
    ∑ e ∈ Finset.range (2 * ρ), ∑ j ∈ Finset.range (e + 1), dimOf (z.step (ρ - j)) =
      (nrm z ^ 2 + (2 * ρ + 1) * z.average + ρ * (ρ + 1) * M.totalOf) / 2 := by
  let D : Data2 M 1 := ⟨fun _ => 1, fun _ => by simp, Subsingleton.pairwise, fun _ => z, fun _ => ρ, fun _ => hz⟩
  have hp : ((1, 1) : K × K) ≠ 0 := by simp
  have hR : D.eq_add = ρ := by simp [Data2.eq_add, D]
  have h := D.sum_mem_range_mul_eqAdd_dimOf_add hp
  simp only [D.dimOf_eq_sum_mem_range_dimOf_step hp, eq_zero94 D _ hp, hR, Fin.sum_univ_one] at h
  exact h

theorem sum_mem_range_mul_sumMem_add_one {q : K × K} (hq : q ≠ 0) :
    ∑ e ∈ Finset.range (2 * (3 * T.R)), T.sumMemRangeDimOfStep (e + 1) = (nrm T.x₁ ^ 2 - nrm (T.eq27.eqGtTheoremPred.eq20 q) ^ 2) / 2 := by
  have h := T.eq27.sum_mem_range_mul_eqAdd_dimOf_add hq
  have hm : ∑ v, (T.eq27.z v).average = T.x₁.average := by
    rw [Fin.sum_univ_three]
    exact (congrArg (· + T.x₁.average) T.average_add_average_eq).trans (zero_add _)
  rw [T.eqAdd_eq_mul2, hm] at h
  simp only [sumMemRangeDimOfStep, Finset.sum_sub_distrib]
  rw [h, sum_mem_range_mul_sum_mem_range (T.integralIn.mono (by omega : T.R ≤ 3 * T.R))]
  ring

theorem pow_along {q : K × K} (hq : q ≠ 0) {s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ 4 * T.R) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * T.along (s₀ + a) (u + 1) ≤ (nrm T.x₁ ^ 2 - nrm (T.eq27.eqGtTheoremPred.eq20 q) ^ 2) / 2 := by
  refine le29 T.zero_le_along hW hT ?_
  rw [← T.sum_mem_range_mul_sumMem_add_one hq, show 2 * (3 * T.R) = 2 * T.R + 4 * T.R by ring, Finset.sum_range_add]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun e he => T.zero_le_sumMem8 (Finset.mem_range.1 he)) ?_
  exact Finset.sum_le_sum fun t _ => T.sum_mem_along_le (t + 1)

end Pred8
end CoreLib.ModP.NSMapEndLe
