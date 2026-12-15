module

public import Arithmetic.CoreLib.ProjLine.IntegralInAdd
public import Arithmetic.CoreLib.UltrafilterFilterLe.ExistsFilterPow
import Arithmetic.CoreLib.GlobalSystem.AuxSymmEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ImpSubFin
open GlobalSystem
variable {A : GlobalSystem} {σ : UltrafilterFilterLe}

theorem aux135 {x : ℚ} (hx : x ≠ 0) (i : ℤ) :
    |((x ^ i : ℚ) : ℝ)| = Real.exp (i * Real.log |(x : ℝ)|) := by
  rw [← Real.log_zpow, Real.exp_log (zpow_pos (by positivity) i), Rat.cast_zpow, abs_zpow]

def eqGtSub (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0

theorem absLe_eqGt_exp_log {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    AbsLeDef (eqGtSub x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun i _ => by
  have hx' : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [eqGtSub, Matrix.of_apply]
  split_ifs with h
  · rw [Rat.cast_mul, abs_mul, aux135 (abs_pos.1 (one_pos.trans_le hx)), abs_of_pos hN',
      sub_eq_add_neg (Real.log N), Real.exp_add, Real.exp_log hN', ← neg_mul]
    gcongr
    · exact Real.log_nonneg hx'
    · rw [h, Int.cast_neg, neg_le_neg_iff]
      exact (Int.le_ceil a).trans (Int.cast_le.2 (le_max_left _ _))
  · simpa using (Real.exp_pos _).le

theorem pred_eqGt_smul_one {z : A.M.F} {r : ℕ} (hz : ProjLine.IntegralIn z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) :
    Pred10 (eqGtSub x r a N) S (N • 1) (boxProdEqGtStepSub z r) (powSubDef x r) := fun w hw => by
  have col : ∀ i, actOn A.M.W (eqGtSub x r a N) w i = eqGtSub x r a N i () • w () := fun i => by simp [actOn_eq_sum_smul]
  constructor
  · refine NSActOnCast2.mem_boxProd_one_iff_eq_gt_mem.2 fun i => ?_
    rw [col, eqGtSub, Matrix.of_apply]
    split_ifs with h
    · have le : z.step a ≤ z.step (((i : ℕ) : ℝ) - r) := by
        have e : ((i : ℕ) : ℝ) - r = (max ⌈a⌉ (-r) : ℤ) := by exact_mod_cast h
        rcases max_choice ⌈a⌉ (-r) with h' | h' <;> rw [e, h']
        · exact (hz.1 a).le
        · exact_mod_cast hz.2.1.ge.trans' le_top
      exact Submodule.smul_mem _ _ (le (hS hw))
    · rw [zero_smul]
      exact Submodule.zero_mem _
  · rcases le_or_gt a r with h | h
    · have h' : ⌈a⌉ ≤ r := Int.ceil_le.2 (by exact_mod_cast h)
      let j : Fin (2 * r + 1) := ⟨(max ⌈a⌉ (-r) + r).toNat, by omega⟩
      have hj : ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-r) := by simp only [j]; omega
      funext u
      rw [smul_eq_smul40, actOn_one_matrix_eq2, actOn_eq_sum_smul, Finset.sum_eq_single j (fun i _ hi => ?_) (by simp), col, smul_smul, eqGtSub,
        Matrix.of_apply, ite_eq_left hj, powSubDef, mul_left_comm, ← zpow_add₀ hx, add_neg_cancel, zpow_zero, mul_one]
      · rfl
      · rw [col, eqGtSub, Matrix.of_apply, ite_eq_right fun e => hi (Fin.ext (by omega)), zero_smul, _root_.smul_zero]
    · rw [NSActOnCast2.mem_bot_sub_one_iff_eq_zero.1 ((hz.aux241.high a h).le (hS hw)), map_zero, map_zero, map_zero]

variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}

theorem existsFilter_eq_gt_mul (hl : σ.ExistsFilterPow lam) (hr : ∀ J, r J ≤ c * lam J) : σ.ExistsFilterPow fun J => 2 * r J + 1 :=
  (((hl.eq_gt_mul2 c).mono hr).eq_gt_mul2 2).add σ.existsFilter_eq_gt_one

theorem absLe_powSub_exp_mul (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), AbsLeDef (powSubDef (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (ξ + 1), ?_⟩
  filter_upwards [hx.eventually_le_const (lt_add_one ξ), σ.zero_lt2] with J tendstoAtTop hu k i
  have log : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  have le : ((((i : ℕ) : ℤ) - r J : ℤ) : ℝ) ≤ c * lam J := by
    have := i.2
    have := hr J
    exact_mod_cast (by omega : ((i : ℕ) : ℤ) - r J ≤ (c * lam J : ℕ))
  rw [powSubDef, aux135 (abs_pos.1 (one_pos.trans_le (h₁ J))), Real.exp_le_exp]
  rw [div_le_iff₀ hu] at tendstoAtTop
  refine (mul_le_mul_of_nonneg_right le log).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left tendstoAtTop c.cast_nonneg

structure LamFinInt (σ : UltrafilterFilterLe) (lam : ℕ → ℕ) (c : ℕ) (z : ℕ → A.M.F) (r : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ) : Prop where
  existsFilterLam : σ.ExistsFilterPow lam
  fin : ∀ J, A.RangeStepFinite (z J)
  int : ∀ J, ProjLine.IntegralIn (z J) (r J)
  range : ∀ J, r J ≤ c * lam J
  one_le : ∀ J, 1 ≤ |x J|
  lim : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)

namespace LamFinInt
variable (h : LamFinInt σ lam c z r x ξ)
def eqGt14 : ImpSubFin A σ :=
  ⟨fun J => 2 * r J + 1, fun J => boxProdEqGtStepSub (z J) (r J), fun J => powSubDef (x J) (r J),
    fun J => struct_boxProd (h.fin J) _, existsFilter_eq_gt_mul h.existsFilterLam h.range, absLe_powSub_exp_mul h.range h.one_le h.lim⟩

theorem mul_aux_le_eqGt (b : ℝ) {S : ℕ → A.M.Sub Unit} (hS : ∀ J, A.Struct70 (S J))
    (le : ∀ J, S J ≤ (z J).step (b * lam J)) : fn210 (ξ * b) (aux36 S hS) ≤ h.eqGt14 := by
  refine aux_le_iff_pred.2 ⟨fun J => eqGtSub (x J) (r J) (b * lam J) (zeroLeExp (σ.u J) (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => pred_eqGt_smul_one (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim := (σ.tendsto_eq_gt_log4 (ξ * b)).sub (h.lim.const_mul b)
  rw [mul_comm b ξ, sub_self] at lim
  filter_upwards [lim.eventually_le_const hε, σ.zero_lt2] with J tendstoAtTop hu k i
  refine (absLe_eqGt_exp_log (h.one_le J) _ _ (zero_lt_zeroLe2 _ _) k i).trans (Real.exp_le_exp.2 ?_)
  rwa [← mul_div_assoc, ← sub_div, div_le_iff₀ hu, ← mul_assoc] at tendstoAtTop

theorem mul_sub_le_eqGt : fn210 (ξ * -c) o ≤ h.eqGt14 :=
  h.mul_aux_le_eqGt (-c) _ fun J => ((h.int J).aux241.low _ (by
    rw [neg_mul, neg_le_neg_iff]
    exact_mod_cast h.range J)).ge

theorem existsSub : h.eqGt14.ExistsSubLe := ⟨ξ * c, by simpa only [mul_neg] using h.mul_sub_le_eqGt⟩

theorem le181 {d : DegreeFn A} (R : (eqGtEq6 d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).average * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) :
    R.C.toSubUnitFintype.fn269 (R.U h.eqGt14) ≤ μ := by
  obtain ⟨C, hC, arg41⟩ := d.prodOne_boxProd_powSub_le
  have err : Tendsto (fun J => C * (r J : ℝ) ^ 2 * Real.log (2 * r J) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine ((h.existsFilterLam.eq_gt_mul2 c).mono h.range).tendsto_eq_gt_div_zero (C := C) (.of_forall fun J => le_of_eq ?_)
    rw [show C * (r J : ℝ) ^ 2 * Real.log (2 * r J) = C * (r J * mulLogMul (r J)) by rw [mulLogMul]; ring]
    exact abs_of_nonneg (mul_nonneg hC (mul_nonneg (r J).cast_nonneg (zero_le_mulLog _)))
  refine le_of_tendsto_of_tendsto (h.existsSub.U R).2.2 (add_zero μ ▸ hμ.add err) ?_
  filter_upwards [σ.zero_lt2] with J hu
  rw [← add_div]
  gcongr
  exact arg41 _ _ _ (h.fin J) (h.int J) (h.one_le J)
end LamFinInt

end ImpSubFin
end CoreLib
