module

public import Arithmetic.CoreLib.NSAbsFinEq.TendstoEqGtSumMemMulLamDiv
import Arithmetic.CoreLib.Place.PowerOfRFiltrationOneLe
import Arithmetic.CoreLib.NSAbsFinEq.PiLpEqGt
import Arithmetic.CoreLib.NSAbsFinEq.AbsOneDivLam
import Arithmetic.CoreLib.RFiltration.SmulAverageEqSmul

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace CoreLib.Place2
variable {𝔏 : Type} [ValLattice 𝔏] (v : Place2 𝔏)

theorem rel_inclOf_step_window_inclOf_step {y y' : RFiltration 𝔏} (hy : (Set.range y.step).Finite) (hy' : (Set.range y'.step).Finite)
    {q : ℝ≥0} (hq : q ≠ 0) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (v.T.rel (v.inclOf (y.step a)) (v.T.window (g * q) (v.inclOf (y'.step (a - g))))).toReal ≤
      dist (v.rFiltrationImp (q • y)) (v.rFiltrationImp (q • y')) := by
  have hq' : (q : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hq
  have key := NSInclOfLe.rel_inclOf_step_window_inclOf_step v (RFiltration.range_smul_step_finite hy q) (RFiltration.range_smul_step_finite hy' q) (a * q)
    (mul_nonneg hg q.coe_nonneg)
  rwa [RFiltration.smul_step_step hq, RFiltration.smul_step_step hq, ← sub_mul, mul_div_cancel_right₀ _ hq', mul_div_cancel_right₀ _ hq'] at key

end CoreLib.Place2

namespace CoreLib.NSAbsFinEq
open MetricCone ModularVal

namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} {S : ImpImp5 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.ImpImp2}

private theorem sum_mem_log_mul_le_log_mul {m : ℕ} (hm : 2 ≤ m) (d : Nat.Primes → ℝ) : ∑ ℓ ∈ fn191 m, Real.log ℓ * d ℓ ≤
    Real.log m * √((∑ ℓ ∈ fn191 m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) / Real.log m) := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have cs : (∑ ℓ : fn191 m, NSMemAbsEq.fn253 m ℓ.1 * d ℓ.1) ^ 2 ≤ (∑ ℓ : fn191 m, NSMemAbsEq.fn253 m ℓ.1 * m.factorization ℓ.1) *
      ∑ ℓ : fn191 m, NSMemAbsEq.fn253 m ℓ.1 / m.factorization ℓ.1 * d ℓ.1 ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (NSMemAbsEq.zero_lt_one2 ℓ) (NSMemAbsEq.zero_lt_factorization_one ℓ)).le)
      (fun ℓ _ => mul_nonneg (div_pos (NSMemAbsEq.zero_lt_one2 ℓ) (NSMemAbsEq.zero_lt_factorization_one ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
    field_simp [(NSMemAbsEq.zero_lt_factorization_one ℓ).ne']
  rw [NSMemAbsEq.sum_one_mul_factorization hm, one_mul, Finset.sum_coe_sort (fn191 m) fun ℓ => NSMemAbsEq.fn253 m ℓ * d ℓ,
    Finset.sum_coe_sort (fn191 m) fun ℓ => NSMemAbsEq.fn253 m ℓ / m.factorization ℓ * d ℓ ^ 2] at cs
  rw [← div_le_iff₀' pos, Finset.sum_div, Finset.sum_div]
  refine Real.le_sqrt_of_sq_le ?_
  convert cs using 2
  · exact Finset.sum_congr rfl fun ℓ _ => by rw [NSMemAbsEq.fn253, div_mul_eq_mul_div]
  · rw [NSMemAbsEq.fn253]
    ring

private theorem sumMem_step_sub_le (m : ℕ) {w w' : S.A.M.F} (hw : (Set.range w.step).Finite)
    (hw' : (Set.range w'.step).Finite) (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    S.sumMemLogMulRel m φ (w.average2.step a) (w'.average2.step (a - φ)) ≤ ∑ ℓ ∈ fn191 m, Real.log ℓ *
      dist ((S.A.pl ℓ).eq55 ((m.factorization ℓ : ℝ≥0) • w)) ((S.A.pl ℓ).eq55 ((m.factorization ℓ : ℝ≥0) • w')) := by
  refine Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  have hq : (m.factorization ℓ : ℝ≥0) ≠ 0 := by exact_mod_cast (NSMemAbsEq.zero_lt_factorization_one ⟨ℓ, hℓ⟩).ne'
  rw [Place2.eq55, Place2.eq55, RFiltration.smul_average_eq_smul, RFiltration.smul_average_eq_smul, S.A.inclOfEqInclOf, S.A.inclOfEqInclOf]
  exact (S.A.pl ℓ).rel_inclOf_step_window_inclOf_step (RFiltration.range_aux_step_finite2 hw _) (RFiltration.range_aux_step_finite2 hw' _) hq a hφ

private theorem Struct41.eq_gt_step_mul {u : ℕ → ℕ} (hu : (fn3.fin u).IsValid R) {g : ℝ} (hg : 0 ≤ g)
    (e : S.eq27.ν (.fin u) x = S.eq27.ν (.fin u) x') (h : S.Struct41 y x.1) (h' : S.Struct41 y' x'.1) (b : ℝ) :
    S.fn115 u g (fun i => (y i).average2.step (b * S.lam i)) (fun i => (y' i).average2.step (b * S.lam i - g * S.lam i)) ≤ 0 := by
  obtain ⟨field34, pt⟩ := (S.surjExists_fam_fin_pointOf hu).structOneImp x y h
  obtain ⟨x2, h6⟩ := (S.surjExists_fam_fin_pointOf hu).structOneImp x' y' h'
  have small := (S.surjExists_fam_fin_pointOf hu).field150 _ _ field34 x2
  rw [← pt, ← h6, show (S.fam (.fin u)).ν x = (S.fam (.fin u)).ν x' from e, dist_self] at small
  have lim := hu.2.1.tendsto_eq_gt_log_eq.1.mul small.sqrt
  rw [zero_pow two_ne_zero, Real.sqrt_zero, mul_zero] at lim
  refine le_of_tendsto_of_tendsto (tendsto_eq_gt_sumMem_mul_lam_div hu hg _ _) lim ?_
  filter_upwards [hu.1, NSAbsDivLam.one_le_lam S, NSAbsDivLam.one_le11 R] with i hm hl tendstoAtTop
  have hl' : (0 : ℝ) < S.lam i := one_pos.trans_le hl
  have le := (sumMem_step_sub_le (u i) (h.1.fin i).1 (h'.1.fin i).1 (b * S.lam i) (mul_nonneg hg hl'.le)).trans
    (sum_mem_log_mul_le_log_mul hm _)
  refine (div_le_div_of_nonneg_right le (by positivity)).trans_eq ?_
  rw [sumMemLog, ← div_div _ _ ((S.lam i : ℝ) ^ 2), Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hl'.le, div_mul_div_comm,
    mul_comm (R.J i)]
  rfl

private theorem Struct41.tendsto_eq_gt6 (h : S.Struct41 y x.1) (b : ℝ) :
    Tendsto (fun i => (b * S.lam i - -(y i).average) / S.lam i) (R.U : Filter ℕ) (𝓝 b) := by
  have lim := h.1.mean.tendsto_div_nhds_zero.const_add b
  rw [add_zero] at lim
  refine lim.congr' ((NSAbsDivLam.one_le_lam S).mono fun i hl => ?_)
  have hl' : (S.lam i : ℝ) ≠ 0 := (one_pos.trans_le hl).ne'
  field_simp
  ring

theorem le_zero13 {u : ℕ → ℕ} (hu : (fn3.fin u).IsValid R) {g β : ℝ} (hg : 0 ≤ g)
    (e : S.eq27.ν (.fin u) x = S.eq27.ν (.fin u) x') (h : S.eqEq6 T ≤ (S.eqEq x).step β)
    (h' : (S.eqEq x').step (β - g) ≤ S.eqEq6 T') : S.fn115 u g T T' ≤ 0 := by
  have bound : ∀ b < β - g, S.fn115 u g T T' ≤
      (fn3.fin u).depth R * g * (val ((S.eqEq x').step b) - val ((S.eqEq x').step (β - g))) := fun b hb => by
    have rep := S.struct_rep_one x
    have x2 := S.struct_rep_one x'
    have mid := rep.eq_gt_step_mul hu hg e x2 (b + g)
    simp only [← sub_mul, add_sub_cancel_right] at mid
    set U : S.ImpImp2 := fun i => (S.rep x i).average2.step ((b + g) * S.lam i)
    set U' : S.ImpImp2 := fun i => (S.rep x' i).average2.step (b * S.lam i)
    have low : S.eqEq6 T ≤ S.eqEq6 U := h.trans (rep.eqEq_step_le_eqEq (rep.tendsto_eq_gt6 (b + g)) (by linarith))
    have high : S.eqEq6 U' ≤ (S.eqEq x').step b := x2.eqEq_step_le_eq_gt (x2.tendsto_eq_gt6 b) le_rfl
    have first := le_mul19 hu hg T U
    rw [rel2 low, mul_zero] at first
    have tail : rel (S.eqEq6 U') (S.eqEq6 T') ≤ val ((S.eqEq x').step b) - val ((S.eqEq x').step (β - g)) := by
      refine ((rel_le_rel7 high _).trans (rel_le_rel3 _ h')).trans_eq ?_
      rw [rel, inf_eq_right.2 ((S.eqEq x').anti hb.le)]
    have last := (le_mul19 hu hg U' T').trans
      (mul_le_mul_of_nonneg_left tail (mul_nonneg hu.2.1.tendsto_eq_gt_log_eq.2 hg))
    linarith [le_add17 hu hg T U T', le_add17 hu hg U U' T']
  have lim := ((RFiltration.tendsto_eq_gt_step_lt_step (S.eqEq x') (β - g)).sub_const (val ((S.eqEq x').step (β - g)))).const_mul
    ((fn3.fin u).depth R * g)
  rw [sub_self, mul_zero] at lim
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall bound)

end ImpImp5
end CoreLib.NSAbsFinEq
