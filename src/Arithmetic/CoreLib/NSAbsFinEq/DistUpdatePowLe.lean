module

public import Arithmetic.CoreLib.NSAbsFinEq.UnitEqGtEqGt
import Arithmetic.CoreLib.NSAbsFinEq.LocExpFilter
import Arithmetic.CoreLib.NSAbsFinEq.OneElimZeroEqGt
import Arithmetic.CoreLib.NSAbsFinEq.Lemmas2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq
open NSAux7

theorem field_eqLt_add_one {n : ℕ} (o : Fin n) (i : ℕ) : field33 (eqLtOne o (i + 1)) (eqLtOne o i) := by
  have up : ∀ l, fn162 (eqLtOne o (i + 1)) l ≤ fn162 (eqLtOne o i) l + 1 := fun l => by
    rw [eqLt_add_one_eq, add_eq18, eqZero_eq_le_zero]
    split_ifs <;> simp
  refine fun l => ⟨?_, up l, ?_⟩
  · rw [eqLt_add_one_eq, add_eq18]
    exact le_self_add
  · rcases lt_or_ge l o with h | h
    · have := eq_add_one (eqLtOne o i) ⟨l, by omega⟩
      rw [eqLtOne, ite_eq_right (Fin.ne_of_lt h), ite_eq_left (Fin.lt_def.2 h), add_comm] at this
      exact (up (l + 1)).trans this.ge
    · rw [eqLt_eq_zero o _ (by omega)]
      exact zero_le

theorem eqZero_le_eqZero3 {n : ℕ} (o : Fin n) {t t' : ℝ≥0} (h : t ≤ t') (l : ℕ) : fn162 (eqZeroDef o t) l ≤ fn162 (eqZeroDef o t') l := by
  rw [eqZero_eq_le_zero, eqZero_eq_le_zero]
  split_ifs
  exacts [h, le_rfl]

namespace ConeActMulAction
open UltrafilterFilterLeAtTopImp
variable {R : UltrafilterFilterLeAtTopImp} (W : ConeActMulAction R) {σ : Type} [Fintype σ] {o : Fin R.n}

theorem unitEq_mul_eq_smul {X z} (h : R.Pred45 X z) (s t : ℝ≥0) : W.unitEqGtEqGt o (s * t) X = s • W.unitEqGtEqGt o t X := by
  rw [unitEqGtEqGt, unitEqGtEqGt, ← W.smul_eq_smul10 (fn2.aux433 h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [eqZeroDef]

theorem nrm_unitEq_pow_eq {X z} (h : R.Pred45 X z) (t : ℝ≥0) : nrm (W.unitEqGtEqGt o t X) ^ 2 = t ^ 2 * ((o + 1) * W.κ) := by
  rw [MetricSpaceZeroMulAction.nrm_pow_eq, unitEqGtEqGt, W.inner__eq_sum_fin (fn2.aux433 h), Fintype.sum_unique]
  simp only [mul_assoc, ← Finset.mul_sum, sum_eqZero_mul_eq, min_self]
  ring

theorem nrm_unitEq_le_mul {X z} (h : R.Pred45 X z) (t : ℝ≥0) : nrm (W.unitEqGtEqGt o t X) ≤ t * √W.mulDefEqFieldSub := by
  have hκ := W.zeroLt7.le
  have ho : ((o : ℕ) : ℝ) + 1 ≤ R.n := by exact_mod_cast o.2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [W.nrm_unitEq_pow_eq h, mul_pow, Real.sq_sqrt (by unfold mulDefEqFieldSub; positivity), mulDefEqFieldSub]
  gcongr

theorem unitEq_mem_range {Z : σ → impOmegaImp} (h : fn2 R Z) (t : ℝ≥0) (α : σ) : W.unitEqGtEqGt o t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, W.eq_gt_one_eq h α (eqZeroDef o t)⟩

theorem eq_unitEq_eq_gt [DecidableEq σ] {Z : σ → impOmegaImp} (h : fn2 R Z) (a : σ × Fin R.n → ℝ≥0) (α : σ) {t : ℝ≥0}
    (ha : ∀ j, a (α, j) = eqZeroDef o t j) :
    W.K Z a = W.unitEqGtEqGt o t (Z α) ⊞ W.K Z (fun p => if p.1 = α then 0 else a p) ∧
      inner_ (W.unitEqGtEqGt o t (Z α)) (W.K Z fun p => if p.1 = α then 0 else a p) = 0 := by
  have split : a = (fun p => if p.1 = α then eqZeroDef o t p.2 else 0) + fun p => if p.1 = α then 0 else a p := by
    funext ⟨β, j⟩
    by_cases hβ : β = α <;> simp [hβ, ha]
  rw [unitEqGtEqGt, ← W.eq_gt_one_eq h α (eqZeroDef o t), ← W.add_eq7 h, ← split, W.inner__eq_sum_fin h]
  refine ⟨rfl, Finset.sum_eq_zero fun β _ => ?_⟩
  by_cases hβ : β = α <;> simp [hβ]

private theorem dist_zeroOne_le_mul_sqrt {X Y : impOmegaImp} {x y} (h : R.LocAndFilterLe ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (zeroOne (eqLtOne o) r)) (W.unitEqGtEqGt o r X) ≤ (o : ℕ) * √W.mulDefEqFieldSub := by
  have hF := fn2.aux433 h
  have hζ : W.unitEqGtEqGt o r X = W.K ![X, Y] fun p => eqZeroDef o (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.eq_gt_one_eq hF 0 (eqZeroDef o r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [eqZeroDef]
  have hκ := W.zeroLt7.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.dist_pow_eq_sum_fin_sum_fin hF, mul_pow, Real.sq_sqrt (by unfold mulDefEqFieldSub; positivity)]
  simp only [zeroOne, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => sum_fin_sum_fin_eqLt_sub_eqZero o _) hκ).trans_eq ?_
  rw [Fin.sum_univ_two, mulDefEqFieldSub]
  ring

theorem dist_unitEq_add_pow_smul_le_mul {𝔭 : fn3} (h6 : 𝔭.IsValid R) {𝔖} (hc : W.FintypeImpMem 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.LeMemAnd 𝔭 𝔖 r z)
    {Z Y : impOmegaImp} (h : R.LocAndFilterLe ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.unitEqGtEqGt o r Z)) (W.ν 𝔭 (W.unitEqGtEqGt o r (Z + (𝔭.eq6 ^ r) • Y))) ≤ 2 * (o : ℕ) * √W.mulDefEqFieldSub := by
  obtain ⟨h', e⟩ := locAnd_add_pow_smul_zero_and_zeroOne (field_eqLt_add_one o) h6 hc hr hl h
  have d := (W.distLeDist 𝔭 _ _ h6).trans (W.dist_zeroOne_le_mul_sqrt (o := o) h r)
  have d' := (W.distLeDist 𝔭 _ _ h6).trans (W.dist_zeroOne_le_mul_sqrt (o := o) h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.unitEqGtEqGt o r Z)) (W.ν 𝔭 (W.unitEqGtEqGt o r (Z + (𝔭.eq6 ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (zeroOne (eqLtOne o) r)))]

theorem dist_unitEq_add_pow {𝔭 : fn3} (h6 : 𝔭.IsValid R) {𝔖} (hc : W.FintypeImpMem 𝔭 𝔖) {r z} (hl : W.LeMemAnd 𝔭 𝔖 r z) {Z Y : impOmegaImp}
    (eqGt5 : R.Pred45 Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.EqFilterEq fun i => iSupSetAbs (eqGt12.map fun ω => (Z i ω, Y i ω)) ((eqGt12.map (Z i)).prod (eqGt12.map (Y i))))
    (hb : R.Pred2 Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.unitEqGtEqGt o r Z)) (W.ν 𝔭 (W.unitEqGtEqGt o r (Z + (𝔭.eq6 ^ r) • Y))) ≤ 4 * (o : ℕ) * √W.mulDefEqFieldSub := by
  have small : R.Pred2 ((𝔭.eq6 ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine NSPred9.pred_smul hb _ ?_
    filter_upwards [NSPred9.pow_mul_exp_le_exp hl r le_rfl, NSPred7.zero_lt7] with i h tendstoAtTop
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (NSPred9.zero_le51 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) tendstoAtTop.le
  have hZ' : R.Pred45 (Z + (𝔭.eq6 ^ r) • Y) (z 0) :=
    (pred_eq_gt_add_eq_gt_and eqGt5 (fun _ => hY) (eqFilter_unit_eq_gt (eqGt5.1 ()) hY hi) (fun i y => (𝔭.eq6 ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [Nat.cast_zero, ← zero_mul 0, W.unitEq_mul_eq_smul eqGt5, W.unitEq_mul_eq_smul hZ', MetricSpaceZeroMulAction.zero_smul', MetricSpaceZeroMulAction.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [eqGt5.1 (), hY]
  obtain ⟨T, hT, hind⟩ := aux55 l (hl.1 r le_rfl).2
  have hTi := eqFilter (R := R) (hT.1 ()) l hind
  obtain ⟨hT', x2⟩ := pred_eq_gt_add_eq_gt_and hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.LocAndFilterLe ![Z, T + Y] ![z 0, z r] :=
    locAnd3 eqGt5 hT' (x2.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.LocAndFilterLe ![Z + (𝔭.eq6 ^ r) • Y, T] ![z 0, z r] :=
    locAnd3 hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.eq6 ^ r) i * x 1)
  have d₁ := W.dist_unitEq_add_pow_smul_le_mul (o := o) h6 hc hr hl c₁
  have d₂ := W.dist_unitEq_add_pow_smul_le_mul (o := o) h6 hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.unitEqGtEqGt o r Z)) (W.ν 𝔭 (W.unitEqGtEqGt o r (Z + (𝔭.eq6 ^ r) • Y)))
    (W.ν 𝔭 (W.unitEqGtEqGt o r (Z + (𝔭.eq6 ^ r) • Y + (𝔭.eq6 ^ r) • T)))]

theorem dist_update_pow_le [DecidableEq σ] {𝔭 : fn3} (h6 : 𝔭.IsValid R) {𝔖} (hc : W.FintypeImpMem 𝔭 𝔖) {Z : σ → impOmegaImp} {z}
    (hz : ∀ α, z α ∈ 𝔖) (α : σ) {Z' : impOmegaImp} (h : R.LocAndFilterLe Z z) (h' : R.LocAndFilterLe (Function.update Z α Z') z)
    (a : σ × Fin R.n → ℝ≥0) {t : ℝ≥0} (ha : ∀ j, a (α, j) = eqZeroDef o t j) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 (W.unitEqGtEqGt o t (Z α))) (W.ν 𝔭 (W.unitEqGtEqGt o t Z')) ≤ δ) :
    dist (W.ν 𝔭 (W.K Z a)) (W.ν 𝔭 (W.K (Function.update Z α Z') a)) ^ 2 ≤ 8 * δ * nrm (W.K Z a) + 4 * δ ^ 2 := by
  have hF := fn2.aux433 h
  have hF' := fn2.aux433 h'
  set Pred41 : σ × Fin R.n → ℝ≥0 := fun p => if p.1 = α then 0 else a p with h8
  have statement_eq : W.K (Function.update Z α Z') Pred41 = W.K Z Pred41 := W.eq129 hF' hF _ fun β ⟨j, hj⟩ =>
    Function.update_of_ne (fun e => hj (ite_eq_left e)) _ _
  obtain ⟨e, p⟩ := W.eq_unitEq_eq_gt hF a α ha
  obtain ⟨e', p'⟩ := W.eq_unitEq_eq_gt hF' a α ha
  rw [← h8] at e p
  rw [← h8, statement_eq, Function.update_self] at e' p'
  have hcd : W.fn188 𝔭 (W.K Z Pred41) (W.unitEqGtEqGt o t (Z α)) = 0 := hc Z z h hz _ (W.unitEq_mem_range hF t α) _ ⟨Pred41, rfl⟩
  have h4 := NSLocExpFilter.dist_pow_le_mul_nrm_add_mul W h6 (p.trans p'.symm).le hδ
  rw [hcd, mul_zero, add_zero, ← e, ← e'] at h4
  have hω : nrm (W.K Z Pred41) ≤ nrm (W.K Z a) := by
    refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
    rw [MetricSpaceZeroMulAction.nrm_pow_eq (W.K Z a), e, MetricSpaceZeroMulAction.inner_BoxEq, p, ← MetricSpaceZeroMulAction.nrm_pow_eq, ← MetricSpaceZeroMulAction.nrm_pow_eq]
    linarith [sq_nonneg (nrm (W.unitEqGtEqGt o t (Z α)))]
  have h0 : 0 ≤ δ := dist_nonneg.trans hδ
  refine h4.trans ?_
  gcongr

end ConeActMulAction
end CoreLib.NSAbsFinEq
