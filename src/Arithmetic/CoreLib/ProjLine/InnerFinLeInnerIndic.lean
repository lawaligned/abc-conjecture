module

public import Arithmetic.CoreLib.ProjLine.ConstInnerFinEqInner

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}
open LatticeSystem LatticeSystem.Sub

private theorem actOn_coordOf_add_one (q : ℕ) (x : Fin (q + 1) → M.W) : actOn M.W (coordOf K (q + 1) 0) x = fun _ => x 0 := by
  funext u
  simp [actOn_eq_sum_smul, coordOf]

private theorem coordOf_add_one_zero (q : ℕ) : coordOf K (q + 1) 0 = coordOf K 1 0 * trunc K 1 (q + 1) := by
  ext u j
  simp [Matrix.mul_apply, coordOf, trunc, eq_comm]

namespace SatIsSaturatedNamespace
variable (𝔟 : SatIsSaturatedNamespace M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem dimOf_add_one_le_dimOf_eq_subZero (q : ℕ) (X : ℕ → M.Sub Unit) : 𝔟.dimOfEqBoxProd g (q + 1) X ≤
    FinSystem.dimOf (M := M) (𝔟.eq20 (subZeroOne g) ⊓ X 0) + 𝔟.dimOfEqBoxProd g q fun i => X (i + 1) := by
  have lead : (𝔟.fn125 g (q + 1)).map (coordOf K (q + 1) 0) = 𝔟.eq20 (subZeroOne g) := by
    rw [coordOf_add_one_zero, ← Sub.map_eq_map_mul, 𝔟.map_trunc_eq hg (by omega), 𝔟.one_map_coordOf_one_zero_eq_subZero hg]
  have Pred41 := 𝔟.dimOf_add_one_eq_dimOf_eq_gt hg (q := q) (X := fun i => if i = 0 then ⊥ else X i) rfl
  simp only [Nat.add_one_ne_zero, ite_false] at Pred41
  rw [← Pred41, dimOfEqBoxProd, FinSystem.dimOf_eq_dimOf_map (coordOf K (q + 1) 0), dimOfEqBoxProd, inf_assoc]
  refine add_le_add (FinSystem.strictMono_dimOf_sub_imp.monotone ((map_le_map _ _ _).trans (inf_le_inf lead.le ?_)))
    (FinSystem.strictMono_dimOf_sub_imp.monotone (inf_le_inf_left _ fun x hx => (mem_boxProd_one_iff_eq_gt_mem _ x).2 fun i => ?_))
  · rintro _ ⟨x, hx, rfl⟩
    rw [actOn_coordOf_add_one]
    exact (mem_boxProd_one_iff_eq_gt_mem _ x).1 hx 0
  · refine Fin.cases ?_ (fun i => (mem_boxProd_one_iff_eq_gt_mem _ x).1 hx.1 i.succ) i
    exact actOn_coordOf_add_one q x ▸ hx.2

theorem dimOf_le_sum_fin (q : ℕ) (X : ℕ → M.Sub Unit) :
    𝔟.dimOfEqBoxProd g q X ≤ ∑ i : Fin q, FinSystem.dimOf (M := M) (𝔟.eq20 (subZeroOne g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [dimOf_zero_eq_zero]
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (𝔟.dimOf_add_one_le_dimOf_eq_subZero hg q X).trans (add_le_add_right (ih _) _)

theorem dimOf_subZero_eq : FinSystem.dimOf (𝔟.eq20 (subZeroOne g)) = 𝔟.fn262 := by
  simpa [dimOfEqBoxProd, boxProd_eq_gt_top, 𝔟.dimOf_eq_mul hg] using (𝔟.dimOf_one_eq_dimOf hg fun _ => ⊤).symm

theorem dimOf_eq_sum_fin (q : ℕ) {X : ℕ → M.Sub Unit} (hX : ∀ i, X i = ⊥ ∨ ∀ j ≥ i, X j = ⊤) :
    𝔟.dimOfEqBoxProd g q X = ∑ i : Fin q, FinSystem.dimOf (M := M) (𝔟.eq20 (subZeroOne g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [dimOf_zero_eq_zero]
  | succ q ih =>
    rcases hX 0 with h | h
    · rw [𝔟.dimOf_add_one_eq_dimOf_eq_gt hg h, Fin.sum_univ_succ, ih fun i => (hX (i + 1)).imp_right fun h' j hj =>
        h' (j + 1) (by omega)]
      simp [h, FinSystem.dimOf_bot_sub_eq]
    · simp [dimOfEqBoxProd, h, boxProd_eq_gt_top, 𝔟.dimOf_eq_mul hg, 𝔟.dimOf_subZero_eq hg]

theorem innerFin_le_inner__indic (z : M.F) (q : ℕ) : 𝔟.inner_FinEqIndic g z q ≤ inner_ (RFiltration.indic (𝔟.eq20 (subZeroOne g))) z * q := by
  have const : ∀ (y : M.F) a, (SatIsSaturatedNamespace.const (𝔟.eq20 (subZeroOne g))).eqGtStep g q y a =
      ∑ i : Fin q, FinSystem.dimOf (M := M) (𝔟.eq20 (subZeroOne g) ⊓ y.step (a - (i : ℕ))) := fun y a => by
    rw [eqGtStep, dimOfEqBoxProd, const_eq_boxProd_eq_gt _ hg, boxProd_eq_boxProd_eq, dimOf_boxProd_eq_sum_dimOf]
  rw [← const_innerFin_eq_inner_ hg, innerFin_eq_sub, innerFin_eq_sub]
  refine integral_mono (integrable_eq_gt_eqGt_sub_eqGt _ g q z 0) (integrable_eq_gt_eqGt_sub_eqGt _ g q z 0) fun a => ?_
  simp only [const]
  refine sub_le_sub (𝔟.dimOf_le_sum_fin hg q fun i => z.step (a - i))
    (𝔟.dimOf_eq_sum_fin hg q (X := fun i => (0 : M.F).step (a - i)) fun i => ?_).ge
  rcases le_or_gt (a - i) 0 with h | h
  · exact .inr fun j hj => RFiltration.const_rFiltration_step_eq_top (by linarith [(Nat.cast_le (α := ℝ)).2 hj])
  · exact .inl (RFiltration.const_rFiltration_step_eq h)

theorem eqEq_le_inner_ (z : M.F) : 𝔟.eqEq3 g z ≤ inner_ (RFiltration.indic (𝔟.eq20 (subZeroOne g))) z := by
  refine le_of_tendsto (𝔟.tendsto_eq_gt_innerFin hg z) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  exact (div_le_iff₀ (by exact_mod_cast hq)).2 (𝔟.innerFin_le_inner__indic hg z q)

end SatIsSaturatedNamespace
end ProjLine
end CoreLib
