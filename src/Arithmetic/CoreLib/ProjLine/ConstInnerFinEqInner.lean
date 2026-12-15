module

public import Arithmetic.CoreLib.ProjLine.InnerFinEqIndic
public import Arithmetic.CoreLib.ProjLine.PullDimOfPtMatrixMul

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem geodPt_theoremImp_eq_theoremImp {J : Type} [Fintype J] (x y : J → M.F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    geodPt (theoremImpStep x) (theoremImpStep y) t = theoremImpStep fun j => geodPt (x j) (y j) t := by
  simp only [geodPt_eq_one_sub_toNNReal_smul_toNNReal _ _ ht, smul_theoremImp_eq_theoremImp, theoremImp_eq_theoremImp_eq]

theorem finEq_aux_eq_finEq_aux (z : M.F) (a : ℝ) (q : ℕ) : finEqGtAuxDef (z.aux30 a) q = (finEqGtAuxDef z q).aux30 a := by
  ext1
  funext b
  simp only [RFiltration.aux_step_eq_step_sub, finEq_step_eq_boxProd_fin_eq_gt, sub_right_comm]

namespace SatIsSaturatedNamespace
variable (𝔟 s3 : SatIsSaturatedNamespace M) {g : Matrix (Fin 2) (Fin 2) K}

theorem innerFin_aux_eq_innerFin (hg : g.det ≠ 0) (z : M.F) (a : ℝ) (q : ℕ) :
    𝔟.inner_FinEqIndic g (z.aux30 a) q = 𝔟.inner_FinEqIndic g z q + a * 𝔟.fn262 * q := by
  rw [inner_FinEqIndic, inner_FinEqIndic, finEq_aux_eq_finEq_aux, RFiltration.inner__aux_eq_inner_, RFiltration.indic_average_eq, FinSystem.eq_dimOf, 𝔟.dimOf_eq_mul hg]
  ring

theorem const_innerFin_eq_inner_ (hg : g.det ≠ 0) (S : M.Sub Unit) (z : M.F) (q : ℕ) :
    (const S).inner_FinEqIndic g z q = inner_ (RFiltration.indic S) z * q := by
  rw [inner_FinEqIndic, const_eq_boxProd_eq_gt S hg, indic_boxProd_eq_theoremImp, finEqGtAuxDef, finEqGtAuxDef, inner__theoremImp_eq_sum, inner__theoremImp_eq_sum, ← Finset.sum_sub_distrib]
  simp [RFiltration.inner__aux_eq_inner_, inner__eq_inner_ z, mul_comm]

theorem eqGt_le_eqGt4 (q : ℕ) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (a : ℝ) :
    𝔟.eqGtStep g q z a ≤ 𝔟.eqGtStep g q z' a :=
  FinSystem.strictMono_dimOf_sub_imp.monotone (inf_le_inf_left _ (boxProd_le_boxProd fun _ => h _))

theorem innerFin_le_innerFin {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) : 𝔟.inner_FinEqIndic g z q ≤ 𝔟.inner_FinEqIndic g z' q := by
  rw [← sub_nonneg, innerFin_sub_innerFin_eq]
  exact integral_nonneg fun a => sub_nonneg.2 (𝔟.eqGt_le_eqGt4 q h a)

theorem innerFin_sub_innerFin_le (h6 : s3 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) :
    s3.inner_FinEqIndic g z' q - s3.inner_FinEqIndic g z q ≤ 𝔟.inner_FinEqIndic g z' q - 𝔟.inner_FinEqIndic g z q := by
  rw [innerFin_sub_innerFin_eq, innerFin_sub_innerFin_eq]
  refine integral_mono (s3.integrable_eq_gt_eqGt_sub_eqGt g q z' z) (𝔟.integrable_eq_gt_eqGt_sub_eqGt g q z' z) fun a => ?_
  have le := ModularVal.rel_le_rel7 (inf_le_inf_left (𝔟.fn125 g q) ((boxProd_le_boxProd fun _ => h _ :
    (finEqGtAuxDef z q).step a ≤ (finEqGtAuxDef z' q).step a))) (s3.fn125 g q)
  simp only [ModularVal.rel, inf_right_comm _ _ (s3.fn125 g q), inf_eq_right.2 (le239 h6 g q)] at le
  exact sub_le_sub_iff.2 ((add_comm _ _).trans_le (sub_le_sub_iff.1 le))

theorem innerFin_eq_innerFin {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (z : M.F) (q : ℕ) : 𝔟.inner_FinEqIndic g' z q = 𝔟.inner_FinEqIndic g z q := by
  have step : ∀ (y : M.F) b, 𝔟.eqGtStep g' q y b = 𝔟.eqGtStep g q y b := fun y b =>
    𝔟.dimOf_eq_dimOf hg hg' h q fun i j hij => y.anti (sub_le_sub_left (Nat.cast_le.2 hij) b)
  simp only [innerFin_eq_sub, step]

theorem innerFin_eq_innerFin2 {N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A) (z : M.F) (q : ℕ) :
    (𝔟.hom φ).inner_FinEqIndic g (FinSystem.fn101 φ hφ z) q = 𝔟.inner_FinEqIndic g z q := by
  have step : ∀ (y : M.F) b, (𝔟.hom φ).eqGtStep g q (FinSystem.fn101 φ hφ y) b = 𝔟.eqGtStep g q y b := fun y b =>
    𝔟.dimOf_eq_gt_app φ hφ g q fun i => y.step (b - i)
  have zero : (0 : N.F) = FinSystem.fn101 φ hφ 0 := (RFiltration.pushforward_const_eq_const _ _ _ 0).symm
  simp only [innerFin_eq_sub, zero, step]

theorem pull_eqGt_ptMatrix_mul (Λ : Struct34 K) (s : OnePoint K) (m : ℕ) (z : M.F) (a : ℝ) :
    (𝔟.pull Λ).eqGtStep (ptMatrix s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a =
      ∑ r : Fin Λ.q, 𝔟.eqGtStep (ptMatrix (Λ.up 1 s)) m z ((a - (r : ℕ)) / Λ.q) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [eqGtStep, pull_dimOf_ptMatrix_mul]
  refine Finset.sum_congr rfl fun r _ => congrArg _ (funext fun j => ?_)
  rw [RFiltration.smul_step_step (by exact_mod_cast Λ.q_pos.ne')]
  congr 1
  push_cast
  field_simp
  ring

theorem pull_innerFin_ptMatrix_ge (Λ : Struct34 K) (s : OnePoint K) (m : ℕ) (z : M.F) :
    (𝔟.pull Λ).inner_FinEqIndic (ptMatrix s) ((Λ.q : ℝ≥0) • z) (Λ.q * m) =
      Λ.q * (Λ.q * 𝔟.inner_FinEqIndic (ptMatrix (Λ.up 1 s)) z m) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  have int := 𝔟.integrable_eq_gt_eqGt_sub_eqGt (ptMatrix (Λ.up 1 s)) m z 0
  rw [innerFin_eq_sub, ← MetricCone.smul_zero_eq_zero (X := M.F) (Λ.q : ℝ≥0)]
  simp only [pull_eqGt_ptMatrix_mul, ← Finset.sum_sub_distrib]
  rw [integral_finsetSum _ fun (r : Fin Λ.q) _ => (int.comp_div hq).comp_sub_right (r : ℕ),
    Finset.sum_congr rfl fun (r : Fin Λ.q) _ => (integral_sub_right_eq_self (fun a =>
      𝔟.eqGtStep (ptMatrix (Λ.up 1 s)) m z (a / Λ.q) - 𝔟.eqGtStep (ptMatrix (Λ.up 1 s)) m 0 (a / Λ.q)) (r : ℕ)),
    Measure.integral_comp_div fun a => 𝔟.eqGtStep (ptMatrix (Λ.up 1 s)) m z a - 𝔟.eqGtStep (ptMatrix (Λ.up 1 s)) m 0 a,
    ← innerFin_eq_sub]
  simp

theorem eqEq_eq_eqEq_add {N : FinSystem.{0} K} {𝔠 : SatIsSaturatedNamespace N} {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) {z : M.F} {z' : N.F} {m : ℝ} (h : ∀ q, 𝔠.inner_FinEqIndic g' z' q = 𝔟.inner_FinEqIndic g z q + m * q) :
    𝔠.eqEq3 g' z' = 𝔟.eqEq3 g z + m := by
  refine tendsto_nhds_unique (𝔠.tendsto_eq_gt_innerFin hg' z') (((𝔟.tendsto_eq_gt_innerFin hg z).add_const m).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [h, add_div, mul_div_cancel_right₀ _ (by positivity)]

theorem le_totalOf : 𝔟.fn262 ≤ M.totalOf := by
  rw [← 𝔟.dimOf_eq3 (p := (1, 0)) (by simp)]
  exact FinSystem.strictMono_dimOf_sub_imp.monotone le_top

end SatIsSaturatedNamespace
end ProjLine
end CoreLib
