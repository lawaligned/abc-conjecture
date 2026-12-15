module

public import Arithmetic.CoreLib.ProjLine.MapEndLeAndAdd
import Arithmetic.CoreLib.ProjLine.StepLeBoxProdFin
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd
import Arithmetic.CoreLib.RFiltration.AverageEqZero

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone
namespace ProjLine
namespace ExistsFinFintypeEq
variable {K : Type} [Field K] {M : FinSystem.{0} K} {k : ℕ}

theorem theoremImp_average_eq_sum_average {J : Type} [Fintype J] (x : J → M.F) : (theoremImpStep x).average = ∑ j, (x j).average := by
  have one : theoremImpStep (fun _ : J => (RFiltration.const 1 : M.F)) = RFiltration.const 1 := RFiltration.ext (funext fun a => by
    change boxProd (fun _ => (RFiltration.const 1 : M.F).step a) = _
    simp only [RFiltration.const_rFiltration_step_eq_le_top_bot]
    split_ifs
    exacts [boxProd_eq_gt_top, boxProd_eq_gt_bot_sub_unit_eq])
  simpa only [one, RFiltration.inner__const_eq_mul, one_mul] using inner__theoremImp_eq_sum (fun _ => RFiltration.const 1) x

theorem totalOf_sub_fin_eq (q : ℕ) : totalOf (M.Sub (Fin q)) = q * M.totalOf :=
  (FinSystem.dimOf_top_sub_eq (M := M) (ι := Fin q)).trans (by rw [Fintype.card_fin])

theorem finEq_average_eq_finEq (z : M.F) (q : ℕ) : (finEqGtAuxDef z q).average = (finEqGtAuxDef (0 : M.F) q).average + q * z.average := by
  simp only [finEqGtAuxDef, theoremImp_average_eq_sum_average, RFiltration.aux_average_eq_average, RFiltration.zero_average_eq_zero, zero_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_comm]

theorem finEq_step_eq_boxProd_fin_eq_gt (z : M.F) (q : ℕ) (a : ℝ) : (finEqGtAuxDef z q).step a = boxProd fun i : Fin q => z.step (a - (i : ℕ)) := rfl

theorem finEq_aux_eq_finEq_aux (z : M.F) (c : ℝ) (q : ℕ) : finEqGtAuxDef (z.aux30 c) q = (finEqGtAuxDef z q).aux30 c :=
  RFiltration.ext (funext fun a => by simp only [finEq_step_eq_boxProd_fin_eq_gt, RFiltration.aux_step_eq_step_sub, sub_right_comm])

theorem smul_aux_eq_smul_aux {L : Type*} [ValLattice L] {t : ℝ≥0} (ht : t ≠ 0) (x : RFiltration L) (c : ℝ) :
    t • x.aux30 c = (t • x).aux30 (t * c) := RFiltration.ext (funext fun a => by
  rw [RFiltration.aux_step_eq_step_sub, RFiltration.smul_step_step ht, RFiltration.smul_step_step ht, RFiltration.aux_step_eq_step_sub, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)])

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

theorem average_eq_mul_average (c : Struct21 M) {p : K × K} (hp : p ≠ 0) (q : ℕ) : (c.fn125 g hg q).average = q * (c.eq20 p).average := by
  rw [RFiltration.average_eq_integral_step_sub_le_zero, RFiltration.average_eq_integral_step_sub_le_zero, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have h₁ : val ((c.fn125 g hg q).step a) = q * (c.step a).fn262 := (c.step a).dimOf_eq_mul hg q
  have h₂ : val ((c.eq20 p).step a) = (c.step a).fn262 := (c.step a).dimOf_eq3 hp
  simp only [h₁, h₂, totalOf_sub_fin_eq, mul_sub, mul_ite, mul_zero]
  rfl

include hg in
theorem fin_eq_gt_add_omega_mem_one (𝔟 : SatIsSaturatedNamespace M) {m n : ℕ} {y : Fin (m + n) → M.W} (hy : y ∈ (𝔟.fn125 g (m + n)).1)
    (h : ∀ i : Fin (m + n), (i : ℕ) < n → y i = 0) :
    (fun j : Fin m => y ⟨n + j, by omega⟩) ∈ (𝔟.fn125 g m).1 := by
  rw [← 𝔟.add_pullback_mulMatrix_pow hg m n, LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one]
  convert hy using 1
  funext r
  simp only [actOn_eq_sum_smul, mulMatrix, ← pow_add, coeff_X_pow]
  rcases lt_or_ge (r : ℕ) n with hr | hr
  · rw [h r hr]
    exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by omega), zero_smul]
  · rw [Finset.sum_eq_single ⟨r - n, by omega⟩ (fun j _ hj => ?_) (by simp)]
    · simp [Nat.add_sub_cancel' hr]
    · rw [ite_eq_right fun h' => hj (Fin.ext (by simp only; omega)), zero_smul]

variable [Infinite K] (D : Data2 M k) (hk : 2 ≤ k) (hoff : D.Pred49 (subZeroOne g)) {ξ : ℝ≥0} (hξ : (k : ℝ) - 2 ≤ ξ)
  (h0 : ξ ≠ 0)
include hk hoff hξ h0

theorem finEq_zero_inv_smul (q : ℕ) : finEqGtAuxDef (0 : M.F) q ⊞₂ ξ⁻¹ • D.eqGtTheoremPred.fn125 g hg q = finEqGtAuxDef (ξ⁻¹ • D.eqGtTheoremPred.eq20 (subZeroOne g)) q := by
  refine RFiltration.eq259 (fun a b y hy => ?_) ?_
  · obtain ⟨h₁, h₂⟩ := hy
    rw [RFiltration.smul_step_step (inv_ne_zero h0)] at h₂
    have low : ∀ i : Fin q, ((i : ℕ) : ℝ) < a → y i = 0 := fun i hi => by
      have := (mem_boxProd_one_iff_eq_gt_mem (fun i : Fin q => (0 : M.F).step (a - (i : ℕ))) y).1 h₁ i
      rw [RFiltration.zero_rFiltration_step_zero, ite_eq_right (by linarith)] at this
      exact congrFun this ()
    refine (mem_boxProd_one_iff_eq_gt_mem (fun i : Fin q => (ξ⁻¹ • D.eqGtTheoremPred.eq20 (subZeroOne g)).step (a + b - (i : ℕ))) y).2 fun i => ?_
    rcases lt_or_ge (i : ℕ) ⌈a⌉₊ with hi | hi
    · rw [low i (Nat.lt_ceil.1 hi)]
      exact zero_mem _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans i.2.le)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    have tail := step_le_boxProd_fin D hk hg hoff _ m (fin_eq_gt_add_omega_mem_one hg _ h₂ fun i hi => low i (Nat.lt_ceil.1 hi))
    have := (mem_boxProd_one_iff_eq_gt_mem _ _).1 tail ⟨j, by omega⟩
    simp only [← hj, Fin.eta] at this
    rw [RFiltration.smul_step_step (inv_ne_zero h0)]
    refine (D.eqGtTheoremPred.eq20 (subZeroOne g)).anti ?_ this
    rw [NNReal.coe_inv, div_inv_eq_mul, div_inv_eq_mul, hj, Nat.cast_add]
    nlinarith [Nat.le_ceil a, ξ.coe_nonneg, mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg j)]
  · rw [finEq_average_eq_finEq, RFiltration.smul_average_eq_mul, RFiltration.smul_average_eq_mul, average_eq_mul_average hg _ hoff.1, mul_left_comm]

theorem inner__div_le_inner_ (q : ℕ) (y : RFiltration (M.Sub (Fin q))) : inner_ (D.eqGtTheoremPred.fn125 g hg q) y / ξ ≤
    inner_ (finEqGtAuxDef (ξ⁻¹ • D.eqGtTheoremPred.eq20 (subZeroOne g)) q) y - inner_ (finEqGtAuxDef (0 : M.F) q) y := by
  have := inner__add_inner__inner_ y (finEqGtAuxDef (0 : M.F) q) (ξ⁻¹ • D.eqGtTheoremPred.fn125 g hg q)
  rw [finEq_zero_inv_smul hg D hk hoff hξ h0, inner__smul_eq_mul_inner_2, NNReal.coe_inv, ← div_eq_inv_mul] at this
  simp only [inner__eq_inner_ _ y]
  linarith

include hg in
theorem limUnder_div_le_eqEq_inv_smul_subZero (c : Struct21 M) : D.eqGtTheoremPred.limUnderCofiniteEq c / ξ ≤ c.eqEq3 g (ξ⁻¹ • D.eqGtTheoremPred.eq20 (subZeroOne g)) := by
  refine ge_of_tendsto (c.tendsto_eq_gt14 hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  rw [le_div_iff₀ (Nat.cast_pos.2 hq), div_mul_eq_mul_div, mul_comm]
  exact (div_le_div_of_nonneg_right (D.eqGtTheoremPred.mul_limUnder_le_inner_ hg c q) ξ.coe_nonneg).trans (inner__div_le_inner_ hg D hk hoff hξ h0 q _)

include hg in
theorem nrm_subZero_average_pow (hM : M.totalOf = 1) (z : M.F) :
    nrm (D.eqGtTheoremPred.eq20 (subZeroOne g)).average2 ^ 2 / ξ - dist z.average2 (ξ⁻¹ • (D.eqGtTheoremPred.eq20 (subZeroOne g)).average2) * nrm (D.eqGtTheoremPred.eq20 (subZeroOne g)).average2
      + z.average * (D.eqGtTheoremPred.eq20 (subZeroOne g)).average ≤ D.eqGtTheoremPred.eqEq3 g z := by
  refine ge_of_tendsto (D.eqGtTheoremPred.tendsto_eq_gt14 hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  have key := inner__div_le_inner_ hg D hk hoff hξ h0 q ((D.eqGtTheoremPred.fn125 g hg q).aux30 (-(D.eqGtTheoremPred.eq20 (subZeroOne g)).average))
  have mulAddPowMul2 := average_eq_mul_average hg D.eqGtTheoremPred hoff.1 q
  have h6 := D.eqGtTheoremPred.nrm_pow_eq_mul2 hg q
  rw [D.eqGtTheoremPred.limUnder_eq_nrm_pow hoff.1] at h6
  set h := D.eqGtTheoremPred.eq20 (subZeroOne g)
  set H := D.eqGtTheoremPred.fn125 g hg q
  have m0 : (H.aux30 (-h.average)).average = 0 := by rw [RFiltration.aux_average_eq_average, mulAddPowMul2, totalOf_sub_fin_eq, hM]; ring
  have h8 : inner_ H (H.aux30 (-h.average)) = q * nrm h.average2 ^ 2 := by
    rw [RFiltration.inner__aux_eq_inner__add_mul_average, inner__eq_nrm_pow2, h6, mulAddPowMul2, RFiltration.nrm_average_pow_eq (L := M.Sub Unit) hM]; ring
  have n0 : nrm (H.aux30 (-h.average)) ^ 2 = q * nrm h.average2 ^ 2 := by
    rw [← inner__eq_nrm_pow2, RFiltration.inner__aux_eq_inner_, m0, h8, mul_zero, add_zero]
  have subLe := inner__sub_inner__le_nrm_mul_dist (H.aux30 (-h.average)) (finEqGtAuxDef (ξ⁻¹ • h.average2) q) (finEqGtAuxDef z.average2 q)
  have bound : nrm (H.aux30 (-h.average)) * dist (finEqGtAuxDef (ξ⁻¹ • h.average2) q) (finEqGtAuxDef z.average2 q) =
      q * (dist z.average2 (ξ⁻¹ • h.average2) * nrm h.average2) := by
    refine (sq_eq_sq₀ (mul_nonneg (zero_le_nrm _) dist_nonneg)
      (mul_nonneg q.cast_nonneg (mul_nonneg dist_nonneg (zero_le_nrm _)))).1 ?_
    rw [mul_pow, n0, dist_finEq_pow_eq, dist_comm]; ring
  have e₁ : inner_ (H.aux30 (-h.average)) (finEqGtAuxDef (ξ⁻¹ • h.average2) q) = inner_ (finEqGtAuxDef (ξ⁻¹ • h) q) (H.aux30 (-h.average)) := by
    rw [RFiltration.average2, smul_aux_eq_smul_aux (inv_ne_zero h0), finEq_aux_eq_finEq_aux, RFiltration.inner__aux_eq_inner__add_mul_average, m0, mul_zero, add_zero,
      inner__eq_inner_]
  have e₂ : inner_ (H.aux30 (-h.average)) (finEqGtAuxDef z.average2 q) = inner_ (finEqGtAuxDef z q) H - h.average * (finEqGtAuxDef z q).average := by
    rw [RFiltration.average2, finEq_aux_eq_finEq_aux, RFiltration.inner__aux_eq_inner__add_mul_average, m0, mul_zero, add_zero, RFiltration.inner__aux_eq_inner_, inner__eq_inner_]; ring
  rw [bound, e₁, e₂, finEq_average_eq_finEq] at subLe
  rw [h8, RFiltration.inner__aux_eq_inner__add_mul_average (finEqGtAuxDef 0 q), mul_div_assoc] at key
  rw [le_div_iff₀ (Nat.cast_pos.2 hq)]
  linarith

end ExistsFinFintypeEq
end ProjLine
end CoreLib
