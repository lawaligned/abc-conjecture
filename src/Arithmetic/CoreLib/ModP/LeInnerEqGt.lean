module

public import Arithmetic.CoreLib.ProjLine.SumInsertEqEqEq
public import Arithmetic.CoreLib.ModP.FrobLimitEqGtSmul
import Arithmetic.CoreLib.RFiltration.DistAuxEqDist

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine
namespace NSAddOneEq
variable {K : Type} [Field K] {M : FinSystem.{0} K} (Λ : Struct34 K)

def fn225 (f : ℕ) (x : bool2 M) : bool2 M := (Λ.Q f)⁻¹ • fn54 (f * Λ.q ^ f) (Λ.Q f • x)

theorem smul_eq_smul21 (f : ℕ) (x : bool2 M) : Λ.Q f • fn225 Λ f x = fn54 (f * Λ.q ^ f) (Λ.Q f • x) := by
  rw [fn225, ← mul_smul, mul_inv_cancel₀ (Λ.zero_lt26 f).ne', one_smul]

theorem dist_le_sqrt_add_dist (f : ℕ) (x : bool2 M) : dist (fn225 Λ f x) x ≤ √M.totalOf / Λ.Q f + dist (x.aux11 f) x := by
  have Q := (Λ.zero_lt26 f).ne'
  have clip : (Λ.Q f • x).aux11 (f * Λ.q ^ f : ℕ) = Λ.Q f • x.aux11 f := by
    rw [← RFiltration.smul_aux_mul_eq Q, Struct34.Q, Nat.cast_mul, mul_comm]
  have round := RFiltration.dist_aux_le_mul_sqrt_totalOf (θ := 0) one_pos (Λ.Q f • x.aux11 f)
  refine (dist_triangle _ (x.aux11 f) _).trans (add_le_add_left ?_ _)
  rw [le_div_iff₀' (NNReal.coe_pos.2 (Λ.zero_lt26 f)), ← MetricCone.dist_smul_eq_mul_dist, smul_eq_smul21, fn54, clip, dist_comm]
  exact round.trans_eq (one_mul _)

theorem tendsto_atTop4 (hq : 1 < Λ.q) (x : bool2 M) : Tendsto (fn225 Λ · x) atTop (𝓝 x) := by
  have Q : Tendsto (fun f => (Λ.Q f : ℝ)) atTop atTop := by
    simpa only [Struct34.Q, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast] using
      tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast (α := ℝ).2 hq)
  have clip := tendsto_iff_dist_tendsto_zero.1 ((RFiltration.tendsto_eq_gt_aux_atTop x).comp tendsto_natCast_atTop_atTop)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (dist_le_sqrt_add_dist Λ · x) ?_)
  simpa using (Q.const_div_atTop √M.totalOf).add clip

variable [Infinite K] (N : Finset (OnePoint K)) (z : OnePoint K → bool2 M)

def fn277 (f : ℕ) : DefEqEq Λ M := (Λ.Q f)⁻¹ • (eqGtSmulEq Λ N z f).eqGtTheoremPred.projLineCoreLib Λ f

theorem eq_invSmul (f : ℕ) (s : OnePoint K) : (fn277 Λ N z f).eq20 s = invSmulEqGt Λ N z s f := by
  rw [fn277, DefEqEq.smul_eq_smul38, Struct21.projLine_eq_pointOf, invSmulEqGt]

theorem leInner_eq_gt (f : ℕ) : DefEqEq.LeInner_ N (fun v => fn225 Λ f (z v)) (fn277 Λ N z f) := by
  classical
  refine ProjLine.NSAddOneEq.leInner2 f ?_
  have e : Λ.Q f • DefEqEq.frobIter^[f] (fn277 Λ N z f) = (eqGtSmulEq Λ N z f).eqGtTheoremPred.projLineCoreLib Λ 0 := DefEqEq.eq454 _ _ fun s => by
    rw [DefEqEq.smul_eq_smul38, ProjLine.NSAddOneEq.frobIter_pow_eq, eq_invSmul, invSmulEqGt, ← mul_smul, mul_inv_cancel₀ (Λ.zero_lt26 f).ne', one_smul,
      Λ.eq192, Struct21.projLine_eq_pointOf, Λ.zero_eq4]
  rw [e]
  refine Data2.leInner_zero _ Λ _ _ (fun v => ((N.image (Λ.fn21 f)).equivFin.symm v).1) (fun v => ⟨fun fn94 => ?_, ?_⟩)
    (fun v => (ptMatrix_zero_mul_pointOf _ _).2 rfl) fun v => (smul_eq_smul21 ..).symm
  · exact ⟨(N.image (Λ.fn21 f)).equivFin ⟨v, fn94⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact Subtype.prop _

omit [Infinite K] in
theorem subZero_ptMatrix_eq (c : Struct21 M) (s : OnePoint K) : c.eq20 (subZeroOne (ptMatrix s)) = c.eq20 (pointOf s) := by
  rcases subZero_ptMatrix_eq_pointOf s with e | e
  · rw [e]
  · refine RFiltration.ext (funext fun a => ?_)
    rw [e, ← neg_one_smul K]
    exact (c.step a).smul_eq_smul38 _ (neg_ne_zero.2 one_ne_zero)

omit [Infinite K] in
theorem eqGt_pred_subZero_ptMatrix {s : OnePoint K} (hs : s ∉ N) (f : ℕ) :
    (eqGtSmulEq Λ N z f).Pred49 (subZeroOne (ptMatrix (Λ.fn21 f s))) := by
  classical
  have off : (eqGtSmulEq Λ N z f).Pred49 (pointOf (Λ.fn21 f s)) := ⟨ne_zero34 _, fun v h => hs <| by
    obtain ⟨w, hw, e⟩ := Finset.mem_image.1 ((N.image (Λ.fn21 f)).equivFin.symm v).2
    exact ProjLine.NSAddOneEq.injective11 f (e.trans ((ptMatrix_zero_mul_pointOf _ _).1 h)) ▸ hw⟩
  rcases subZero_ptMatrix_eq_pointOf (Λ.fn21 f s) with e | e <;> rw [e]
  · exact off
  · refine ⟨neg_ne_zero.2 off.1, fun v h => off.2 v ?_⟩
    simp only [Data2.mulSum, Prod.fst_neg, Prod.snd_neg] at h ⊢
    linear_combination -h

theorem inner__projLine_div_le (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (f : ℕ) (c : Struct21 M) :
    inner_ (fn277 Λ N z f) (c.projLineCoreLib Λ f) / ξ ≤ DefEqEq.eqEq3 s (ξ⁻¹ • invSmulEqGt Λ N z s f) (c.projLineCoreLib Λ f) := by
  classical
  have card : (N.image (Λ.fn21 f)).card = N.card := Finset.card_image_of_injective N (ProjLine.NSAddOneEq.injective11 f)
  have fn82 := limUnder_div_le_eqEq_inv_smul_subZero (eqGtSmulEq Λ N z f) (by convert card ▸ h2) (by rw [ptMatrix_det_eq_one]; exact one_ne_zero)
    (eqGt_pred_subZero_ptMatrix Λ N z hs f) ξ (by convert card ▸ hξ) h0 c
  rw [subZero_ptMatrix_eq] at fn82
  rw [fn277, inner__smul_eq_mul_inner_, Struct21.inner__projLine_eq_limUnder, Struct21.eqEq_projLine_eq_eqEq, invSmulEqGt, smul_comm, ← mul_smul (Λ.Q f),
    mul_inv_cancel₀ (Λ.zero_lt26 f).ne', one_smul, mul_div_assoc, NNReal.coe_inv, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right fn82 (Λ.Q f).coe_nonneg

theorem tendsto_atTop_and_tendsto (η : DefEqEq Λ M) : ∃ (f : ℕ → ℕ) (c : ℕ → Struct21 M), Tendsto f atTop atTop ∧
    Tendsto (fun n => (c n).projLineCoreLib Λ (f n)) atTop (𝓝 η) := by
  choose f hf c _ imp2 _ using fun n : ℕ => η.and14 η (Nat.one_div_pos_of_nat (n := n)) n
  refine ⟨f, c, tendsto_atTop_mono hf tendsto_id, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (imp2 n))
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem inner__div_le_eqEq {h : DefEqEq Λ M} (hh : Tendsto (fn277 Λ N z) atTop (𝓝 h)) (h2 : 2 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) {x : bool2 M} (hx : Tendsto (invSmulEqGt Λ N z s) atTop (𝓝 x)) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0) (η : DefEqEq Λ M) : inner_ h η / ξ ≤ DefEqEq.eqEq3 s (ξ⁻¹ • x) η := by
  obtain ⟨f, c, hf, hc⟩ := tendsto_atTop_and_tendsto Λ η
  have fn225 : Tendsto (fun n => ξ⁻¹ • invSmulEqGt Λ N z s (f n)) atTop (𝓝 (ξ⁻¹ • x)) :=
    Tendsto.comp (g := fun p : ℝ≥0 × bool2 M => p.1 • p.2) (MetricCone.continuous_ge_zero_eq_gt_one_smul.tendsto (ξ⁻¹, x))
      (tendsto_const_nhds.prodMk_nhds (hx.comp hf))
  exact le_of_tendsto_of_tendsto' ((ProjLine.NSAddOneEq.tendsto_eq_gt_inner__inner_ (hh.comp hf) hc).div_const _) (ProjLine.NSAddOneEq.tendsto_eq_gt14 s fn225 hc)
    fun n => inner__projLine_div_le Λ N z h2 hs hξ h0 (f n) (c n)

end NSAddOneEq
end CoreLib.ModP
