module

public import Arithmetic.CoreLib.ModP.DistLeMulAddMulSqrtBinEntropy
public import Arithmetic.CoreLib.ModP.IntegralStepNeAndIntegralStep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.FintypeZeroIsValidImp
open MetricCone

section Struct21
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem stepSub {z : M.F} {R : ℕ} (h : ProjLine.IntegralIn z R) : StepSubEq z R := by
  refine ⟨h.2.1, fun a ha => le_bot_iff.1 ?_⟩
  have : ((R : ℤ) : ℝ) + 1 ≤ (⌈a⌉ : ℤ) := by exact_mod_cast Int.lt_ceil.2 (show ((R : ℤ) : ℝ) < a by simpa using ha)
  rw [h.1 a, ← h.2.2]
  exact z.anti (by simpa using this)

theorem dist_le_dist_aux_add_one (hM : M.totalOf = 1) (R : ℕ) (z : M.F) : dist z (ProjLine.fn54 R z) ≤ dist z (z.aux11 R) + 1 := by
  have hm : totalOf (M.Sub Unit) = 1 := hM
  refine (dist_triangle _ (z.aux11 R) _).trans (add_le_add le_rfl ?_)
  simpa [hm, ProjLine.fn54] using RFiltration.dist_aux_le_mul_sqrt_totalOf (θ := 0) one_pos (z.aux11 R)

def eqEq20 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (R : ℕ) (z : Fin k → M.F) : ProjLine.Data2 M k where
  g v := ProjLine.ptMatrix (c v : OnePoint K)
  det v := ptMatrix_onePoint_det_ne (c v)
  field16 := pairwise_eq_gt_ptMatrix h
  z v := ProjLine.fn54 R (z v)
  R _ := R
  int v := ProjLine.integralIn10 R (z v)

variable [Infinite K] {hM : M.totalOf = 1}

theorem le_eqAdd_pow_div (hM : M.totalOf = 1) {k : ℕ} (D : ProjLine.Data2 M k) : D.eqGtTheoremPred.fn179 ≤ (D.eq_add : ℝ) ^ 2 / 4 := by
  have pt : ((0, 1) : K × K) ≠ 0 := by simp
  set N := nrm (D.eqGtTheoremPred.eq20 (0, 1))
  have fib : ∀ p ≠ 0, nrm (D.eqGtTheoremPred.eq20 p) = N := fun p hp => by
    rw [← sq_eq_sq₀ (zero_le_nrm _) (zero_le_nrm _), ← D.eqGtTheoremPred.limUnder_eq_nrm_pow hp, ← D.eqGtTheoremPred.limUnder_eq_nrm_pow pt]
  have con : ∀ v, D.eqGtTheoremPred.sub3 (D.g v) (D.z v) (D.R v) ≤ D.R v * N := fun v => by
    have ne : ((-D.g v 0 1, D.g v 0 0) : K × K) ≠ 0 := fun e => D.det v <| by
      rw [Prod.mk_eq_zero, neg_eq_zero] at e
      rw [Matrix.det_fin_two, e.1, e.2, zero_mul, zero_mul, sub_zero]
    refine (ProjLine.limUnder_cofinite_eq_gt (D.det v) D.eqGtTheoremPred _ _ (D.int v)).2.trans ((le_abs_self _).trans ((abs_inner__abs_le_nrm_mul_nrm _ _).trans ?_))
    rw [fib _ ne]
    exact mul_le_mul_of_nonneg_right ((stepSub (D.int v)).nrm_le2 hM).1 (zero_le_nrm _)
  have sum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => con v
  have deg := D.sum_eqGt_eq_limUnder
  rw [ProjLine.Data2.sum3, D.eqGtTheoremPred.limUnder_eq_nrm_pow pt] at deg
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← ProjLine.Data2.eq_add] at sum
  nlinarith [sq_nonneg (D.eq_add - 2 * N)]

theorem pushforwardDef_eq_one_and (L : ValLatticeTotalOfEq M hM) {k : ℕ} (D : ProjLine.Data2 M k) : ∃ h : RFiltration L.S,
    (∀ s, L.pushforwardDefRFiltration s h = D.eqGtTheoremPred.eq20 (s, 1)) ∧ StepSubEq h D.eq_add ∧ L.integralStepTheorem h ≠ ∞ ∧ (L.integralStepTheorem h).toReal ≤ (D.eq_add : ℝ) ^ 2 / 4 := by
  obtain ⟨h, ev, dg, -⟩ := L.hn D
  have fib : ∀ s, L.pushforwardDefRFiltration s h = D.eqGtTheoremPred.eq20 (s, 1) := fun s => RFiltration.ext (funext (ev s))
  refine ⟨h, fib, (L.stepSub_pushforwardDef_iff_stepSub 0).1 ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top dg, ?_⟩
  · rw [fib]
    exact stepSub (D.integralIn13 (by simp))
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (dg.trans (ENNReal.ofReal_le_ofReal (le_eqAdd_pow_div hM D)))
end Struct21

theorem stepSub_and_integralStep_ne {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {hM : M.totalOf = 1} (L : ValLatticeTotalOfEq M hM) (p : ℕ)
    [Fact p.Prime] [CharP K p] [PerfectRing K p] {k : ℕ} (hk : 0 < k)
    (hc : Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ)) : K)) (Φ : ℤ → M.F) (R : ℕ) {β τ : ℝ}
    (clip : ∀ s, dist (Φ s) ((Φ s).aux11 R) ≤ τ)
    (hβ : ∀ s, dist (eqGt5 p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s) ≤ k * β) :
    ∃ χ : RFiltration L.S, StepSubEq χ R ∧ L.integralStepTheorem χ ≠ ∞ ∧ (L.integralStepTheorem χ).toReal ≤ k * R ^ 2 / 4 ∧
      ∀ s : ℤ, dist (L.pushforwardDefRFiltration (s : K) χ) (Φ s) ≤ τ + 1 + β := by
  have pos : (0 : ℝ) < k := by exact_mod_cast hk
  set D := eqEq20 _ hc R fun v : Fin k => Φ (v : ℕ)
  have eq_add : (D.eq_add : ℝ) = k * R := by simp [ProjLine.Data2.eq_add, D, eqEq20]
  obtain ⟨h, fib, range, fin, dg⟩ := pushforwardDef_eq_one_and L D
  refine ⟨(k : ℝ≥0)⁻¹ • h, ?_, ?_, ?_, fun s => ?_⟩
  · simpa [eq_add, pos.ne'] using range.smul (k : ℝ≥0)⁻¹
  · rw [L.integralStep_smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin
  · rw [L.integralStep_smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    exact dg.trans_eq (by rw [eq_add]; ring)
  · have subLe : dist (eqGt5 p (fun v : Fin k => (v : ℕ)) D.z s) (eqGt5 p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ≤
        k * (τ + 1) := by
      refine (dist_eqGt_le_sum_dist p hc _ _ s).trans ((Finset.sum_le_card_nsmul _ _ (τ + 1) fun v _ => ?_).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      rw [dist_comm]
      exact (dist_le_dist_aux_add_one hM R _).trans (add_le_add_left (clip _) 1)
    have h6 : Φ s = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • Φ s := by
      rw [← mul_smul, inv_mul_cancel₀ (by exact_mod_cast hk.ne'), one_smul]
    rw [L.pushforwardDef_smul_eq_smul, fib, ← eqGt_eq_one2 p hc hM D (fun _ => rfl) s, h6, MetricCone.dist_smul_eq_mul_dist, NNReal.coe_inv,
      NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    linarith [dist_triangle (eqGt5 p (fun v : Fin k => (v : ℕ)) D.z s)
      (eqGt5 p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s), hβ s]

end CoreLib.ModP.FintypeZeroIsValidImp
