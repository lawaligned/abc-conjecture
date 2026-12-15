module

public import Arithmetic.CoreLib.ProjLine.StepEqTheoremPred
import Arithmetic.CoreLib.ProjLine.StepMapEndLeStep
import Arithmetic.CoreLib.ProjLine.AuxMulStepMapEnd
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd
import Arithmetic.CoreLib.RFiltration.AverageEqAverageAddAverage

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {k : ℕ}

theorem step_add_sum_eq {k' : ℕ} (D : Data2 M k) (D' : Data2 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).aux30 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (a : ℝ) : D'.eqGtTheoremPred.step (a + (∑ v, q v : ℤ)) = D.eqGtTheoremPred.step a := by
  let R : Fin k → ℕ := fun v => D.R v + 2 * (q v).natAbs
  let R' : Fin k' → ℕ := Function.extend e (fun v => (R v + q v).toNat) 0
  have hR : ∀ v, (R' (e v) : ℤ) = R v + q v := fun v => by
    simp only [R', R, e.injective.extend_apply]
    omega
  have h6 : ∀ w ∉ Set.range e, R' w = 0 := fun w hw => Function.extend_apply' _ _ _ hw
  have int : ∀ v, IntegralIn (D.z v) (R v) := fun v => (D.int v).mono le_self_add
  have integralIn2 : ∀ w, IntegralIn (D'.z w) (R' w) := fun w => by
    by_cases hw : w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      have := hR v
      rw [hz]
      exact ((D.int v).aux30 (q v)).mono (by simp only [R] at this; omega)
    · rw [h0 w hw, h6 w hw]
      exact IntegralIn.trivObj
  have sum : ((∑ w, R' w : ℕ) : ℤ) = (∑ v, R v : ℕ) + ∑ v, q v := by
    rw [← Fintype.sum_of_injective e e.injective (fun v => R' (e v)) R' h6 fun _ => rfl]
    simp only [Nat.cast_sum, hR, Finset.sum_add_distrib]
  rw [← NSActOnEq.eqInt_step_eq_step D R int, ← NSActOnEq.eqInt_step_eq_step D' R' integralIn2]
  exact NSActOnEq.step_add_eq_step (NSActOnEq.eq326 (D := NSActOnEq.eqIntEq D R int) (D' := NSActOnEq.eqIntEq D' R' integralIn2) hg hz h0 hR h6) sum a
theorem smul_eq_aux_sum {k' : ℕ} (D : Data2 M k) (D' : Data2 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).aux30 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) (c : K) (hc : c ≠ 0) :
    D'.eqGtTheoremPred.eq20 (c • p) = (D.eqGtTheoremPred.eq20 p).aux30 (∑ v, q v : ℤ) := by
  refine RFiltration.ext (funext fun a => ?_)
  change (D'.eqGtTheoremPred.step a).eq20 (c • p) = (D.eqGtTheoremPred.step (a - (∑ v, q v : ℤ))).eq20 p
  rw [SatIsSaturatedNamespace.smul_eq_smul38 _ p hc, ← ProjLine.step_add_sum_eq D D' e q hg hz h0, sub_add_cancel]
theorem step_le_step8 (D D' : Data2 M k) (hg : D.g = D'.g) (hz : ∀ v a, (D.z v).step a ≤ (D'.z v).step a) (a : ℝ) :
    D.eqGtTheoremPred.step a ≤ D'.eqGtTheoremPred.step a := fun e => by
  simpa only [LatticeSystem.Sub.mapEnd_one_eq] using
    NSActOnEq.step_mapEnd_le_step (f := 1) hg.symm (fun v b => (LatticeSystem.Sub.mapEnd_one_eq _).trans_le (hz v b)) a e
theorem step_eq_step10 (D D' : Data2 M k) (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (a : ℝ) :
    D'.eqGtTheoremPred.step a = (D.eqGtTheoremPred.step a).fn217 γ := by
  have int : ∀ v, IntegralIn (D'.z v) (D.R v) := fun v => hz ▸ D.int v
  rw [← NSActOnEq.eqInt_step_eq_step D' D.R int]
  exact NSActOnEq.theoremPred_eq_theoremPred2 (D' := NSActOnEq.eqIntEq D' D.R int) γ hg hz rfl _
theorem eq_zero_mul_one (D D' : Data2 M k) (γ : Matrix (Fin 2) (Fin 2) K) (hγ : γ.det ≠ 0)
    (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (p : K × K) :
    D'.eqGtTheoremPred.eq20 p = D.eqGtTheoremPred.eq20 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  RFiltration.ext (funext fun a => (congrArg (SatIsSaturatedNamespace.eq20 · p)
    (step_eq_step10 D D' (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) hg hz a)).trans (SatIsSaturatedNamespace.eq461 _ _ p))
theorem step_eq_step11 {N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A) (D : Data2 M k) (D' : Data2 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = FinSystem.fn101 φ hφ (D.z v)) (a : ℝ) :
    D'.eqGtTheoremPred.step a = (D.eqGtTheoremPred.step a).hom φ := by
  obtain ⟨R, h, h'⟩ := NSActOnEq.integralIn_and_integralIn D D'
  rw [← NSActOnEq.eqInt_step_eq_step D R h, ← NSActOnEq.eqInt_step_eq_step D' R h']
  exact SatIsSaturatedNamespace.ext (funext (NSActOnEq.add_eq_app_add (fun ι _ => dimOf_eq_app_eq_dimOf φ hφ ι) (D := NSActOnEq.eqIntEq D R h) (D' := NSActOnEq.eqIntEq D' R h') hg
    (fun v b => congrArg (RFiltration.step · b) (hz v)) rfl _))
theorem eq560 {N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A) (D : Data2 M k) (D' : Data2 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = FinSystem.fn101 φ hφ (D.z v)) (p : K × K) :
    D'.eqGtTheoremPred.eq20 p = FinSystem.fn101 φ hφ (D.eqGtTheoremPred.eq20 p) :=
  RFiltration.ext (funext fun a => (congrArg (SatIsSaturatedNamespace.eq20 · p) (step_eq_step11 φ hφ D D' hg hz a)).trans (SatIsSaturatedNamespace.eq443 _ φ hφ p))
theorem nrm_le_nrm2 {N : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M N) (D : Data2 M k) (D' : Data2 N k) (hg : D'.g = D.g)
    (hz : ∀ v, D'.z v = d.unit2 (D.z v)) (p p' : K × K) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    nrm (D.eqGtTheoremPred.eq20 p) ≤ nrm (D'.eqGtTheoremPred.eq20 p') := by
  obtain ⟨R, h, h'⟩ := NSActOnEq.integralIn_and_integralIn D D'
  rw [← NSActOnEq.eqInt_eq D R h, ← NSActOnEq.eqInt_eq D' R h']
  set D₁ := NSActOnEq.eqIntEq D R h
  set D₁' := NSActOnEq.eqIntEq D' R h'
  have range : D₁'.eq_add = D₁.eq_add := rfl
  have x2 : ∑ v, (D₁'.z v).average = ∑ v, (D₁.z v).average :=
    Finset.sum_congr rfl fun v _ => (congrArg RFiltration.average (hz v)).trans (d.unit_average_eq_average _)
  have addMul_mul_add_one := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * D₁.eq_add)) =>
    (d.dimOfEqDimOf _ _).ge.trans (FinSystem.dimOf_le_dimOf2 (le217 d D₁ D₁' hg rfl hz (e + 1)))
  rw [D₁.sum_mem_range_mul_eqAdd_dimOf_add hp, ← range, D₁'.sum_mem_range_mul_eqAdd_dimOf_add hp', x2, d.totalOf] at addMul_mul_add_one
  exact (sq_le_sq₀ (zero_le_nrm _) (zero_le_nrm _)).1 (by linarith)
theorem mapEnd_le_and_add (D : Data2 M k) (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (hf : ∀ v a, ((D.z v).step a).mapEnd f ≤ (D.z v).step a) :
    (∀ e, (D.fn138 e).mapEnd f ≤ D.fn138 e) ∧ (∀ e e', (D.add3 e e').mapEnd f ≤ D.add3 e e') ∧
      ∀ p ≠ 0, ∀ a, ((D.eqGtTheoremPred.eq20 p).step a).mapEnd f ≤ (D.eqGtTheoremPred.eq20 p).step a :=
  ⟨NSActOnEq.mapEnd_le5 rfl rfl hf, NSActOnEq.add_mapEnd_le_add rfl rfl hf, fun p _ a => NSActOnEq.mapEnd_le6 (NSActOnEq.step_mapEnd_le_step rfl hf a) p⟩
theorem pred84 (n n' : M.F) (hn : RFiltration.Opposite n n') (D : Data2 M k) (hk : ∀ v, RFiltration.Pred64 n n' (D.z v))
    (p : K × K) (hp : p ≠ 0) : RFiltration.Pred64 n n' (D.eqGtTheoremPred.eq20 p) := fun a => by
  have word : LatticeSystem.Struct70 {U | RFiltration.Pred37 n n' U} Unit ((D.eqGtTheoremPred.eq20 p).step a) := by
    rw [D.step_eq_theoremPred, D.theoremPred_eq_add_map _ hp]
    exact (D.struct_fin_add_and (fun v b => .gen (hk v b)) _ _).1.map _
  simpa only [FinSystem.unit_eq4] using FinSystem.pred69 hn (fun _ hU => hU) word
theorem eq_sum_ge_zero (c : OppositePair M) (D D' : Data2 M k) (hg : D'.g = D.g)
    (hk : ∀ v, RFiltration.Pred64 c.z c.z' (D.z v)) (a : Fin k → ℕ) (hz : ∀ v, D'.z v = D.z v ⊞₂ (a v : ℝ≥0) • c.z)
    (p : K × K) (hp : p ≠ 0) : D'.eqGtTheoremPred.eq20 p = D.eqGtTheoremPred.eq20 p ⊞₂ ((∑ v, a v : ℕ) : ℝ≥0) • c.z := by
  obtain ⟨π, -, neImpImp, total, aux23, steps, -, pred5⟩ := c.mul_eq_and_eq
  refine (RFiltration.eq259 (NSActOnEq.step_ge_zero_smul neImpImp total steps fun m b => ?_) (le_of_eq ?_)).symm
  ·
    let field97 : Data2 M k :=
      { D with z := fun v => (D.z v).aux30 (a v * m : ℤ), R := _, int := fun v => (D.int v).aux30 _ }
    have shift := step_add_sum_eq D field97 (.refl _) (fun v => a v * m) (fun v => ⟨1, (one_smul _ _).symm⟩) (fun _ => rfl)
      (fun w hw => (hw ⟨w, rfl⟩).elim) b
    rw [← Finset.sum_mul, ← Nat.cast_sum, Int.cast_mul, Int.cast_natCast] at shift
    change ((D.eqGtTheoremPred.step b).eq20 p).mapEnd (π m) ≤ _
    rw [← shift]
    refine NSActOnEq.mapEnd_le6 (NSActOnEq.step_mapEnd_le_step (D := field97) hg (fun v b' => ?_) _) p
    rw [hz]
    exact NSActOnEq.aux_mul_step_mapEnd aux23 (fun b'' => (pred5 _).1 (hk v b'')) (a v) m b'
  · simp only [D.average_eq_sum_average hp, D'.average_eq_sum_average hp, hz, RFiltration.average_eq_average_add_average, RFiltration.smul_average_eq_mul, Finset.sum_add_distrib,
      ← Finset.sum_mul, NNReal.coe_natCast, NNReal.coe_sum, Nat.cast_sum]
end ProjLine
end CoreLib
