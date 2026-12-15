module

public import Arithmetic.CoreLib.ProjLine.EqIntEq
public import Arithmetic.CoreLib.LatticeSystem.BotSubMapEndEq
import Arithmetic.CoreLib.ProjLine.LeISup

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone
namespace ProjLine
namespace NSActOnEq
open LatticeSystem LatticeSystem.Sub
variable {K : Type} [Field K] {M N : FinSystem.{0} K} {k k' : ℕ}

theorem eq326 {D : Data2 M k} {D' : Data2 M k'} {e : Fin k ↪ Fin k'} {q : Fin k → ℤ}
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).aux30 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (hR : ∀ v, (D'.R (e v) : ℤ) = D.R v + q v)
    (h8 : ∀ w ∉ Set.range e, D'.R w = 0) (n : ℕ) : D'.fn138 n = D.fn138 n := by
  have node : ∀ v, eq19 (D'.g (e v)) (fn225 D' (e v)) n = eq19 (D.g v) (fn225 D v) n := fun v => by
    obtain ⟨c, hc⟩ := hg v
    have cast : (D'.R (e v) : ℝ) = D.R v + q v := by exact_mod_cast hR v
    have steps : fn225 D' (e v) = fn225 D v := funext fun j => by
      rw [fn225, fn225, hz, RFiltration.aux_step_eq_step_sub, cast, sub_right_comm, add_sub_cancel_right]
    rw [steps, eq240 (D.det v) (D'.det _) hc (monotone18 D v)]
  have free : ∀ w ∉ Set.range e, eq19 (D'.g w) (fn225 D' w) n = ⊤ := fun w hw =>
    eq_top9 (D'.det w) (fun j => by rw [fn225, h0 w hw, h8 w hw]; exact RFiltration.const_rFiltration_step_eq_top (by simp)) n
  refine le_antisymm (le_iInf fun v => iInf_le_of_le (e v) (node v).le) (le_iInf fun w => ?_)
  by_cases hw : w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    exact iInf_le_of_le v (node v).ge
  · exact le_top.trans (free w hw).ge

theorem eq_map_linFactor_matrix {D D' : Data2 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (n : ℕ) : D'.fn138 n = (D.fn138 n).map (linFactorZeroPow (γ : Matrix (Fin 2) (Fin 2) K) n) := by
  rw [NSAbsOneZero.map_linFactor_matrix_fin, Data2.fn138, Data2.fn138, FinSystem.iInf_pullback_sub_eq]
  refine iInf_congr fun v => ?_
  rw [← NSAbsOneZero.map_linFactor_matrix_fin, Sub.map_eq_map_mul, hg, hz, hR, linFactor_mul_eq_linFactor_mul_linFactor]

theorem add_eq_app_add {φ : M.toLatticeSystem.Hom N.toLatticeSystem} (hφ : FinSystem.FintypeSubDimOf φ) {D : Data2 M k} {D' : Data2 N k} (hg : D'.g = D.g)
    (hz : ∀ v a, (D'.z v).step a = φ.app Unit ((D.z v).step a)) (hR : D'.R = D.R) (e e' : ℕ) :
    D'.add3 e e' = φ.app _ (D.add3 e e') := by
  have fn231 : ∀ n, D'.fn138 n = φ.app _ (D.fn138 n) := fun n => by
    rw [Data2.fn138, Data2.fn138, hφ.app_iInf_eq_iInf]
    refine iInf_congr fun v => ?_
    rw [φ.fintypeMatrix2, hg, hR, boxProd, boxProd, hφ.app_iInf_eq_iInf]
    exact congrArg _ (iInf_congr fun j => by rw [hz]; exact (φ.fintypeMatrix3 _ _).symm)
  have h8 : ∀ n n', D'.addOne n n' = φ.app _ (D.addOne n n') := fun n n' => by
    rw [Data2.addOne, Data2.addOne, hφ.app_iSup_eq_iSup_app]
    exact iSup_congr fun i => by rw [φ.fintypeMatrix2, fn231]
  have range : D'.eq_add = D.eq_add := by rw [Data2.eq_add, hR, Data2.eq_add]
  have mul11 : D'.mul11 = D.mul11 := by rw [Data2.mul11, hg, hR, Data2.mul11]
  rw [Data2.add3, Data2.add3, φ.fintypeMatrix3, ← h8, range, mul11]

theorem mapEnd_le5 {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {D D' : Data2 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).mapEnd f ≤ (D'.z v).step a) (n : ℕ) : (D.fn138 n).mapEnd f ≤ D'.fn138 n := by
  refine mapEnd_le_iff_mem.2 fun x hx => mem_one_mem_one.2 fun v => ?_
  obtain ⟨y, hy, rfl⟩ := mem_one_mem_one.1 hx v
  refine ⟨fun j => f.1 (y j), (mem_boxProd_one_iff_eq_gt_mem _ _).2 fun j => ?_, by rw [hg, actOn_eq_gt_eq]⟩
  rw [fn225, hR]
  exact hz v _ ⟨_, (mem_boxProd_one_iff_eq_gt_mem _ _).1 hy j, rfl⟩

def eqGtOneComap (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (𝔟 : SatIsSaturatedNamespace M) : SatIsSaturatedNamespace M :=
  ⟨fun e => (𝔟.b e).oneComapCompLeft f, fun α β e h => Sub.ext fun x => by
    rw [mem_pullback_one_iff_actOn_mem_one, mem_oneComap_one_iff, mem_oneComap_one_iff, ← 𝔟.sat α β e h, mem_pullback_one_iff_actOn_mem_one, actOn_eq_gt_eq]⟩

theorem mapEnd_le6 {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {𝔟 h6 : SatIsSaturatedNamespace M} (h : ∀ e, (𝔟.b e).mapEnd f ≤ h6.b e) (p : K × K) :
    (𝔟.eq20 p).mapEnd f ≤ h6.eq20 p := by
  rw [SatIsSaturatedNamespace.eq20, FinSystem.iSup_sub_mapEnd_eq]
  exact iSup_mono fun e => (map_mapEnd_eq_mapEnd f _ _).trans_le (Sub.map_le_map2 _ (h e))

theorem le_iff_le_inv (γ : GL (Fin 2) K) {𝔟 h6 : SatIsSaturatedNamespace M} : 𝔟.fn217 γ ≤ h6 ↔ 𝔟 ≤ h6.fn217 γ⁻¹ :=
  forall_congr' fun e => map_le_iff_le_pullback.trans (by
    change _ ↔ _ ≤ (h6.b e).map _
    rw [NSAbsOneZero.map_linFactor_matrix_fin, inv_inv])

variable [Infinite K]

theorem step_add_eq_step {D : Data2 M k} {D' : Data2 M k'} {q : ℤ} (hG : ∀ n, D'.fn138 n = D.fn138 n)
    (hR : (D'.eq_add : ℤ) = D.eq_add + q) (a : ℝ) : D'.eqGtTheoremPred.step (a + q) = D.eqGtTheoremPred.step a := by
  have idx : D'.fn248 (a + q) = D.fn248 a := by
    rw [Data2.fn248, Data2.fn248, hR, Int.ceil_add_intCast, add_sub_add_right_eq_sub]
  change D'.theoremPredEq (D'.fn248 (a + q)) = D.theoremPredEq (D.fn248 a)
  rw [idx, theoremPred_eq_theoremPred (hG _)]

theorem theoremPred_eq_theoremPred2 {D D' : Data2 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (e : ℕ) : D'.theoremPredEq e = (D.theoremPredEq e).fn217 γ := by
  refine eq_of_forall_ge_iff fun 𝔟 => ?_
  rw [le_iff_le_inv, theoremPred_le_iff_le, theoremPred_le_iff_le, eq_map_linFactor_matrix γ hg hz hR, map_le_iff_le_pullback]
  change _ ↔ _ ≤ (𝔟.b e).map _
  rw [NSAbsOneZero.map_linFactor_matrix_fin, inv_inv]

theorem add_mapEnd_le_add {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {D D' : Data2 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).mapEnd f ≤ (D'.z v).step a) (e e' : ℕ) :
    (D.add3 e e').mapEnd f ≤ D'.add3 e e' :=
  (galoisConnection_mapEnd_eq_oneComap f).l_le (D.theoremPred_le (𝔟 := eqGtOneComap f (D'.theoremPredEq e))
    ((galoisConnection_mapEnd_eq_oneComap f).le_u ((mapEnd_le5 hg hR hz e).trans (D'.le_add16 le_rfl))) e')

theorem step_mapEnd_le_step {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {D D' : Data2 M k} (hg : D'.g = D.g)
    (hz : ∀ v a, ((D.z v).step a).mapEnd f ≤ (D'.z v).step a) (a : ℝ) (e : ℕ) :
    ((D.eqGtTheoremPred.step a).b e).mapEnd f ≤ (D'.eqGtTheoremPred.step a).b e := by
  obtain ⟨R, h, h'⟩ := integralIn_and_integralIn D D'
  rw [← eqInt_step_eq_step D R h, ← eqInt_step_eq_step D' R h']
  exact add_mapEnd_le_add (D := eqIntEq D R h) (D' := eqIntEq D' R h') hg rfl hz _ e

end NSActOnEq
end ProjLine
end CoreLib
