module

public import Arithmetic.CoreLib.ProjLine.MapTruncMulEqPullback
import Arithmetic.CoreLib.ModularVal.SpreadEqAddSub

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace CoreLib
namespace ProjLine
namespace NSDegNatDegree
open LatticeSystem.Sub FinSystem
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : FinSystem.{0} K} (𝔟 : SatIsSaturatedNamespace M)
  {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (q : Fin k → ℕ)

def truncMulOneAbbrev (e : ℕ) : Matrix (Σ v, Fin (q v)) (Fin e) K := fun i j => truncMulInv (g i.1) (q i.1) e i.2 j

abbrev iInfEqGtTheoremSub (Λ : ∀ v, M.Sub (Fin (q v))) : M.Sub (Σ v, Fin (q v)) := iInfPullbackSelMat (fun v => Sigma.mk v) Λ

theorem dimOf_iInf_eq_sum2 (Λ : ∀ v, M.Sub (Fin (q v))) : dimOf (iInfEqGtTheoremSub q Λ) = ∑ v, dimOf (Λ v) :=
  dimOf_iInf_eq_sum Function.bijective_id Λ

theorem iInf_pullback_truncMul_eq (Λ : ∀ v, M.Sub (Fin (q v))) (e : ℕ) :
    (iInfEqGtTheoremSub q Λ).pullback (truncMulOneAbbrev g q e) = ⨅ v, (Λ v).pullback (truncMulInv (g v) (q v) e) :=
  eq213 fun _ => (mem_pullback_one_iff_actOn_mem_one.trans (mem_iInf_one_iff_comp_mem_one _)).trans (Iff.symm mem_iInf_one_iff_mem_one)

variable {g} (hg : ∀ v, (g v).det ≠ 0)
include hg

theorem map_truncMul_le_iInf (e : ℕ) : (𝔟.b e).map (truncMulOneAbbrev g q e) ≤ iInfEqGtTheoremSub q fun v => 𝔟.fn125 (g v) (q v) :=
  map_le_iInf _ fun v => (map_truncMul_eq_pullback (hg v) (q v) _).trans_le
    (le_iSup (fun e => ((𝔟.b e).pullback (linFactorZeroPow (g v) e)).map (trunc K (q v) e)) e)

theorem degNat_prod_linFactor_zero : DegNatDegreeLe 𝔟.b (∏ v, linFactor (g v) 0 ^ q v) (∑ v, q v) :=
  DegNatDegreeLe.aux5 _ fun v => (DegNatDegreeLe.mulSum 𝔟.sat fun h => hg v <| by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁]).pow (q v)

theorem prod_linFactor_zero_pow : ∏ v, linFactor (g v) 0 ^ q v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h => hg v <| by
    have h₀ := congrArg (coeff · 1) h
    have h₁ := congrArg (coeff · 0) h
    simp only [linFactor, coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at h₀ h₁
    simp_all [Matrix.det_fin_two]

variable (field16 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0)
include field16

theorem dimOf_eq_add_sum (e : ℕ) (T : M.Sub (Σ v, Fin (q v))) :
    dimOf (M := M) (𝔟.b (e + ∑ v, q v) ⊓ T.pullback (truncMulOneAbbrev g q _)) - dimOf (𝔟.b e) =
      dimOf (M := M) ((𝔟.b (e + ∑ v, q v)).map (truncMulOneAbbrev g q _) ⊓ T) := by
  have x2 := degNat_prod_linFactor_zero 𝔟 q hg
  have h6 : pullback (truncMulOneAbbrev g q (e + ∑ v, q v)) (⊥ : M.Sub _) = _ := (matrix_fin_add_sum g hg field16 q e).2
  have htop : (T.pullback (truncMulOneAbbrev g q (e + ∑ v, q v))).pullback (mulMatrix (∏ v, linFactor (g v) 0 ^ q v) e _) = ⊤ :=
    top_unique (map_le_iff_le_pullback.1 (h6.ge.trans (aux293 _ bot_le)))
  rw [dimOf_eq_dimOf_eq_map_add_dimOf (pullback_eq_tov747052_mulMatrix (prod_linFactor_zero_pow q hg) e _ x2.deg) h6, pullback_map_eq_map, pullback_eq_pullback, htop,
    inf_top_eq, x2.comap_eq e _ rfl, add_sub_cancel_right]

theorem tendsto_eq_gt_dimOf_eq_add_sum (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => dimOf (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).pullback (truncMulInv (g v) (q v) _)) -
      dimOf (𝔟.b e)) atTop (𝓝 (∑ v, dimOf (M := M) (𝔟.fn125 (g v) (q v) ⊓ Λ v))) := by
  set T := iInfEqGtTheoremSub q fun v => 𝔟.fn125 (g v) (q v) with hT
  set I : ℕ → M.Sub (Σ v, Fin (q v)) := fun e => (𝔟.b (e + ∑ v, q v)).map (truncMulOneAbbrev g q _) with hI
  have hle : ∀ e, I e ≤ T := fun e => map_truncMul_le_iInf 𝔟 q hg _
  have hlim : Tendsto (fun e => dimOf (I e)) atTop (𝓝 (dimOf T)) := by
    have h := tendsto_eq_gt_dimOf_add_sub_dimOf 𝔟 (∑ v, q v)
    simp only [hT, dimOf_iInf_eq_sum2, dimOf_eq_mul _ (hg _), ← Finset.sum_mul, ← Nat.cast_sum]
    refine h.congr fun e => ?_
    simpa using dimOf_eq_add_sum 𝔟 q hg field16 e ⊤
  simp only [← iInf_pullback_truncMul_eq, dimOf_eq_add_sum 𝔟 q hg field16]
  rw [← dimOf_iInf_eq_sum2, show (iInfEqGtTheoremSub q fun v => 𝔟.fn125 (g v) (q v) ⊓ Λ v) = T ⊓ iInfEqGtTheoremSub q Λ from
    (iInf_eq_iInf_eq _ _ _).symm]
  have h6 : Tendsto (fun e => dimOf (M := M) (T ⊓ iInfEqGtTheoremSub q Λ) - (dimOf T - dimOf (I e))) atTop
      (𝓝 (dimOf (M := M) (T ⊓ iInfEqGtTheoremSub q Λ))) := by
    simpa using (hlim.const_sub (dimOf T)).const_sub (dimOf (M := M) (T ⊓ iInfEqGtTheoremSub q Λ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h6 tendsto_const_nhds (fun e => ?_) fun e =>
    dimOf_le_dimOf2 (inf_le_inf_right _ (hle e))
  have h := ModularVal.sub_le_sub4 (L := M.Sub _) (iInfEqGtTheoremSub q Λ) (hle e)
  rw [inf_comm _ T, inf_comm _ (I e)] at h
  exact sub_le_comm.1 h

end NSDegNatDegree
end ProjLine
end CoreLib
