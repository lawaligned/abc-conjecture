module

public import Arithmetic.CoreLib.ProjLine.ConstBddAboveAndConst
public import Arithmetic.CoreLib.ProjLine.DegNatDegreeLe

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

theorem eq_and_bddAbove_iff_bddAbove_and_eq {N : FinSystem.{0} K} {𝔞 : SatIsSaturatedNamespace N} {𝔟 : SatIsSaturatedNamespace M} (h : ∀ e, dimOf (𝔞.b e) = dimOf (𝔟.b e)) :
    𝔞.fn262 = 𝔟.fn262 ∧ (𝔞.BddAboveRangeEq ↔ 𝔟.BddAboveRangeEq) ∧ 𝔞.fn179 = 𝔟.fn179 := by
  simp only [SatIsSaturatedNamespace.BddAboveRangeEq, SatIsSaturatedNamespace.fn179, SatIsSaturatedNamespace.fn262, h, and_self]

theorem tendsto_eq_gt_dimOf_add_sub_dimOf (q : ℕ) : Tendsto (fun e => dimOf (𝔟.b (e + q)) - dimOf (𝔟.b e)) atTop (𝓝 (q * 𝔟.fn262)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := (𝔟.tendsto_eq_gt_dimOf_add_one_sub.comp (Filter.tendsto_add_atTop_nat q)).add ih
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ 𝔟.fn262]
    refine h.congr fun e => ?_
    simp only [Function.comp_apply, sub_add_sub_cancel]
    rfl

def iSupMapTrunc (q : ℕ) : M.Sub (Fin q) := ⨆ e, (𝔟.b e).map (trunc K q e)

theorem monotone_eq_gt_map (q : ℕ) : Monotone fun e => (𝔟.b e).map (trunc K q e) :=
  monotone_nat_of_le_succ fun e => by
    rw [eq_one9 q e, ← trunc_mul_mulMatrix_eq (e' := e + 1) (by simp), ← LatticeSystem.Sub.map_eq_map_mul]
    exact map_le_map2 _ (map_mulMatrix_le 𝔟.sat.mul fun j hj => by simp; omega)

theorem map_mulMatrix_le_iSup (p : K[X]) (e q : ℕ) : (𝔟.b e).map (mulMatrix p e q) ≤ iSupMapTrunc 𝔟 q := by
  refine le_iSup_of_le (p.natDegree + e) ?_
  rw [← trunc_mul_mulMatrix_eq le_rfl q, ← LatticeSystem.Sub.map_eq_map_mul]
  exact map_le_map2 _ (map_mulMatrix_le 𝔟.sat.mul fun j hj => by omega)

theorem dimOf_iSup_eq_mul (q : ℕ) : dimOf (iSupMapTrunc 𝔟 q) = q * 𝔟.fn262 := by
  have h := (ValLattice.tendsto_eq_gt_atTop_iSup (L := M.Sub (Fin q)) (monotone_eq_gt_map 𝔟 q)).comp (Filter.tendsto_add_atTop_nat q)
  refine tendsto_nhds_unique (h.congr fun e => ?_) (tendsto_eq_gt_dimOf_add_sub_dimOf 𝔟 q)
  rw [dimOf_eq_dimOf_eq_map_add_dimOf (pullback_mulMatrix_pow_add q e) (pullback_trunc_add_bot q e) (𝔟.b (e + q)),
    (DegNatDegreeLe.pow6 𝔟.sat q).comap_eq e _ rfl, add_sub_cancel_right]
  rfl

theorem iSup_map_trunc_eq {q q' : ℕ} (h : q ≤ q') : (iSupMapTrunc 𝔟 q').map (trunc K q q') = iSupMapTrunc 𝔟 q := by
  simp only [iSupMapTrunc, map_iSup_sub_eq_iSup_map_sub, LatticeSystem.Sub.map_eq_map_mul, trunc_mul_trunc_eq h]

theorem iSup_map_mulMatrix_mul (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) :
    (iSupMapTrunc 𝔟 q).map (mulMatrix (r * X ^ i) q n) ≤ iSupMapTrunc 𝔟 n := by
  simp only [iSupMapTrunc, map_iSup_sub_eq_iSup_map_sub, LatticeSystem.Sub.map_eq_map_mul, mulMatrix_mul_pow_mul r hn]
  exact iSup_le fun e => map_mulMatrix_le_iSup 𝔟 _ e n

theorem iSup_map_mulMatrix_le (r : K[X]) (q : ℕ) : (iSupMapTrunc 𝔟 q).map (mulMatrix r q q) ≤ iSupMapTrunc 𝔟 q := by
  simpa using iSup_map_mulMatrix_mul 𝔟 r (i := 0) (le_refl q)

theorem iSup_add_pullback_mulMatrix (q i : ℕ) : (iSupMapTrunc 𝔟 (q + i)).pullback (mulMatrix (X ^ i) q (q + i)) = iSupMapTrunc 𝔟 q := by
  refine (eq228 (map_le_iff_le_pullback.1 ?_) ?_).symm
  · simpa using iSup_map_mulMatrix_mul 𝔟 1 (le_refl (q + i))
  · have h := dimOf_eq_dimOf_eq_map_add_dimOf (pullback_mulMatrix_pow_add i q) (pullback_trunc_add_bot i q) (iSupMapTrunc 𝔟 (q + i))
    rw [iSup_map_trunc_eq 𝔟 (Nat.le_add_left i q), dimOf_iSup_eq_mul, dimOf_iSup_eq_mul, Nat.cast_add] at h
    rw [dimOf_iSup_eq_mul]
    linarith

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem linFactor_inv_eq_linFactor (e : ℕ) : (linFactorZeroPow g e)⁻¹ = linFactorZeroPow g⁻¹ e :=
  Matrix.inv_eq_left_inv (by rw [← linFactor_mul_eq_linFactor_mul_linFactor, Matrix.mul_nonsing_inv g hg.isUnit, linFactor_one_matrix_fin_eq_one])

theorem pullback_linFactor_eq_map {e : ℕ} (A : M.Sub (Fin e)) : A.pullback (linFactorZeroPow g e) = A.map (linFactorZeroPow g⁻¹ e) := by
  rw [pullback_eq_map_inv (linFactor_det_ne_zero hg e), linFactor_inv_eq_linFactor hg]

theorem isSaturated_eq_gt_pullback_linFactor : fn2.IsSaturated fun e => (𝔟.b e).pullback (linFactorZeroPow g e) := by
  simp only [pullback_linFactor_eq_map hg]
  simpa using 𝔟.sat.fn217 (Matrix.GeneralLinearGroup.mkOfDetNeZero g hg)⁻¹

def fn282 : SatIsSaturatedNamespace M := ⟨_, isSaturated_eq_gt_pullback_linFactor 𝔟 hg⟩

theorem eq_iSup (q : ℕ) : 𝔟.fn125 g q = iSupMapTrunc (fn282 𝔟 hg) q := rfl

theorem eq543 : (fn282 𝔟 hg).fn262 = 𝔟.fn262 :=
  (eq_and_bddAbove_iff_bddAbove_and_eq fun e => (dimOf_eq_map_eq_dimOf (pullback_bot_sub_eq_bot (linFactor_det_ne_zero hg e)) _).symm.trans
    (congrArg dimOf (pullback_map_eq2 (linFactor_det_ne_zero hg e) _))).1

theorem dimOf_eq_mul (q : ℕ) : dimOf (𝔟.fn125 g q) = q * 𝔟.fn262 := by rw [eq_iSup 𝔟 hg, dimOf_iSup_eq_mul, eq543]

theorem map_truncMul_eq_pullback (q : ℕ) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (truncMulInv g q e) = (A.pullback (linFactorZeroPow g e)).map (trunc K q e) := by
  rw [pullback_eq_map_inv (linFactor_det_ne_zero hg e), LatticeSystem.Sub.map_eq_map_mul, truncMulInv]

omit hg in
theorem binaryMonomials_subZero_mul_linFactor (e : ℕ) : binaryMonomials (subZeroOne g) e * linFactorZeroPow g e = g.det ^ (e - 1) • (coordOf K 1 0 * trunc K 1 e) := by
  rw [binaryMonomials_mul_linFactor_eq]
  ext _ j
  have h₀ : g 0 0 * -g 0 1 + g 0 1 * g 0 0 = 0 := by ring
  have h₁ : g 1 0 * -g 0 1 + g 1 1 * g 0 0 = g.det := by
    rw [Matrix.det_fin_two]
    ring
  simp only [binaryMonomials, subZeroOne, h₀, h₁, Matrix.smul_apply, Matrix.mul_apply, coordOf, trunc]
  rcases eq_or_ne (j : ℕ) 0 with h | h
  · simp [h]
  · simp [h, h.symm]

theorem one_map_coordOf_one_zero_eq_subZero : (𝔟.fn125 g 1).map (coordOf K 1 0) = 𝔟.eq20 (subZeroOne g) := by
  rw [SatIsSaturatedNamespace.fn125, map_iSup_sub_eq_iSup_map_sub]
  refine iSup_congr fun e => ?_
  rw [LatticeSystem.Sub.map_eq_map_mul, ← map_smul_eq_map2 (hg.isUnit.pow (e - 1)), ← binaryMonomials_subZero_mul_linFactor, ← LatticeSystem.Sub.map_eq_map_mul,
    pullback_map_eq2 (linFactor_det_ne_zero hg e)]

omit hg in
theorem boxProd_map_le_boxProd2 {m n : ℕ} (t : Matrix (Fin m) (Fin n) K) (S : M.Sub Unit) :
    (boxProd fun _ => S).map t ≤ boxProd fun _ => S := by
  have h : ∀ n, (boxProd fun _ : Fin n => S) = S.pow (Fin n) := fun n =>
    eq213 fun x => (mem_boxProd_one_iff_eq_gt_mem _ x).trans mem_one_iff_eq_gt_mem.symm
  rw [h, h]
  exact pow_map_le_pow t S

theorem const_eq_boxProd_eq_gt (S : M.Sub Unit) (q : ℕ) : (SatIsSaturatedNamespace.const S).fn125 g q = boxProd fun _ => S := by
  refine eq228 (iSup_le fun e => ?_) ?_
  · rw [← map_truncMul_eq_pullback hg]
    exact boxProd_map_le_boxProd2 _ S
  · simp [dimOf_boxProd_eq_sum_dimOf, dimOf_eq_mul _ hg, SatIsSaturatedNamespace.const_eq_dimOf]

end NSDegNatDegree
end ProjLine
end CoreLib
