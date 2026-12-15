module

public import Arithmetic.CoreLib.ProjLine.ConstBddAboveAndConst
import Arithmetic.CoreLib.ProjLine.TruncMulOneAbbrev
import Arithmetic.CoreLib.ProjLine.PullBddAboveIffBddAbove

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

namespace SatIsSaturatedNamespace
variable (𝔟 s3 : SatIsSaturatedNamespace M)
theorem const_eq_boxProd_eq_gt (S : M.Sub Unit) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (const S).fn125 g q = boxProd fun _ => S := NSDegNatDegree.const_eq_boxProd_eq_gt hg S q
section
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
theorem monotone_eq_gt_pullback (q : ℕ) : Monotone fun e => ((𝔟.b e).pullback (linFactorZeroPow g e)).map (trunc K q e) :=
  NSDegNatDegree.monotone_eq_gt_map (NSDegNatDegree.fn282 𝔟 hg) q
theorem dimOf_eq_mul (q : ℕ) : FinSystem.dimOf (𝔟.fn125 g q) = q * 𝔟.fn262 := NSDegNatDegree.dimOf_eq_mul 𝔟 hg q
theorem one_map_coordOf_one_zero_eq_subZero : (𝔟.fn125 g 1).map (coordOf K 1 0) = 𝔟.eq20 (subZeroOne g) := NSDegNatDegree.one_map_coordOf_one_zero_eq_subZero 𝔟 hg
theorem map_trunc_eq {q q' : ℕ} (h : q ≤ q') : (𝔟.fn125 g q').map (trunc K q q') = 𝔟.fn125 g q :=
  NSDegNatDegree.iSup_map_trunc_eq (NSDegNatDegree.fn282 𝔟 hg) h
theorem add_pullback_mulMatrix_pow (q i : ℕ) : (𝔟.fn125 g (q + i)).pullback (mulMatrix (X ^ i) q (q + i)) = 𝔟.fn125 g q :=
  NSDegNatDegree.iSup_add_pullback_mulMatrix (NSDegNatDegree.fn282 𝔟 hg) q i
theorem map_mulMatrix_le3 (r : K[X]) (q : ℕ) : (𝔟.fn125 g q).map (mulMatrix r q q) ≤ 𝔟.fn125 g q :=
  NSDegNatDegree.iSup_map_mulMatrix_le (NSDegNatDegree.fn282 𝔟 hg) r q
end
theorem le239 {𝔟 s3 : SatIsSaturatedNamespace M} (h : 𝔟 ≤ s3) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.fn125 g q ≤ s3.fn125 g q :=
  iSup_mono fun e => LatticeSystem.Sub.map_le_map2 _ (LatticeSystem.Sub.aux293 _ (h e))
theorem tendsto_eq_gt_dimOf_eq_add_sum {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (field16 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ)
    (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => FinSystem.dimOf (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).pullback (truncMulInv (g v) (q v) _)) -
      FinSystem.dimOf (𝔟.b e)) atTop (𝓝 (∑ v, FinSystem.dimOf (M := M) (𝔟.fn125 (g v) (q v) ⊓ Λ v))) :=
  NSDegNatDegree.tendsto_eq_gt_dimOf_eq_add_sum 𝔟 q hg field16 Λ

section
variable {N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
  (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A)
include hφ
theorem _root_.CoreLib.ProjLine.dimOf_eq_app_eq_dimOf (ι : Type) [Fintype ι] (A : M.Sub ι) : FinSystem.dimOf (M := N) (φ.app ι A) = FinSystem.dimOf A :=
  NSDegNatDegree.dimOf_eq_app_eq_dimOf φ hφ A
theorem eq443 (p : K × K) : (𝔟.hom φ).eq20 p = φ.app Unit (𝔟.eq20 p) := by
  rw [eq20, eq20, NSDegNatDegree.app_iSup_eq_iSup_app φ hφ]
  exact iSup_congr fun e => (φ.fintypeMatrix2 _ _).symm
theorem eq_app_fin (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (𝔟.hom φ).fn125 g q = φ.app (Fin q) (𝔟.fn125 g q) := by
  rw [fn125, fn125, NSDegNatDegree.app_iSup_eq_iSup_app φ hφ]
  exact iSup_congr fun e => by rw [φ.fintypeMatrix2, φ.fintypeMatrix3]; rfl
theorem eq_and_bddAbove_iff : (𝔟.hom φ).fn262 = 𝔟.fn262 ∧ ((𝔟.hom φ).BddAboveRangeEq ↔ 𝔟.BddAboveRangeEq) ∧ (𝔟.hom φ).fn179 = 𝔟.fn179 :=
  NSDegNatDegree.eq_and_bddAbove_iff_bddAbove_and_eq fun e => NSDegNatDegree.dimOf_eq_app_eq_dimOf φ hφ (𝔟.b e)
end
theorem eq461 (γ : GL (Fin 2) K) (p : K × K) :
    (𝔟.fn217 γ).eq20 p = 𝔟.eq20 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  iSup_congr fun e => (LatticeSystem.Sub.map_eq_map_mul _ _ _).trans (by rw [binaryMonomials_mul_linFactor_eq])
theorem mul_eq15 (γ : GL (Fin 2) K) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) :
    (𝔟.fn217 γ).fn125 (g * γ) q = 𝔟.fn125 g q := by
  refine iSup_congr fun e => congrArg (LatticeSystem.Sub.map _) ?_
  rw [linFactor_mul_eq_linFactor_mul_linFactor, ← LatticeSystem.Sub.pullback_eq_pullback_mul]
  exact congrArg (LatticeSystem.Sub.pullback _) (NSDegNatDegree.map_pullback_eq (linFactor_det_ne_zero γ.det_ne_zero e) _)
theorem eq_and_bddAbove_iff2 (γ : GL (Fin 2) K) :
    (𝔟.fn217 γ).fn262 = 𝔟.fn262 ∧ ((𝔟.fn217 γ).BddAboveRangeEq ↔ 𝔟.BddAboveRangeEq) ∧ (𝔟.fn217 γ).fn179 = 𝔟.fn179 :=
  NSDegNatDegree.eq_and_bddAbove_iff_bddAbove_and_eq fun e => NSDegNatDegree.dimOf_eq_map_eq_dimOf (NSDegNatDegree.pullback_bot_sub_eq_bot (linFactor_det_ne_zero γ.det_ne_zero e)) _
theorem pull_eq_one (Λ : Struct34 K) (p : K × K) (hp : p ≠ 0) : (𝔟.pull Λ).eq20 p = 𝔟.eq20 (Λ.φ p.1, Λ.φ p.2) :=
  NSDegNatDegree.pull_eq_one 𝔟 Λ hp
theorem pull_eq3 (Λ : Struct34 K) :
    (𝔟.pull Λ).fn262 = 𝔟.fn262 ∧ ((𝔟.pull Λ).BddAboveRangeEq ↔ 𝔟.BddAboveRangeEq) ∧ (𝔟.pull Λ).fn179 = Λ.q * 𝔟.fn179 :=
  ⟨NSDegNatDegree.pull_eq2 𝔟 Λ, NSDegNatDegree.pull_bddAbove_iff_bddAbove 𝔟 Λ, NSDegNatDegree.pull_eq3 𝔟 Λ⟩
theorem pull_eq_pull2 (Λ : Struct34 K) (s : OnePoint K) (n : ℕ) :
    (𝔟.pull Λ).fn125 (ptMatrix s) n = fn2.pull Λ.q (𝔟.fn125 (ptMatrix (Λ.up 1 s))) n := by
  rw [NSDegNatDegree.ptMatrix_one_eq_ptMatrix, NSDegNatDegree.pull_eq_pull2 𝔟 Λ (by simp [ptMatrix_det_eq_one])]
end SatIsSaturatedNamespace
end ProjLine
end CoreLib
