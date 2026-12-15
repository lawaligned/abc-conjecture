module

public import Arithmetic.CoreLib.ProjLine.MapTruncMulEqPullback
public import Arithmetic.CoreLib.ProjLine.DimOfPullEqSum

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace CoreLib
namespace ProjLine
namespace NSDegNatDegree
open LatticeSystem.Sub FinSystem
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : FinSystem.{0} K} (𝔟 : SatIsSaturatedNamespace M) (Λ : Struct34 K)

theorem dimOf_pull_eq_sum_fin_dimOf (e : ℕ) : dimOf ((𝔟.pull Λ).b e) = ∑ r : Fin Λ.q, dimOf (𝔟.b (fn115 Λ.q r e)) := dimOf_pull_eq_sum Λ.q_pos 𝔟.b e

theorem dimOf_pull_add_one (e : ℕ) :
    dimOf ((𝔟.pull Λ).b (e + 1)) - dimOf ((𝔟.pull Λ).b e) = dimOf (𝔟.b (e / Λ.q + 1)) - dimOf (𝔟.b (e / Λ.q)) := by
  rw [dimOf_pull_eq_sum_fin_dimOf, dimOf_pull_eq_sum_fin_dimOf, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ (fun r _ hr => ?_) (by simp)]
  · obtain ⟨h, h'⟩ := (eq_mod_mod_lt_imp Λ.q_pos _ e).1 rfl
    rw [h, h']
  · rw [(eq_mod_mod_lt_imp Λ.q_pos r e).2 hr, sub_self]

theorem pull_eq2 : (𝔟.pull Λ).fn262 = 𝔟.fn262 := by
  simp only [SatIsSaturatedNamespace.fn262, dimOf_pull_add_one]
  exact Function.Surjective.iSup_comp (f := fun e => e / Λ.q)
    (fun m => ⟨Λ.q * m, Nat.mul_div_cancel_left m Λ.q_pos⟩) fun m => dimOf (𝔟.b (m + 1)) - dimOf (𝔟.b m)

theorem mul_pull_sub_dimOf (m : ℕ) : ((Λ.q * m : ℕ) : ℝ) * (𝔟.pull Λ).fn262 - dimOf ((𝔟.pull Λ).b (Λ.q * m)) =
    Λ.q * (m * 𝔟.fn262 - dimOf (𝔟.b m)) := by
  rw [pull_eq2, dimOf_pull_eq_sum_fin_dimOf, Finset.sum_congr rfl fun r _ => by rw [mul14 r.2]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring

theorem pull_bddAbove_iff_bddAbove : (𝔟.pull Λ).BddAboveRangeEq ↔ 𝔟.BddAboveRangeEq := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c / Λ.q, Set.forall_mem_range.2 fun m => ?_⟩
    rw [le_div_iff₀' hq, ← mul_pull_sub_dimOf]
    exact hc ⟨_, rfl⟩
  · rintro ⟨c, hc⟩
    refine ⟨Λ.q * c, Set.forall_mem_range.2 fun e => ?_⟩
    refine ((𝔟.pull Λ).monotone_eq_gt_mul (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    exact (mul_pull_sub_dimOf 𝔟 Λ e).trans_le (mul_le_mul_of_nonneg_left (hc ⟨e, rfl⟩) hq.le)

theorem pull_eq3 : (𝔟.pull Λ).fn179 = Λ.q * 𝔟.fn179 := by
  by_cases h : 𝔟.BddAboveRangeEq
  · have h' := ((pull_bddAbove_iff_bddAbove 𝔟 Λ).2 h).tendsto6.comp (Filter.tendsto_id.const_mul_atTop' Λ.q_pos)
    exact tendsto_nhds_unique (h'.congr (mul_pull_sub_dimOf 𝔟 Λ)) (h.tendsto6.const_mul _)
  · rw [SatIsSaturatedNamespace.fn179, SatIsSaturatedNamespace.fn179, Real.iSup_of_not_bddAbove h, Real.iSup_of_not_bddAbove (mt (pull_bddAbove_iff_bddAbove 𝔟 Λ).1 h), mul_zero]

theorem binaryMonomials_submatrix_eq_one (p : K × K) (e : ℕ) (r : Fin Λ.q) : (binaryMonomials p e).submatrix id (fn248 e r) =
    (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - Λ.q * (fn115 Λ.q r e - 1))) • binaryMonomials (Λ.φ p.1, Λ.φ p.2) (fn115 Λ.q r e) := by
  ext _ j
  have h := (lt_iff_mul_add r.2).1 (show fn115 Λ.q r e - 1 < fn115 Λ.q r e by have := j.2; omega)
  obtain ⟨d, hd⟩ : ∃ d, fn115 Λ.q r e - 1 = j + d := ⟨fn115 Λ.q r e - 1 - j, by have := j.2; omega⟩
  have he : e - 1 - (Λ.q * j + r) = e - 1 - r - Λ.q * (j + d) + Λ.q * d := by
    rw [hd, mul_add] at h
    rw [mul_add]
    omega
  simp only [Matrix.submatrix_apply, binaryMonomials, fn248, Matrix.smul_apply, Λ.eqPow, smul_eq_mul, hd, he,
    Nat.add_sub_cancel_left, ← pow_mul]
  ring

theorem pull_eq_one {p : K × K} (hp : p ≠ 0) : (𝔟.pull Λ).eq20 p = 𝔟.eq20 (Λ.φ p.1, Λ.φ p.2) := by
  refine eq228 (iSup_le fun e => ?_) ?_
  · refine (congrArg (LatticeSystem.Sub.map _) (pull_eq_eq 𝔟.b e)).trans_le
      (iInf_map_le (bijective_fin_eq_gt Λ.q_pos e) fun r => ?_)
    rw [binaryMonomials_submatrix_eq_one]
    exact (map_smul_le_map _ _ _).trans (le_iSup (fun e => (𝔟.b e).map (binaryMonomials (Λ.φ p.1, Λ.φ p.2) e)) _)
  · rw [SatIsSaturatedNamespace.dimOf_eq3 _ hp, SatIsSaturatedNamespace.dimOf_eq3 _ (ne_zero39 Λ hp), pull_eq2]

theorem linFactor_pow_eq_expand (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : linFactor g i ^ Λ.q = expand K Λ.q (linFactor (g.map Λ.φ) i) :=
  mul_add_pow_eq Λ (g i 0) (g i 1)

theorem trunc_mul_linFactor_mul (g : Matrix (Fin 2) (Fin 2) K) (n m : ℕ) (r' r : Fin Λ.q) :
    (trunc K n (Λ.q * m) * linFactorZeroPow g (Λ.q * m)).submatrix (fn248 n r') (fn248 _ r) =
      (linFactor g 0 ^ (r : ℕ) * linFactor g 1 ^ (Λ.q - 1 - r)).coeff r' •
        (trunc K (fn115 Λ.q r' n) (fn115 Λ.q r (Λ.q * m)) * linFactorZeroPow (g.map Λ.φ) (fn115 Λ.q r (Λ.q * m)) :
          Matrix (Fin _) (Fin _) K) := by
  rw [trunc_mul_linFactor_eq_mul_trunc, trunc_mul_linFactor_eq_mul_trunc]
  refine submatrix_eq_coeff_smul (f := fun j => linFactor g 0 ^ (fn248 _ r j : ℕ) * linFactor g 1 ^ (Λ.q * m - 1 - fn248 _ r j))
    (linFactor_zero_pow_mul g r) (fun j => ?_) n r'
  have hm := mul14 r.2 m
  obtain ⟨d, hd⟩ : ∃ d, m = j + d + 1 := ⟨m - 1 - j, by have := j.2; omega⟩
  have h₁ : fn115 Λ.q r (Λ.q * m) - 1 - j = d := by omega
  have h₂ : Λ.q * m - 1 - (Λ.q * j + r) = Λ.q - 1 - r + Λ.q * d := by
    have := congrArg (Λ.q * ·) hd
    simp only [mul_add, mul_one] at this
    omega
  simp only [fn248, h₁, h₂, map_mul, _root_.map_pow, ← linFactor_pow_eq_expand, ← pow_mul, pow_add]
  ring

theorem pull_eq_pull2 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (n : ℕ) :
    (𝔟.pull Λ).fn125 g n = fn2.pull Λ.q (𝔟.fn125 (g.map Λ.φ)) n := by
  have hinv : g⁻¹.map Λ.φ * g.map Λ.φ = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul g hg.isUnit, Matrix.map_one _ (map_zero _) (_root_.map_one _)]
  have hg' : (g.map Λ.φ).det ≠ 0 := (Matrix.isUnit_det_of_left_inverse hinv).ne_zero
  refine eq228 (iSup_le fun e => ?_) ?_
  · refine (monotone_eq_gt_map (fn282 _ hg) n (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    refine ((congrArg (LatticeSystem.Sub.map _) (pullback_linFactor_eq_map hg _)).trans (LatticeSystem.Sub.map_eq_map_mul _ _ _)).trans_le ?_
    refine pull_map_le Λ.q_pos fun r' r => ?_
    rw [trunc_mul_linFactor_mul, ← Matrix.inv_eq_left_inv hinv]
    refine (map_smul_le_map _ _ _).trans ?_
    rw [← LatticeSystem.Sub.map_eq_map_mul, ← pullback_linFactor_eq_map hg']
    exact le_iSup (fun e => ((𝔟.b e).pullback (linFactorZeroPow (g.map Λ.φ) e)).map (trunc K _ e)) _
  · simp only [dimOf_pull_eq_sum Λ.q_pos, dimOf_eq_mul _ hg, dimOf_eq_mul _ hg', pull_eq2, ← Finset.sum_mul, ← Nat.cast_sum,
      sum_fin_eq Λ.q_pos, le_refl]

theorem ptMatrix_one_eq_ptMatrix (s : OnePoint K) : ptMatrix (Λ.up 1 s) = (ptMatrix s).map Λ.φ := by
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;> simp [ptMatrix, Struct34.up]

end NSDegNatDegree
end ProjLine
end CoreLib
