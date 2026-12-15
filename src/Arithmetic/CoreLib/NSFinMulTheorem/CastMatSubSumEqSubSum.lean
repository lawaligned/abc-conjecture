module

public import Arithmetic.CoreLib.DegreeFn.SubSumTrivEq
public import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing
import Arithmetic.CoreLib.DegreeFn.StructBoxProd
import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelToRealEqDimOf

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib
namespace NSFinMulTheorem
open GlobalSystem LatticeSystem.Sub Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def sub_sumLog {R : Type} [CommRing R] (t : Matrix κ ι R) : Matrix κ (ι ⊕ κ) R := fromCols t (-1)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem castMat_subSum_eq_subSum (R : Type) [CommRing R] (t : Matrix κ ι ℤ) : castMat R (sub_sumLog t) = sub_sumLog (castMat R t) := by
  ext k (i | j) <;> simp [sub_sumLog, one_apply]

section Graph
variable {K : Type} [Field K] {M : FinSystem.{0} K} (t : Matrix κ ι K) (Λ : M.Sub κ)

abbrev fn106 : M.Sub (ι ⊕ κ) := (⊤ : M.Sub ι).oplus Λ ⊓ pullback (sub_sumLog t) ⊥

omit [DecidableEq ι] in
theorem mem_one_iff_inr_eq_one {x : ι ⊕ κ → M.W} : x ∈ (fn106 t Λ).1 ↔
    (fun k => x (.inr k)) ∈ Λ.1 ∧ actOn M.W t (fun i => x (.inl i)) = fun k => x (.inr k) := by
  simp only [mem_one_iff_mem_one_and_mem, mem_oplus_one_iff_eq_gt_inl, mem_top_sub_one, true_and, mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, sub_sumLog, actOn_fromCols_eq_actOn, actOn_sub_eq_sub_actOn, actOn_one_matrix_eq2,
    add_neg_eq_zero]

theorem map_eq9 : (fn106 t Λ).map (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) = Λ.pullback t := by
  refine eq213 fun y => ?_
  simp only [mem_map_one_iff_exists_mem_one, mem_one_iff_inr_eq_one, mem_pullback_one_iff_actOn_mem_one, actOn_fromCols_eq_actOn, actOn_one_matrix_eq2, actOn_zero_eq_zero, add_zero]
  constructor
  · rintro ⟨x, ⟨hx, e⟩, rfl⟩
    exact e ▸ hx
  · exact fun hy => ⟨Sum.elim y (actOn M.W t y), ⟨hy, rfl⟩, rfl⟩

theorem pullback_fromCols_one_matrix : fn106 t Λ ⊓ pullback (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) ⊥ = ⊥ := by
  refine le_bot_iff.1 fun x hx => mem_bot_sub_one_iff_eq_zero.2 ?_
  obtain ⟨hx, h₀⟩ := mem_one_iff_mem_one_and_mem.1 hx
  rw [mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, actOn_fromCols_eq_actOn, actOn_one_matrix_eq2, actOn_zero_eq_zero, add_zero] at h₀
  have h₁ := ((mem_one_iff_inr_eq_one t Λ).1 hx).2
  rw [h₀, map_zero] at h₁
  funext j
  cases j with
  | inl i => exact congrFun h₀ i
  | inr k => exact (congrFun h₁ k).symm

theorem dimOf_eq5 : FinSystem.dimOf (fn106 t Λ) = FinSystem.dimOf (M := M) (Λ.pullback t) := by
  rw [FinSystem.dimOf_eq_dimOf_map (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)), map_eq9, pullback_fromCols_one_matrix, FinSystem.dimOf_bot_sub_eq, add_zero]

omit [DecidableEq ι] in
theorem top_sub_oplus_map (h : (⊤ : M.Sub ι).map t = ⊤) : ((⊤ : M.Sub ι).oplus Λ).map (sub_sumLog t) = ⊤ := by
  rw [sub_sumLog, oplus_map_fromCols_eq, h, top_sup_eq]
end Graph

variable {A : GlobalSystem} (t : Matrix κ ι ℤ) {Λ : A.M.Sub κ}

omit [DecidableEq ι] in
theorem botEq_subSum_aux_top (Λ : A.M.Sub κ) : botEq (sub_sumLog t) (aux51 ⊤ Λ) = fn106 (castMat ℚ t) Λ := by
  rw [botEq, castMat_subSum_eq_subSum]

theorem dimOf_eq_res_red (d : DegreeFn A) (hΛ : A.Struct70 Λ) (P : Nat.Primes) :
    FinSystem.dimOf (M := (A.res P).M) ((A.red P Λ).pullback (castMat _ t)) - FinSystem.dimOf (M := A.M) (Λ.pullback (castMat ℚ t)) ≤
      A.relInclOfMapCastMatInclOf P (sub_sumLog t) (aux51 ⊤ Λ) := by
  obtain ⟨hle, hrel⟩ := A.field87 P (sub_sumLog t) (aux51 ⊤ Λ)
  have image := ENNReal.toReal_mono (relIncl_ne P (d.summable (sub_sumLog t) _ (struct_aux2 struct_top_sub hΛ))) hrel
  have below := FinSystem.dimOf_eq_dimOf_map (castMat ℚ (sub_sumLog t)) (aux51 (⊤ : A.M.Sub ι) Λ)
  have above := FinSystem.dimOf_eq_dimOf_map (castMat (AlgebraicClosureZModOne P) (sub_sumLog t)) (A.red P (aux51 (⊤ : A.M.Sub ι) Λ))
  rw [FinSystem.rel_toReal_eq_dimOf hle, A.fintypeSubDimOfEq, ← relIncl_eq_relIncl_toReal] at image
  rw [A.fintypeSubDimOfEq] at above
  rw [← dimOf_eq5, ← dimOf_eq5, fn106, fn106, ← castMat_subSum_eq_subSum, ← castMat_subSum_eq_subSum, ← red_top_sub_eq P, ← A.sub7]
  linarith

variable (d : DegreeFn A) (ν : Struct24 A)

theorem degAdd_botEq_subSum_aux (hΛ : A.Struct70 Λ) : d.degAddSum ν (botEq (sub_sumLog t) (aux51 ⊤ Λ)) ≤
    d.degAddSum ν (Λ.pullback (castMat ℚ t) : A.M.Sub ι) + mulLogMul (Fintype.card ι + Fintype.card κ) := by
  have hK := struct_botEq (sub_sumLog t) (struct_aux2 struct_top_sub hΛ)
  have cast : castMat ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
    ext i (j | j) <;> simp [one_apply]
  have fn269 := d.degAdd_sub_degAdd_botEq ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have cut := d.prodOne_fromCols_one_matrix_zero_matrix_le hK
  rw [← cast, d.prodOne_castMat_eq hK] at cut
  rw [botEq_subSum_aux_top] at fn269 cut ⊢
  rw [botEq, aux23, cast, pullback_fromCols_one_matrix, map_eq9, d.degAdd_bot_sub_eq, Finset.sum_empty] at fn269
  linarith

def mul_mul_add (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 3 * mulLogMul (m + 2 * n)

theorem degAdd_sub_degAdd_aux (hΛ : A.Struct70 Λ) {N : ℝ} (hN : 1 ≤ N) (ht : AbsLeDef (castMat ℚ t) N) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp) :
    d.degAddSum ν Λ - d.degAddSum ν (aux23 (sub_sumLog t) (aux51 ⊤ Λ)) + ∑ ℓ ∈ s, Real.log ℓ * A.relInclOfMapCastMatInclOf ℓ (sub_sumLog t) (aux51 ⊤ Λ) -
      mul_mul_add (Fintype.card ι) (Fintype.card κ) N ≤ d.degAddSum ν (Λ.pullback (castMat ℚ t) : A.M.Sub ι) := by
  have hS : A.Struct70 (aux51 (⊤ : A.M.Sub ι) Λ) := struct_aux2 struct_top_sub hΛ
  have norm : AbsLeDef (castMat ℚ (sub_sumLog t)) N := by
    rintro k (i | j)
    · simpa [sub_sumLog] using ht k i
    · by_cases h : k = j
      · simpa [sub_sumLog, h] using hN
      · simpa [sub_sumLog, h] using zero_le_one.trans hN
  have fn269 := d.degAdd_sub_degAdd_botEq ν (sub_sumLog t) hS s hs
  have law := d.prodOne_le_dimOf_eq hS (zero_lt_one.trans_le hN) norm
  have cut := degAdd_botEq_subSum_aux t d ν hΛ
  have rank : FinSystem.dimOf (aux23 (sub_sumLog t) (aux51 ⊤ Λ)) ≤ Fintype.card κ :=
    (FinSystem.dimOf_le_dimOf2 le_top).trans_eq (by rw [FinSystem.dimOf_top_sub_eq, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  have mono : mulLogMul (Fintype.card ι + Fintype.card κ) ≤ mulLogMul (Fintype.card ι + 2 * Fintype.card κ) := monotone_mulLog (by omega)
  rw [d.prodOne_castMat_eq hS, Fintype.card_sum, add_assoc, ← two_mul] at law
  rw [d.degAdd_aux_eq_degAdd ν struct_top_sub hΛ, d.degAdd_top_sub_eq, zero_add] at fn269
  rw [mul_mul_add]
  linarith

end NSFinMulTheorem
end CoreLib
