module

public import Arithmetic.CoreLib.DegreeFn.SubSumTrivEq
public import Arithmetic.CoreLib.DegreeFn.StructBoxProd
import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib
namespace NSStruct
open GlobalSystem LatticeSystem.Sub Matrix
variable {A : GlobalSystem} (d : DegreeFn A) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Γ : A.M.Sub ι} {S : A.M.Sub κ} (r : Matrix κ ι ℤ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem castMat_fromCols_one_matrix : castMat ℚ (fromCols r (1 : Matrix κ κ ℤ)) = fromCols (castMat ℚ r) 1 := by
  ext k (i | i) <;> simp [one_apply]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem castMat_fromCols_one_matrix_zero_matrix_eq : castMat ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
  ext k (i | i) <;> simp [one_apply]

theorem fn106 (Γ : A.M.Sub ι) (S : A.M.Sub κ) :
    aux23 (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) (botEq (fromCols r (1 : Matrix κ κ ℤ)) (aux51 Γ S)) =
            Γ ⊓ S.pullback (castMat ℚ r) ∧
      botEq (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) (botEq (fromCols r (1 : Matrix κ κ ℤ)) (aux51 Γ S)) = ⊥ := by
  have h6 : ∀ {x}, x ∈ (botEq (fromCols r (1 : Matrix κ κ ℤ)) (aux51 Γ S)).1 ↔
      ((fun i => x (.inl i)) ∈ Γ.1 ∧ (fun k => x (.inr k)) ∈ S.1) ∧
        actOn A.M.W (castMat ℚ r) (fun i => x (.inl i)) = -fun k => x (.inr k) := by
    intro x
    simp only [botEq, castMat_fromCols_one_matrix, mem_one_iff_mem_one_and_mem, mem_oplus_one_iff_eq_gt_inl, mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, actOn_fromCols_eq_actOn, actOn_one_matrix_eq2,
      eq_neg_iff_add_eq_zero]
  have fst : ∀ x, actOn A.M.W (castMat ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))) x = fun i => x (.inl i) :=
    fun x => by rw [castMat_fromCols_one_matrix_zero_matrix_eq, actOn_fromCols_eq_actOn, actOn_one_matrix_eq2, actOn_zero_eq_zero, add_zero]
  refine ⟨eq213 fun y => ⟨?_, fun hy => ?_⟩, le_bot_iff.1 fun x hx => mem_bot_sub_one_iff_eq_zero.2 ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨⟨h₁, h₂⟩, e⟩ := h6.1 hx
    rw [fst]
    exact ⟨h₁, mem_pullback_one_iff_actOn_mem_one.2 (e ▸ S.1.neg_mem h₂)⟩
  · exact ⟨Sum.elim y (-actOn A.M.W (castMat ℚ r) y), h6.2 ⟨⟨hy.1, S.1.neg_mem hy.2⟩, (neg_neg _).symm⟩, fst _⟩
  · have h₁ : (fun i => x (.inl i)) = 0 := fst x ▸ mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_one_iff_actOn_mem_one.1 hx.2)
    have h₂ := (h6.1 hx.1).2
    rw [h₁, LinearMap.map_zero, zero_eq_neg] at h₂
    funext k
    cases k
    exacts [congrFun h₁ _, congrFun h₂ _]

theorem aux_fromCols_one_matrix (h : FinSystem.dimOf Γ + FinSystem.dimOf S = FinSystem.dimOf (Γ ⊓ S.pullback (castMat ℚ r)) + Fintype.card κ) :
    aux23 (fromCols r (1 : Matrix κ κ ℤ)) (aux51 Γ S) = ⊤ := by
  have h₁ := FinSystem.dimOf_eq_dimOf_map (castMat ℚ (fromCols r (1 : Matrix κ κ ℤ))) (aux51 Γ S)
  have h₂ := FinSystem.dimOf_eq_dimOf_map (castMat ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)))
    (botEq (fromCols r (1 : Matrix κ κ ℤ)) (aux51 Γ S))
  have e₁ := congrArg FinSystem.dimOf (fn106 r Γ S).1
  have e₂ := congrArg FinSystem.dimOf (fn106 r Γ S).2
  rw [FinSystem.dimOf_bot_sub_eq] at e₂
  rw [FinSystem.dimOf_oplus_sub_eq] at h₁
  refine FinSystem.eq282 le_top ?_
  rw [FinSystem.dimOf_top_sub_eq, A.mass]
  linarith

theorem degAdd_add_degAdd_add (ν : Struct24 A) (hΓ : A.Struct70 Γ) (hS : A.Struct70 S)
    (top : aux23 (fromCols r (1 : Matrix κ κ ℤ)) (aux51 Γ S) = ⊤) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp)
    {q : ℚ} (hq : 0 < q) :
    d.degAddSum ν Γ + d.degAddSum ν S + ∑ ℓ ∈ s, Real.log ℓ * A.relInclOfMapCastMatInclOf ℓ (fromCols r (1 : Matrix κ κ ℤ)) (aux51 Γ S) +
        FinSystem.dimOf S * Real.log q - d.prodOneSubDimOf (aux51 Γ S) (fromCols (castMat ℚ r) (q • 1)) -
        mulLogMul (Fintype.card ι + Fintype.card κ) ≤ d.degAddSum ν (Γ ⊓ S.pullback (castMat ℚ r)) := by
  have hsum := struct_aux2 hΓ hS
  have hK := struct_botEq (fromCols r (1 : Matrix κ κ ℤ)) hsum
  have h₁ := d.degAdd_sub_degAdd_botEq ν (fromCols r (1 : Matrix κ κ ℤ)) hsum s hs
  have h₂ := d.degAdd_sub_degAdd_botEq ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have scale := d.prodOne_aux_fromCols_smul_add_prodOne_aux hΓ hS (castMat ℚ r) (1 : Matrix κ κ ℚ) hq.ne'
  have cut := d.prodOne_fromCols_one_matrix_zero_matrix_le (struct43 hsum (struct_pullback_sub (fromCols (castMat ℚ r) (q • (1 : Matrix κ κ ℚ))) struct_bot_sub2))
  rw [top, d.degAdd_top_sub_eq, d.degAdd_aux_eq_degAdd ν hΓ hS, ← d.prodOne_castMat_eq hsum, castMat_fromCols_one_matrix] at h₁
  rw [(fn106 r Γ S).1, (fn106 r Γ S).2, d.degAdd_bot_sub_eq, Finset.sum_empty, ← d.prodOne_castMat_eq hK, castMat_fromCols_one_matrix_zero_matrix_eq] at h₂
  rw [LatticeSystem.Sub.map_one_matrix_eq, abs_of_pos (Rat.cast_pos.2 hq), ← castMat_fromCols_one_matrix] at scale
  rw [← castMat_fromCols_one_matrix] at h₁
  linarith

end NSStruct
end CoreLib
