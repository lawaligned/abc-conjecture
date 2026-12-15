module

public import Arithmetic.CoreLib.NSActOnCast.SumPrimesEqZeroAnd

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace NSActOnCast
open GlobalSystem
variable {A : GlobalSystem} {ι κ κ' μ : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem actOn_castMat_eqInl_eq_inl (x : ι ⊕ κ → A.M.W) : actOn A.M.W (castMat ℚ (eqInlOne ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [actOn_eq_sum_smul, eqInlOne]

omit [Fintype ι] in
theorem actOn_castMat_eqInr_eq_elim_eq (z : κ → A.M.W) : actOn A.M.W (castMat ℚ (eqInrOne ι κ)) z = Sum.elim (fun _ => 0) z := by
  classical
  funext j
  cases j <;> simp [actOn_eq_sum_smul, eqInrOne]

theorem eqInr_transpose_mul_eqInr [DecidableEq κ] : (eqInrOne ι κ).transpose * eqInrOne ι κ = 1 := by
  ext k k'
  simp [Matrix.mul_apply, eqInrOne, Matrix.one_apply, eq_comm]

theorem botEq_eqInl_eq_aux_flat (S : A.M.Sub (ι ⊕ κ)) : botEq (eqInlOne ι κ) S = aux23 (eqInrOne ι κ) (flat S) := by
  refine eq182 fun x => ?_
  simp only [mem_one_iff_mem_one_and_mem, mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, mem_map_one_iff_exists_mem_one, actOn_castMat_eqInl_eq_inl, actOn_castMat_eqInr_eq_elim_eq]
  constructor
  · rintro ⟨hx, h0⟩
    have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
      funext j
      cases j with
      | inl i => exact (congrFun h0 i).symm
      | inr k => rfl
    exact ⟨fun k => x (.inr k), e.symm ▸ hx, e⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, rfl⟩

theorem eq503 {T T' : A.M.Sub κ} (h : aux23 (eqInrOne ι κ) T = aux23 (eqInrOne ι κ) T') : T = T' := by
  classical
  have := congrArg (aux23 (eqInrOne ι κ).transpose) h
  rwa [aux_eq_aux_mul2, aux_eq_aux_mul2, eqInr_transpose_mul_eqInr, aux23, aux23, castMat_one_matrix_eq_one, map_one_matrix_eq, map_one_matrix_eq] at this

theorem dimOf_eq_dimOf_aux (S : A.M.Sub (ι ⊕ κ)) : FinSystem.dimOf S = FinSystem.dimOf (aux50 S) + FinSystem.dimOf (flat S) := by
  classical
  have hs : castMat ℚ (eqInrOne ι κ).transpose * castMat ℚ (eqInrOne ι κ) = 1 := by
    rw [← castMat_mul_eq_castMat_mul_castMat, eqInr_transpose_mul_eqInr, castMat_one_matrix_eq_one]
  rw [FinSystem.dimOf_eq_dimOf_map (castMat ℚ (eqInlOne ι κ)) S, ← dimOf_eq_map_eq_dimOf2 hs (flat S)]
  exact congrArg (_ + FinSystem.dimOf ·) (botEq_eqInl_eq_aux_flat S)

theorem botEq_aux_eq_aux (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    botEq s (aux23 t S) = aux23 t (botEq (s * t) S) := by
  refine eq182 fun z => ?_
  simp only [mem_one_iff_mem_one_and_mem, mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, mem_map_one_iff_exists_mem_one, castMat_mul_eq_castMat_mul_castMat, actOn_mul_eq_actOn2]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    exact ⟨x, ⟨hx, h0⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, h0⟩

section Sec153
variable {p : Matrix (ι ⊕ κ') (ι ⊕ κ) ℤ} {q : Matrix κ' κ ℤ}
  (h₁ : eqInlOne ι κ' * p = eqInlOne ι κ) (h₂ : p * eqInrOne ι κ = eqInrOne ι κ' * q) (S : A.M.Sub (ι ⊕ κ))
include h₁

theorem aux_eq_aux11 : aux50 (aux23 p S) = aux50 S := by
  rw [aux50, ← aux23, aux_eq_aux_mul2, h₁]

include h₂

theorem flat_aux_eq_aux : flat (aux23 p S) = aux23 q (flat S) := by
  apply eq503 (ι := ι)
  rw [← botEq_eqInl_eq_aux_flat, botEq_aux_eq_aux, h₁, botEq_eqInl_eq_aux_flat, aux_eq_aux_mul2, aux_eq_aux_mul2, h₂]

theorem dimOf_sub_dimOf_aux :
    FinSystem.dimOf S - FinSystem.dimOf (aux23 p S) = FinSystem.dimOf (flat S) - FinSystem.dimOf (aux23 q (flat S)) := by
  rw [dimOf_eq_dimOf_aux S, dimOf_eq_dimOf_aux (aux23 p S), aux_eq_aux11 h₁, flat_aux_eq_aux h₁ h₂]
  ring

theorem relIncl_eqInl_add_relIncl (ℓ : Nat.Primes) :
    A.relInclOfMap ℓ (eqInlOne ι κ) S + A.relInclOfMap ℓ q (flat S) ≤ A.relInclOfMap ℓ (eqInlOne ι κ') (aux23 p S) + A.relInclOfMap ℓ p S := by
  classical
  rw [← relIncl_mul_add_rel, h₁, botEq_eqInl_eq_aux_flat, botEq_eqInl_eq_aux_flat, flat_aux_eq_aux h₁ h₂, inclOf_aux_eq_inclOf ℓ eqInr_transpose_mul_eqInr,
    inclOf_aux_eq_inclOf ℓ eqInr_transpose_mul_eqInr, map_eq_map_mul, h₂, ← map_eq_map_mul]
  exact add_le_add_right (rel_le_rel_map _ eqInr_transpose_mul_eqInr _ _) _

theorem sumPrimes_eqInl_add_sumPrimes :
    A.sumPrimesOfReal (eqInlOne ι κ) S + A.sumPrimesOfReal q (flat S) ≤ A.sumPrimesOfReal (eqInlOne ι κ') (aux23 p S) + A.sumPrimesOfReal p S :=
  sum_primes_ofReal_log (relIncl_eqInl_add_relIncl h₁ h₂ S)

end Sec153

def eqElimInr (ι : Type) {κ κ' : Type} (e : Option κ' ≃ κ) : Option (ι ⊕ κ') ≃ ι ⊕ κ where
  toFun o := o.elim (.inr (e none)) (Sum.map id fun k => e (some k))
  invFun := Sum.elim (fun i => some (.inl i)) fun k => (e.symm k).map .inr
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · simp
    · obtain ⟨o, rfl⟩ := e.surjective k
      cases o <;> simp

omit [Fintype κ] in
theorem eqInl_mul_symmElim_eqElim (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    eqInlOne ι κ' * symmElimSub (eqElimInr ι e) (Sum.elim 0 v) = eqInlOne ι κ := by
  classical
  ext i j
  rcases j with i' | k
  · simp [Matrix.mul_apply, eqInlOne, symmElimSub, eqElimInr, eq_comm]
  · obtain ⟨o, rfl⟩ := e.surjective k
    cases o <;> simp [Matrix.mul_apply, eqInlOne, symmElimSub, eqElimInr]

theorem symmElim_eqElim_elim_zero (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    symmElimSub (eqElimInr ι e) (Sum.elim 0 v) * eqInrOne ι κ = eqInrOne ι κ' * symmElimSub e v := by
  classical
  ext j k
  obtain ⟨o, rfl⟩ := e.surjective k
  rcases j with i | k' <;> cases o <;> simp [Matrix.mul_apply, eqInrOne, symmElimSub, eqElimInr]

theorem add_sumPrimes_eqInl_add {T : A.M.Sub κ} {a' : κ → ℝ} {c' : κ → ℕ} {X' y'} (h' : A.AbsNilFintype κ T a' c' X' y')
    {a : ι → ℝ} {c : ι → ℕ} {X y} (S : A.M.Sub (ι ⊕ κ)) (hT : T = flat S) (h : A.AbsNilFintype ι (aux50 S) a c X y) :
    ∃ X'', X' + A.sumPrimesOfReal (eqInlOne ι κ) S + X ≤ X'' ∧
      A.AbsNilFintype (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := by
  classical
  induction h' with
  | nil κ T a' c' =>
    have ht : eqInlOne ι κ = eqOneZero ℤ (Equiv.sumEmpty ι κ).symm.symm := by
      ext i j
      rcases j with i' | k
      · by_cases hi : i' = i <;> simp [eqInlOne, eqOneZero, hi]
      · exact isEmptyElim k
    obtain ⟨h0, x2⟩ := sumPrimes_eq_zero_and (Equiv.sumEmpty ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert x2 using 1
    · funext j
      rcases j with i' | k
      · rfl
      · exact isEmptyElim k
    · funext j
      rcases j with i' | k
      · rfl
      · exact isEmptyElim k
    · exact add_zero y
  | @step κ κ' _ _ e v T a' c' X' y' fn94 _ ih =>
    subst hT
    have h₁ := eqInl_mul_symmElim_eqElim (ι := ι) e v
    have h₂ := symmElim_eqElim_elim_zero (ι := ι) e v
    obtain ⟨X₁, hX, x2⟩ := ih (aux23 (symmElimSub (eqElimInr ι e) (Sum.elim 0 v)) S) (flat_aux_eq_aux h₁ h₂ S).symm
      (by rwa [aux_eq_aux11 h₁])
    have h6 := AbsNilFintype.step (eqElimInr ι e) (Sum.elim 0 v) S (Sum.elim a a') (Sum.elim c c') X₁ (y + y')
      (by rintro (i | k) hj
          · exact absurd rfl hj
          · exact fn94 k hj)
      (by convert x2 using 1 <;> funext j <;> cases j <;> rfl)
    refine ⟨A.sumPrimesOfReal (symmElimSub (eqElimInr ι e) (Sum.elim 0 v)) S + X₁, ?_, ?_⟩
    · calc A.sumPrimesOfReal (symmElimSub e v) (flat S) + X' + A.sumPrimesOfReal (eqInlOne ι κ) S + X
          = A.sumPrimesOfReal (eqInlOne ι κ) S + A.sumPrimesOfReal (symmElimSub e v) (flat S) + (X' + X) := by ring
        _ ≤ _ := add_le_add_left (sumPrimes_eqInl_add_sumPrimes h₁ h₂ S) _
        _ = A.sumPrimesOfReal (symmElimSub (eqElimInr ι e) (Sum.elim 0 v)) S +
            (X' + A.sumPrimesOfReal (eqInlOne ι κ') (aux23 (symmElimSub (eqElimInr ι e) (Sum.elim 0 v)) S) + X) := by ring
        _ ≤ _ := add_le_add_right hX _
    · rw [dimOf_sub_dimOf_aux h₁ h₂] at h6
      convert h6 using 1
      simp only [eqElimInr, Equiv.coe_fn_mk, Option.elim_none, Sum.elim_inr]
      ring

end NSActOnCast
end CoreLib
