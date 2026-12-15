module

public import Arithmetic.CoreLib.GlobalSystem.EqInlAuxSumEqMul

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace GlobalSystem
namespace NSEq5
variable {A : GlobalSystem} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {α s s' : ℝ}

theorem existsFin_aux_add {S : A.M.Sub ι} {T : A.M.Sub κ} (hS : A.ExistsFinImp5 S α s) (hT : A.ExistsFinImp5 T α s') :
    A.ExistsFinImp5 (aux51 S T) α (s + s') := by
  have h1 : flat (aux51 S T) = T := eq182 fun x => by
    rw [mem_flat_one_iff_elim, mem_aux_one_iff_inl]
    exact and_iff_right S.1.zero_mem
  have h2 : aux50 (aux51 S T) = S := eq182 fun x => by
    simp only [mem_aux_one_iff_exists_elim_mem, mem_aux_one_iff_inl]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨0, h, T.1.zero_mem⟩⟩
  exact (ExistsFinImp5.add_sumPrimes_eqInl_add (h1.symm ▸ hT) (h2.symm ▸ hS)).mono (le_add_of_nonneg_right ENNReal.toReal_nonneg)

def sumSumSumCommTheoremSub (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) : A.M.Sub ((ι ⊕ μ) ⊕ (κ ⊕ ν)) :=
  aux21 (Equiv.sumSumSumComm ι κ μ ν) (aux51 X (aux51 Y Z))

theorem elim_mem_sumSum_one (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) (x : ι ⊕ μ → A.M.W)
    (z : κ ⊕ ν → A.M.W) : Sum.elim x z ∈ (sumSumSumCommTheoremSub X Y Z).1 ↔
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) ∈ X.1 ∧ (fun m => x (.inr m)) ∈ Y.1 ∧
        (fun n => z (.inr n)) ∈ Z.1 := by
  rw [sumSumSumCommTheoremSub, mem_aux_one_iff_mem, mem_aux_one_iff_inl, mem_aux_one_iff_inl]
  refine and_congr (iff_of_eq ?_) Iff.rfl
  congr 1
  ext (i | k) <;> rfl

theorem flat_sumSum_eq_aux (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    flat (sumSumSumCommTheoremSub X Y Z) = aux51 (flat X) Z :=
  eq182 fun x => by
    rw [mem_flat_one_iff_elim, elim_mem_sumSum_one, mem_aux_one_iff_inl, mem_flat_one_iff_elim]
    exact and_congr Iff.rfl (and_iff_right Y.1.zero_mem)

theorem aux_sumSum_eq_aux (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    aux50 (sumSumSumCommTheoremSub X Y Z) = aux51 (aux50 X) Y :=
  eq182 fun x => by
    simp only [mem_aux_one_iff_exists_elim_mem, elim_mem_sumSum_one, mem_aux_one_iff_inl]
    exact ⟨fun ⟨z, h, h', _⟩ => ⟨⟨_, h⟩, h'⟩, fun ⟨⟨z, h⟩, h'⟩ => ⟨Sum.elim z 0, h, h', Z.1.zero_mem⟩⟩

theorem sumPrimes_eqInl_le_sumPrimes (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.sumPrimesOfReal (eqInlOne ι κ) X ≤ A.sumPrimesOfReal (eqInlOne _ _) (sumSumSumCommTheoremSub X Y Z) := by
  rw [sumSumSumCommTheoremSub, sumPrimes_aux_eq_sumPrimes _ (.refl _) (t := Matrix.fromBlocks (eqInlOne ι κ) 0 0 (eqInlOne μ ν)), sumPrimes_fromBlocks_zero_aux]
  · exact le_self_add
  · rintro (k | k) ((i | i) | (i | i))
    case h.inl.inl.inl => by_cases hi : i = k <;> simp [eqInlOne, Equiv.sumSumSumComm, hi]
    case h.inr.inr.inl => by_cases hi : i = k <;> simp [eqInlOne, Equiv.sumSumSumComm, hi]
    all_goals simp [eqInlOne]

theorem existsFin_aux_add_eqInl {X : A.M.Sub (ι ⊕ κ)} {Y : A.M.Sub μ} {Z : A.M.Sub ν} (hX : A.Struct70 X) (hY : A.Struct70 Y)
    (eqGt5 : A.Struct70 Z) (hopen : A.ExistsFinImp5 (aux51 (flat X) Z) α s') (e3 : A.ExistsFinImp5 (aux51 (aux50 X) Y) α s) :
    A.ExistsFinImp5 (aux51 X (aux51 Y Z)) α (s + s' + A.fn119 (eqInlOne ι κ) X) := by
  rw [← flat_sumSum_eq_aux X Y Z] at hopen
  rw [← aux_sumSum_eq_aux X Y Z] at e3
  have hw : A.Struct70 (sumSumSumCommTheoremSub X Y Z) := struct_map_sub _ (struct_aux2 hX (struct_aux2 hY eqGt5))
  refine (Eq2.symm ⟨_, rfl⟩).existsFin5 ((hopen.add_sumPrimes_eqInl_add e3).mono ?_)
  rw [eq369 (sumPrimes_ne _ hX)]
  gcongr
  · exact sumPrimes_ne _ hw
  · exact sumPrimes_eqInl_le_sumPrimes X Y Z

theorem existsFin_aux_mul_dimOf {X : A.M.Sub (ι ⊕ κ)} (hX : A.Struct70 X) (hmid : A.ExistsFinImp5 (aux51 (flat X) (aux50 X)) α s)
    (q : ℕ) :
    A.ExistsFinImp5 (aux51 (aux50 X) (aux10 q X)) α (α * FinSystem.dimOf (aux50 X) + q * (s + A.fn119 (eqInlOne ι κ) X)) := by
  induction q with
  | zero => simpa using (aux269 _ (aux10 0 X)).symm.existsFin5 (ExistsFinImp5.mul_dimOf (aux50 X) α)
  | succ q ih =>
    have h := existsFin_aux_add_eqInl hX (struct_aux q hX) (struct_map_sub _ hX) hmid ih
    have e : Eq2 (aux51 X (aux51 (aux10 q X) (aux50 X))) (aux51 (aux50 X) (aux10 (q + 1) X)) :=
      (aux438 _ _ _).symm.trans (((aux_add_one q X).aux51 (.aux37 _)).trans (aux454 _ _))
    refine (e.existsFin5 h).mono (le_of_eq ?_)
    push_cast
    ring

theorem existsFin_aux_add_one {X : A.M.Sub (ι ⊕ κ)} (hX : A.Struct70 X) (hmid : A.ExistsFinImp5 (aux51 (flat X) (aux50 X)) α s)
    (q : ℕ) : A.ExistsFinImp5 (aux10 (q + 1) X) α (α * FinSystem.dimOf X + q * s + (q + 1) * A.fn119 (eqInlOne ι κ) X) := by
  have h := existsFin_aux_add_eqInl hX (struct_aux q hX) (struct_bot_sub2 (ι := Empty))
    ((aux269 _ _).symm.existsFin5 (ExistsFinImp5.mul_dimOf (flat X) α)) (existsFin_aux_mul_dimOf hX hmid q)
  have e : Eq2 (aux51 X (aux51 (aux10 q X) (⊥ : A.M.Sub Empty))) (aux10 (q + 1) X) :=
    ((Eq2.aux37 X).aux51 (aux269 _ _)).trans (aux_add_one q X)
  refine (e.existsFin5 h).mono (le_of_eq ?_)
  rw [← dimOf_flat_add_dimOf X]
  ring

theorem existsFin_aux_sub_mul {θ : Type} [Fintype θ] {I : A.M.Sub ι} {K : A.M.Sub κ} {U : μ → A.M.Sub Unit}
    {S : A.M.Sub ν} {T : A.M.Sub θ} (hU : ∀ j, U j ∈ A.fn143) (hc : Eq2 (aux51 (aux51 I K) (ProjLine.boxProd U)) (aux51 S T))
    (hl : FinSystem.dimOf K + FinSystem.dimOf I = FinSystem.dimOf S) (n : ℕ) (h : A.ExistsFinImp5 (aux10 n S) α s) :
    A.ExistsFinImp5 (aux51 (aux10 n K) (aux10 n I)) α (s - n * ∑ j, Real.binEntropy (FinSystem.dimOf (U j))) := by
  have hT : FinSystem.dimOf T = ∑ j, FinSystem.dimOf (U j) := by
    have := hc.dimOf_eq_dimOf3
    simp only [FinSystem.dimOf_oplus_sub_eq, dimOf_boxProd_eq_sum_dimOf] at this
    linarith
  have e : Eq2 (aux51 (aux10 n S) (aux10 n T))
      (aux51 (aux51 (aux10 n K) (aux10 n I)) (ProjLine.boxProd fun p : μ × Fin n => U p.1)) := by
    rw [← aux_boxProd_eq_boxProd_fin_eq_gt]
    exact (aux487 n S T).symm.trans <| (hc.symm.aux10 n).trans <|
      (aux487 n (aux51 I K) (ProjLine.boxProd U)).trans <|
        ((aux487 n I K).trans (aux454 _ _)).aux51 (.aux37 _)
  have h' := ExistsFinImp5.aux55 (U := fun p : μ × Fin n => U p.1) (fun p => hU p.1)
    (e.existsFin5 (existsFin_aux_add h (ExistsFinImp5.mul_dimOf (aux10 n T) α)))
  refine h'.mono (le_of_eq ?_)
  simp only [sumMulDimOf, dimOf_aux_eq_mul, hT, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

end NSEq5
end GlobalSystem
end CoreLib
