module

public import Arithmetic.CoreLib.ProjLine.TheoremImpStep

@[expose] public section

namespace CoreLib.ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K} {n : ℕ} {U : Fin n → M.Sub Unit} {T : Matrix (Fin n) (Fin n) K}

theorem boxProd_map_le_boxProd (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) : (boxProd U).map T ≤ boxProd U := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_boxProd_one_iff_eq_gt_mem U _).2 fun i => ?_
  have e : (fun _ : Unit => actOn M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
    funext u
    simp [actOn]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge i j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((mem_boxProd_one_iff_eq_gt_mem U x).1 hx j))

theorem boxProd_pullback_eq_boxProd (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) (hd : ∀ i, T i i ≠ 0) :
    (boxProd U).pullback T = boxProd U := by
  refine le_antisymm (fun x hx => (mem_boxProd_one_iff_eq_gt_mem U x).2 fun i => ?_) fun x hx => boxProd_map_le_boxProd hU hT ⟨x, hx, rfl⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have e : (fun _ : Unit => x i) = (T i i)⁻¹ • ((fun _ : Unit => actOn M.W T x i) -
        ∑ j ∈ Finset.univ.erase i, T i j • fun _ : Unit => x j) := by
      funext u
      simp [actOn, smul_smul, hd i]
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ((mem_boxProd_one_iff_eq_gt_mem U _).1 hx i) (Submodule.sum_mem _ fun j hj => ?_))
    rcases (Finset.ne_of_mem_erase hj).lt_or_gt with h | h
    · exact Submodule.smul_mem _ _ (hU h.le (ih j h))
    · rw [hT i j h, zero_smul]
      exact Submodule.zero_mem _

end CoreLib.ProjLine
