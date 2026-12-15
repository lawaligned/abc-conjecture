module

public import Arithmetic.CoreLib.GlobalSystem.DegreeFn

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace GlobalSystem
namespace NSEq5
variable {A : GlobalSystem} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem eq182 {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' :=
  Subtype.ext (Submodule.ext h)

omit [Fintype κ] in
theorem actOn_eq_sum_smul (t : Matrix κ ι ℚ) (x : ι → A.M.W) (k : κ) : actOn A.M.W t x k = ∑ i, t k i • x i := rfl

theorem mem_map_one_iff_exists_mem_one (t : Matrix κ ι ℚ) (S : A.M.Sub ι) (x : κ → A.M.W) :
    x ∈ (LatticeSystem.Sub.map t S).1 ↔ ∃ y ∈ S.1, actOn A.M.W t y = x := Submodule.mem_map

theorem mem_pullback_one_iff_actOn_mem_one (t : Matrix κ ι ℚ) (S : A.M.Sub κ) (x : ι → A.M.W) :
    x ∈ (LatticeSystem.Sub.pullback t S).1 ↔ actOn A.M.W t x ∈ S.1 := Submodule.mem_comap

theorem mem_aux_one_iff_inl (S : A.M.Sub ι) (S' : A.M.Sub κ) (x : ι ⊕ κ → A.M.W) :
    x ∈ (aux51 S S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

theorem mem_piProd_one_iff_eq_gt {J : Type} [Fintype J] (S : J → A.M.Sub ι) (x : ι × J → A.M.W) :
    x ∈ (LatticeSystem.Sub.piProd S : A.M.Sub (ι × J)).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (S j).1 :=
  Submodule.mem_iInf _

theorem mem_bot_sub_one_iff_eq_zero (x : ι → A.M.W) : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot ℚ

theorem mem_one_iff_mem_one_and_mem (S S' : A.M.Sub ι) (x : ι → A.M.W) : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

omit [Fintype κ] in
theorem actOn_eqOne_eq_symm (e : ι ≃ κ) (x : ι → A.M.W) : actOn A.M.W (eqOneZero ℚ e) x = fun k => x (e.symm k) := by
  ext k
  rw [actOn_eq_sum_smul, Finset.sum_eq_single (e.symm k)]
  · simp [eqOneZero]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by simp [← h])
    simp [eqOneZero, this]
  · simp

theorem actOn_castMat_eqInl_eq_inl (x : ι ⊕ κ → A.M.W) : actOn A.M.W (castMat ℚ (eqInlOne ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [actOn_eq_sum_smul, eqInlOne, apply_ite (Int.cast (R := ℚ))]

omit [Fintype ι] in
theorem actOn_castMat_eqInr_eq_elim_eq (x : κ → A.M.W) : actOn A.M.W (castMat ℚ (eqInrOne ι κ)) x = Sum.elim (fun _ => 0) x := by
  classical
  ext (i | k) <;> simp [actOn_eq_sum_smul, eqInrOne, apply_ite (Int.cast (R := ℚ))]

theorem mem_aux_one_iff_mem (e : ι ≃ κ) (S : A.M.Sub ι) (x : κ → A.M.W) : x ∈ (aux21 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  rw [mem_map_one_iff_exists_mem_one]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [actOn_eqOne_eq_symm] using hy
  · intro h
    exact ⟨_, h, by simp [actOn_eqOne_eq_symm]⟩

theorem mem_aux_one_iff_exists_elim_mem (S : A.M.Sub (ι ⊕ κ)) (x : ι → A.M.W) : x ∈ (aux50 S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  rw [mem_map_one_iff_exists_mem_one]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun k => y (.inr k), ?_⟩
    convert hy using 1
    ext (i | k) <;> simp [actOn_castMat_eqInl_eq_inl]
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by simp [actOn_castMat_eqInl_eq_inl]⟩

theorem mem_flat_one_iff_elim (S : A.M.Sub (ι ⊕ κ)) (x : κ → A.M.W) : x ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) x ∈ S.1 := by
  rw [mem_pullback_one_iff_actOn_mem_one, actOn_castMat_eqInr_eq_elim_eq]

open Classical in
theorem actOn_unit_eq_gt (j : ι) (x : ι → A.M.W) :
    actOn A.M.W (fun (_ : Unit) i => if i = j then (1 : ℚ) else 0) x = fun _ => x j := by
  ext u
  change ∑ i, (if i = j then (1 : ℚ) else 0) • x i = x j
  simp

theorem boxProd_eq (U : ι → A.M.Sub Unit) : ProjLine.boxProd U = aux21 (Equiv.uniqueProd ι Unit) (LatticeSystem.Sub.piProd U) := by
  refine le_antisymm (fun x hx => ?_) (le_iInf fun j x hx => ?_)
  · rw [mem_aux_one_iff_mem, mem_piProd_one_iff_eq_gt]
    intro j
    have := (mem_pullback_one_iff_actOn_mem_one _ _ _).1 ((iInf_le _ j : ProjLine.boxProd U ≤ _) hx)
    rwa [actOn_unit_eq_gt] at this
  · rw [mem_aux_one_iff_mem, mem_piProd_one_iff_eq_gt] at hx
    refine (mem_pullback_one_iff_actOn_mem_one _ _ _).2 ?_
    rw [actOn_unit_eq_gt]
    exact hx j

theorem mem_boxProd_one_iff_eq_gt_mem (U : ι → A.M.Sub Unit) (x : ι → A.M.W) : x ∈ (ProjLine.boxProd U).1 ↔ ∀ j, (fun _ => x j) ∈ (U j).1 := by
  rw [boxProd_eq, mem_aux_one_iff_mem, mem_piProd_one_iff_eq_gt]
  rfl

end NSEq5
end GlobalSystem
end CoreLib
