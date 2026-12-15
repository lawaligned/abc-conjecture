module

public import Arithmetic.CoreLib.EqGtLeAddCardMulAverageImports
public import Arithmetic.CoreLib.ProjLine.Lemmas4Imports
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRel

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace NSZeroEqOne
universe u
open LatticeSystem LatticeSystem.Sub

section PP
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem along_eq_gt_le (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) :
    (U i).along (fun j => v j i) ≤ fn46 v U :=
  Finset.le_sup (f := fun i => (U i).along fun j => v j i) (Finset.mem_univ i)

theorem le150 {v : Matrix ρ κ R} {U : κ → M.Sub Unit} {B : M.Sub ρ}
    (h : ∀ i, (U i).along (fun j => v j i) ≤ B) : fn46 v U ≤ B := Finset.sup_le fun i _ => h i

theorem le230 (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : fn46 v U ≤ fn46 v V :=
  le150 fun i => (along_along _ (h i)).trans (along_eq_gt_le v V i)

theorem fromCols_eq (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    fn46 (Matrix.fromCols v v') U = fn46 v (fun i => U (.inl i)) ⊔ fn46 v' fun i => U (.inr i) := by
  refine le_antisymm (le150 ?_) (sup_le (le150 fun i => ?_) (le150 fun i => ?_))
  · rintro (i | i)
    · exact (along_eq_gt_le v (fun i => U (.inl i)) i).trans le_sup_left
    · exact (along_eq_gt_le v' (fun i => U (.inr i)) i).trans le_sup_right
  · exact along_eq_gt_le (Matrix.fromCols v v') U (.inl i)
  · exact along_eq_gt_le (Matrix.fromCols v v') U (.inr i)

theorem along_le_pow (v : ρ → R) (U : M.Sub Unit) : U.along v ≤ U.pow ρ := by
  have h := pow_map_le_pow (Matrix.of fun i (_ : Unit) => v i) U
  rwa [pow_unit_eq2] at h

theorem mem_one_matrix_one [DecidableEq ρ] {U : ρ → M.Sub Unit} {x : ρ → M.W} :
    x ∈ (fn46 (1 : Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  constructor
  · intro hx j
    have h : fn46 (1 : Matrix ρ ρ R) U ≤ (U j).pullback (eqOneZeroTheoremCommRing R fun _ => j) := le150 fun i y hy => by
      obtain ⟨w, hw, rfl⟩ := mem_along_one_iff_exists_eq.1 hy
      rw [mem_pullback_eqOne_one]
      by_cases e : j = i
      · subst e
        simpa only [Matrix.one_apply_eq, one_smul] using hw
      · simp only [Matrix.one_apply_ne e, zero_smul]
        exact (U j).1.zero_mem
    exact mem_pullback_eqOne_one.1 (h hx)
  · intro h
    have e : x = ∑ i, fun j => (1 : Matrix ρ ρ R) j i • x i := by
      funext j
      simp [Matrix.one_apply]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => along_eq_gt_le 1 U i (mem_along_one_iff_exists_eq.2 ⟨x i, h i, rfl⟩)

theorem one_matrix_pow_eq [DecidableEq ρ] (U : ρ → M.Sub Unit) (V : M.Sub Unit) :
    fn46 (1 : Matrix ρ ρ R) U ⊓ V.pow ρ = fn46 1 fun j => V ⊓ U j :=
  eq213 fun x => by
    simp only [mem_one_iff_mem_one_and_mem, mem_one_matrix_one, mem_one_iff_eq_gt_mem]
    exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩

omit [Fintype ρ] in
theorem existsEq [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : ExistsEqOne v) : ExistsEq v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]
end PP

section Rel
variable {R : Type} [CommRing R] (M : LatticeSystemRelFintypeSubImp.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem rel_le_rel_add_rel5 (A A' B : M.toLatticeSystem.Sub ρ) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B :=
  le_self_add.trans (M.rel_add_rel_le_rel_add_rel A A' B)

theorem rel_le_sum_rel (v : Matrix ρ κ R) (U : κ → M.toLatticeSystem.Sub Unit) (B : M.toLatticeSystem.Sub ρ) :
    M.rel (fn46 v U) B ≤ ∑ i, M.rel ((U i).along fun j => v j i) B := by
  classical
  unfold fn46
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [M.rel2 bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (rel_le_rel_add_rel5 M _ _ _).trans (add_le_add le_rfl ih)

theorem sum_mem_range_rel {A : ℕ → M.toLatticeSystem.Sub ρ} (h : Monotone A) (n : ℕ) :
    ∑ k ∈ Finset.range n, M.rel (A (k + 1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, M.rel_eq_zero2]
  | succ n ih =>
    have e : M.rel (A (n + 1)) (A 0) = M.rel (A (n + 1)) (A n) + M.rel (A n) (A 0) :=
      M.rel_add (h n.zero_le) (h n.le_succ)
    rw [Finset.sum_range_succ, ih, e, add_comm]
end Rel

section FinSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K} {ρ : Type} [Fintype ρ]

theorem boxProd_eq_one_matrix [DecidableEq ρ] (U : ρ → M.Sub Unit) : ProjLine.boxProd U = fn46 (1 : Matrix ρ ρ K) U := by
  have e : ProjLine.boxProd U = ⨅ j, (U j).pullback (eqOneZeroTheoremCommRing K fun _ : Unit => j) := rfl
  rw [e]
  refine le_antisymm (fun x hx => mem_one_matrix_one.2 fun j => ?_) (le_iInf fun j x hx => ?_)
  · exact mem_pullback_eqOne_one.1 (iInf_le (fun j => (U j).pullback (eqOneZeroTheoremCommRing K fun _ : Unit => j)) j hx)
  · exact mem_pullback_eqOne_one.2 (mem_one_matrix_one.1 hx j)

theorem dimOf_sub_dimOf_le {A B : M.Sub ρ} (h : A ≤ B) (C : M.Sub ρ) :
    FinSystem.dimOf (B ⊔ C) - FinSystem.dimOf B ≤ FinSystem.dimOf (A ⊔ C) - FinSystem.dimOf A := by
  have h₁ := ModularVal.rel_le_rel3 C h
  rwa [ModularVal.rel_eq_sub, ModularVal.rel_eq_sub, sup_comm C, sup_comm C] at h₁

theorem dimOf_along_sub_dimOf (v : ρ → K) {U U' : M.Sub Unit} (h : U ≤ U') {B : M.Sub ρ} (hB : U.along v ≤ B) :
    FinSystem.dimOf (B ⊔ U'.along v) - FinSystem.dimOf B ≤ FinSystem.dimOf U' - FinSystem.dimOf U := by
  refine (dimOf_sub_dimOf_le hB _).trans ?_
  rw [sup_eq_right.2 (along_along v h), ← FinSystem.rel_toReal_eq_dimOf (along_along v h), ← FinSystem.rel_toReal_eq_dimOf h]
  exact ENNReal.toReal_mono (FinSystem.rel_ne6 _ _) (M.toLatticeSystemRelFintypeSubImp.rel_le_rel6 _ _ _)

theorem dimOf_eq_one_matrix [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    FinSystem.dimOf (M := M) (fn46 (1 : Matrix ρ ρ K) U) = ∑ j, FinSystem.dimOf (U j) := by
  unfold fn46
  induction (Finset.univ : Finset ρ) using Finset.induction_on with
  | empty => simp [FinSystem.dimOf_bot_sub_eq]
  | insert i s hi ih =>
    have hcol : FinSystem.dimOf (M := M) ((U i).along fun j => (1 : Matrix ρ ρ K) j i) = FinSystem.dimOf (U i) := by
      have hs : eqOneZeroTheoremCommRing K (fun _ : Unit => i) * Matrix.of (fun j (_ : Unit) => (1 : Matrix ρ ρ K) j i) = 1 := by
        ext
        simp [eqOne_mul_eq_submatrix]
      have := FinSystem.dimOf_eq_dimOf_map (Matrix.of fun j (_ : Unit) => (1 : Matrix ρ ρ K) j i) (U i)
      rw [pullback_bot_sub_eq2 hs, inf_bot_eq, FinSystem.dimOf_bot_sub_eq, add_zero] at this
      exact this.symm
    have h6 : (s.sup fun k => (U k).along fun j => (1 : Matrix ρ ρ K) j k) ≤
        (⊥ : M.Sub Unit).pullback (eqOneZeroTheoremCommRing K fun _ => i) := Finset.sup_le fun k hk y hy => by
      obtain ⟨w, -, rfl⟩ := mem_along_one_iff_exists_eq.1 hy
      have e : i ≠ k := fun e => hi (e ▸ hk)
      refine mem_pullback_eqOne_one.2 (Sub.mem_bot_sub_one_iff_eq_zero.2 ?_)
      funext
      simp [Matrix.one_apply_ne e]
    have hinf : ((U i).along fun j => (1 : Matrix ρ ρ K) j i) ⊓
        (s.sup fun k => (U k).along fun j => (1 : Matrix ρ ρ K) j k) = ⊥ := bot_unique fun y hy => by
      obtain ⟨w, -, rfl⟩ := mem_along_one_iff_exists_eq.1 hy.1
      have h₀ := congrFun (Sub.mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_eqOne_one.1 (h6 hy.2))) ()
      simp only [Matrix.one_apply_eq, one_smul, Pi.zero_apply] at h₀
      refine Sub.mem_bot_sub_one_iff_eq_zero.2 ?_
      funext
      simp [h₀]
    have h8 := FinSystem.dimOf_add_dimOf_eq_dimOf_add_dimOf (M := M) ((U i).along fun j => (1 : Matrix ρ ρ K) j i)
      (s.sup fun k => (U k).along fun j => (1 : Matrix ρ ρ K) j k)
    rw [hinf, FinSystem.dimOf_bot_sub_eq, add_zero, hcol, ih] at h8
    rw [Finset.sup_insert, Finset.sum_insert hi, h8]
end FinSystem

end NSZeroEqOne
end CoreLib
