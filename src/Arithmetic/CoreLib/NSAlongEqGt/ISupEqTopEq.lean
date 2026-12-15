module

public import Arithmetic.CoreLib.GaussianRealZeroOneRealAbs
public import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing
public import Arithmetic.CoreLib.RFiltration.TendstoEqGtDistAuxAtTopZero

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib.NSAlongEqGt2
open LatticeSystem.Sub FinSystem
universe u

variable {K : Type} [Field K] {M : FinSystem.{u} K} {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

theorem zero_le_dimOf (A : M.Sub ρ) : 0 ≤ dimOf A := ValLattice.zero_le28 A
theorem dimOf_le_dimOf2 {A B : M.Sub ρ} (h : A ≤ B) : dimOf A ≤ dimOf B := strictMono_dimOf_sub_imp.monotone h

theorem dimOf_eq_map_sub (t : Matrix ρ' ρ K) {A B : M.Sub ρ} (h : B ≤ A) :
    dimOf (M := M) (A.map t) - dimOf (M := M) (B.map t) ≤ dimOf A - dimOf B := by
  have := dimOf_le_dimOf2 (inf_le_inf_right (pullback t ⊥) h)
  linarith [dimOf_eq_dimOf_map t A, dimOf_eq_dimOf_map t B]

theorem dimOf_eq_map_le_dimOf (t : Matrix ρ' ρ K) (A : M.Sub ρ) : dimOf (M := M) (A.map t) ≤ dimOf A := by
  simpa only [LatticeSystem.Sub.bot_sub_map_eq, dimOf_bot_sub_eq, sub_zero] using dimOf_eq_map_sub t (bot_le : ⊥ ≤ A)

theorem dimOf_eq_map_eq_dimOf2 [DecidableEq ρ] {t : Matrix ρ' ρ K} {s : Matrix ρ ρ' K} (h : s * t = 1) (A : M.Sub ρ) :
    dimOf (M := M) (A.map t) = dimOf A := by
  rw [dimOf_eq_dimOf_map t A, pullback_bot_sub_eq2 h, inf_bot_eq, dimOf_bot_sub_eq, add_zero]

theorem rel_le_rel6 (t : Matrix ρ' ρ K) (A B : M.Sub ρ) :
    ModularVal.rel (L := M.Sub ρ') (A.map t) (B.map t) ≤ ModularVal.rel A B :=
  (sub_le_sub_left (dimOf_le_dimOf2 (map_le_map t A B)) _).trans (dimOf_eq_map_sub t inf_le_left)

section
omit [Fintype κ] [Fintype κ']
theorem along_eq_gt_le_iSup (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) (i : κ) :
    along (fun j => (v j i : K)) (U i) ≤ iSupAlongEq v U := le_iSup (fun i => along (fun j => (v j i : K)) (U i)) i

theorem iSup_le4 {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit} {S : M.Sub ρ}
    (h : ∀ i, along (fun j => (v j i : K)) (U i) ≤ S) : iSupAlongEq v U ≤ S := iSup_le h

theorem monotone_iSup_eq (v : Matrix ρ κ ℤ) : Monotone (iSupAlongEq (M := M) v) :=
  fun _ _ h => iSup_mono fun i => along_along _ (h i)

theorem iSup_eq_bot_eq (v : Matrix ρ κ ℤ) : iSupAlongEq (M := M) v ⊥ = ⊥ :=
  le_bot_iff.1 (iSup_le4 fun _ => (LatticeSystem.Sub.bot_sub_map_eq _).le)

theorem iSup_eq_top [DecidableEq ρ] {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit}
    (h : ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0) : iSupAlongEq v U = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  rw [← Finset.univ_sum_single x]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨i, hU, fn94⟩ := h j
  refine along_eq_gt_le_iSup v U i (mem_along_one_iff_exists_eq.2 ⟨x j, hU ▸ mem_top_sub_one _, funext fun j' => ?_⟩)
  by_cases e : j' = j <;> simp [fn94, e]

theorem iSup_eq_top_eq [DecidableEq ρ] {v : Matrix ρ κ ℤ} (fn94 : ExistsEqOne v) : iSupAlongEq (M := M) v ⊤ = ⊤ :=
  iSup_eq_top fun j => (fn94 j).imp fun _ h => ⟨rfl, h⟩

theorem iSup_map_castMat_eq (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    (iSupAlongEq v U).map (castMat K p) = iSupAlongEq (p * v) U := by
  refine ((galoisConnection_map_eq_pullback (castMat K p)).l_iSup (f := fun i => along (fun j => (v j i : K)) (U i))).trans
    (iSup_congr fun i => ?_)
  rw [along_map_eq_along]
  congr 1
  funext j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem iSup_fromCols_eq_iSup (v : Matrix ρ κ ℤ) (v' : Matrix ρ κ' ℤ) (U : κ ⊕ κ' → M.Sub Unit) :
    iSupAlongEq (Matrix.fromCols v v') U = iSupAlongEq v (fun i => U (.inl i)) ⊔ iSupAlongEq v' fun i => U (.inr i) :=
  iSup_sum

theorem iSup_zero_matrix_eq (U : κ → M.Sub Unit) : iSupAlongEq (0 : Matrix ρ κ ℤ) U = ⊥ :=
  le_bot_iff.1 (iSup_le4 fun i => by
    rintro x hx
    obtain ⟨w, -, rfl⟩ := mem_along_one_iff_exists_eq.1 hx
    exact mem_bot_sub_one_iff_eq_zero.2 (by funext j; simp))

theorem along_eq_gt_mul {q : K} (hq : q ≠ 0) (w : ρ → K) (U : M.Sub Unit) : along (fun j => q * w j) U = along w U :=
  map_smul_eq_map2 hq.isUnit (Matrix.of fun j (_ : Unit) => w j) U
end

theorem rel_iSup_le_sum (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    ModularVal.rel (iSupAlongEq v U) (iSupAlongEq v V) ≤ ∑ i, ModularVal.rel (U i) (V i) := by
  rw [iSupAlongEq, ← Finset.sup_univ_eq_iSup]
  exact (ModularVal.rel_sup_le_sum_mem_rel _ _ _).trans (Finset.sum_le_sum fun i _ =>
    (ModularVal.rel_le_rel3 _ (along_eq_gt_le_iSup v V i)).trans (rel_le_rel6 _ _ _))

theorem dimOf_iSup_sub_dimOf_iSup_le_sum (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    dimOf (iSupAlongEq v U) - dimOf (iSupAlongEq v V) ≤ ∑ i, ModularVal.rel (U i) (V i) :=
  (sub_le_sub_left (dimOf_le_dimOf2 inf_le_right) _).trans (rel_iSup_le_sum v U V)

theorem dimOf_iSup_sub_dimOf (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) (h : V ≤ U) :
    dimOf (iSupAlongEq v U) - dimOf (iSupAlongEq v V) ≤ ∑ i, (dimOf (U i) - dimOf (V i)) := by
  refine (dimOf_iSup_sub_dimOf_iSup_le_sum v U V).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [ModularVal.rel, inf_eq_right.2 (h i)]
  rfl

theorem dimOf_iSup_one_matrix [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    dimOf (iSupAlongEq (1 : Matrix ρ ρ ℤ) U) = ∑ j, dimOf (U j) := by
  have up := dimOf_iSup_sub_dimOf (1 : Matrix ρ ρ ℤ) U ⊥ bot_le
  have low := dimOf_iSup_sub_dimOf (1 : Matrix ρ ρ ℤ) ⊤ U le_top
  rw [iSup_eq_top_eq fun j => ⟨j, fun j' => Matrix.one_apply⟩, dimOf_top_sub_eq] at low
  simp only [iSup_eq_bot_eq, Pi.bot_apply, dimOf_bot_sub_eq, sub_zero] at up
  simp only [Pi.top_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  rw [FinSystem.totalOf] at low
  linarith

omit [Fintype κ'] in
theorem iSup_mul_le_iSup (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ) {U : κ → M.Sub Unit} {U' : κ' → M.Sub Unit}
    (h : ∀ i i', q i i' ≠ 0 → U' i' ≤ U i) : iSupAlongEq (v * q) U' ≤ iSupAlongEq v U := by
  refine iSup_le4 fun i' x hx => ?_
  obtain ⟨w, hw, rfl⟩ := mem_along_one_iff_exists_eq.1 hx
  have e : (fun j => (((v * q) j i' : ℤ) : K) • w) = ∑ i, (q i i' : K) • fun j => (v j i : K) • w := by
    funext j
    simp [Matrix.mul_apply, Finset.sum_smul, smul_smul, mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases eq_or_ne (q i i') 0 with h₀ | h₀
  · simp [h₀]
  · exact Submodule.smul_mem _ _ (along_eq_gt_le_iSup v U i (mem_along_one_iff_exists_eq.2 ⟨w, h i i' h₀ hw, rfl⟩))

section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
  (U : κ ⊕ κ' → M.Sub Unit)

omit [DecidableEq ρ'] in
private theorem dimOf_iSup_fromRows_zero (V : κ → M.Sub Unit) :
    dimOf (iSupAlongEq (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) V) = dimOf (iSupAlongEq v V) := by
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    simp [Matrix.fromRows_mul]
  rw [e, ← iSup_map_castMat_eq]
  refine dimOf_eq_map_eq_dimOf2 (s := Matrix.fromCols 1 0) ?_ _
  ext j j'
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem dimOf_iSup_eq_gt_inl_add_dimOf : dimOf (iSupAlongEq v fun i => U (.inl i)) + dimOf (iSupAlongEq v' fun i => U (.inr i)) ≤
    dimOf (iSupAlongEq (Matrix.fromBlocks v w 0 v') U) := by
  let p : Matrix ρ' (ρ ⊕ ρ') ℤ := Matrix.fromCols 0 1
  have image : (iSupAlongEq (Matrix.fromBlocks v w 0 v') U).map (castMat K p) = iSupAlongEq v' fun i => U (.inr i) := by
    rw [iSup_map_castMat_eq, Matrix.fromCols_mul_fromBlocks, iSup_fromCols_eq_iSup]
    simp [iSup_zero_matrix_eq]
  have ker : iSupAlongEq (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) (fun i => U (.inl i)) ≤
      iSupAlongEq (Matrix.fromBlocks v w 0 v') U ⊓ pullback (castMat K p) ⊥ := by
    refine le_inf ?_ (map_le_iff_le_pullback.1 ?_)
    · rw [← Matrix.fromCols_fromRows_eq_fromBlocks, iSup_fromCols_eq_iSup]
      exact le_sup_left
    · rw [iSup_map_castMat_eq, Matrix.fromCols_mul_fromRows]
      simp [iSup_zero_matrix_eq]
  rw [dimOf_eq_dimOf_map (castMat K p) (iSupAlongEq (Matrix.fromBlocks v w 0 v') U), image, add_comm,
    ← dimOf_iSup_fromRows_zero (ρ' := ρ') v]
  exact add_le_add le_rfl (dimOf_le_dimOf2 ker)

theorem dimOf_iSup_fromBlocks_zero : dimOf (iSupAlongEq (Matrix.fromBlocks v 0 0 v') U) =
    dimOf (iSupAlongEq v fun i => U (.inl i)) + dimOf (iSupAlongEq v' fun i => U (.inr i)) := by
  refine le_antisymm ?_ (dimOf_iSup_eq_gt_inl_add_dimOf v 0 v' U)
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    simp [Matrix.fromRows_mul]
  have e' : Matrix.fromRows (0 : Matrix ρ κ' ℤ) v' =
      Matrix.fromRows (0 : Matrix ρ ρ' ℤ) (1 : Matrix ρ' ρ' ℤ) * v' := by simp [Matrix.fromRows_mul]
  rw [← Matrix.fromCols_fromRows_eq_fromBlocks, iSup_fromCols_eq_iSup, e, e', ← iSup_map_castMat_eq, ← iSup_map_castMat_eq]
  refine le_trans (le_add_of_nonneg_right (zero_le_dimOf _)) ((dimOf_add_dimOf_eq_dimOf_add_dimOf _ _).trans_le ?_)
  exact add_le_add (dimOf_eq_map_le_dimOf _ _) (dimOf_eq_map_le_dimOf _ _)
end Blocks

end CoreLib.NSAlongEqGt2
