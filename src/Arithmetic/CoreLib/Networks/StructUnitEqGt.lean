module

public import Arithmetic.CoreLib.Networks.MoveFintypeImp
public import Arithmetic.CoreLib.Networks.RelEqRel
public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks.NSBotLeLe
open LatticeSystem LatticeSystem.Sub

section fn86
variable {M : LatticeSystem.{0} ℚ} {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]

theorem along_along (v : σ → ℚ) {U U' : M.Sub Unit} (h : U ≤ U') : along v U ≤ along v U' := map_le_map2 _ h

theorem along_eq_along (v : σ → ℚ) (U U' : M.Sub Unit) : along v (U ⊔ U') = along v U ⊔ along v U' := Sub.map3 _ _ _

theorem along_le_pow (v : σ → ℚ) (U : M.Sub Unit) : along v U ≤ pow σ U := by
  simpa only [pow_unit_eq2, along] using pow_map_le_pow (Matrix.of fun i (_ : Unit) => v i) U

theorem along_eq_gt_zero (U : M.Sub Unit) : along (fun _ : σ => (0 : ℚ)) U = ⊥ :=
  le_bot_iff.1 (map_le_iff_le.2 (le_top.trans (pullback_zero_matrix_eq _).ge))

theorem pow_le_pow6 {U U' : M.Sub Unit} (h : U ≤ U') : pow σ U ≤ pow σ U' :=
  fun _ hx => Sub.mem_one_iff_eq_gt_mem.2 fun i => h (Sub.mem_one_iff_eq_gt_mem.1 hx i)

theorem along_eq_gt_le2 (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : along (fun m => q m i) (U i) ≤ fn86 q U :=
  le_sup (f := fun i => along (fun m => q m i) (U i)) (mem_univ i)

theorem le164 (q : Matrix σ ι ℚ) {U U' : ι → M.Sub Unit} (h : ∀ i, U i ≤ U' i) : fn86 q U ≤ fn86 q U' :=
  sup_mono_fun fun i _ => along_along _ (h i)

theorem le_pow21 (q : Matrix σ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    fn86 q U ≤ pow σ A :=
  Finset.sup_le fun i _ => (along_along _ (h i)).trans (along_le_pow _ _)

theorem along_le_along_pow (v : σ → ℚ) (U K : M.Sub Unit) : along v (U ⊔ K) ≤ along v U ⊔ pow σ K := by
  rw [along_eq_along]
  exact sup_le_sup_left (along_le_pow _ _) _

theorem eq162 {q q' : Matrix σ ι ℚ} {U U' : ι → M.Sub Unit} {T : M.Sub σ}
    (h : ∀ i, along (fun m => q m i) (U i) ⊔ T = along (fun m => q' m i) (U' i) ⊔ T) : fn86 q U ⊔ T = fn86 q' U' ⊔ T := by
  refine le_antisymm (sup_le (Finset.sup_le fun i _ => ?_) le_sup_right)
    (sup_le (Finset.sup_le fun i _ => ?_) le_sup_right)
  · exact le_sup_left.trans ((h i).le.trans (sup_le_sup_right (along_eq_gt_le2 q' U' i) T))
  · exact le_sup_left.trans ((h i).ge.trans (sup_le_sup_right (along_eq_gt_le2 q U i) T))

theorem fromCols_elim_eq (q : Matrix σ ι ℚ) (q' : Matrix σ κ ℚ) (U : ι → M.Sub Unit) (U' : κ → M.Sub Unit) :
    fn86 (Matrix.fromCols q q') (Sum.elim U U') = fn86 q U ⊔ fn86 q' U' := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_))
  · cases i
    exacts [le_sup_of_le_left (along_eq_gt_le2 q U _), le_sup_of_le_right (along_eq_gt_le2 q' U' _)]
  · exact along_eq_gt_le2 (Matrix.fromCols q q') (Sum.elim U U') (.inl i)
  · exact along_eq_gt_le2 (Matrix.fromCols q q') (Sum.elim U U') (.inr i)

variable [DecidableEq σ]

theorem eqGt_one_matrix_eq_gt_eq_pow (K : M.Sub Unit) : eqGt15 (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  refine eq213 fun x => ?_
  rw [eqGt15, mem_inf_one_iff, Sub.mem_one_iff_eq_gt_mem]
  refine forall_congr' fun k => ?_
  rw [imp_iff_right (mem_univ k), ← actOn_eq_gt (fun _ => k) (fun (_ : Unit) m => (1 : Matrix σ σ ℚ) k m)
    (fun _ => Matrix.one_apply_eq k) (fun _ _ hm => Matrix.one_apply_ne hm.symm) x]
  exact mem_pullback_one_iff_actOn_mem_one

theorem one_matrix_eq_eq (U : M.Sub Unit) : fn86 (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U := by
  refine le_antisymm (le_pow21 _ fun _ => le_rfl) ?_
  rw [← eqGt_one_matrix_eq_gt_eq_pow]
  refine inf_eq_gt_pullback _ (fun j m (_ : Unit) => (1 : Matrix σ σ ℚ) m j) ?_ fun j => along_eq_gt_le2 1 (fun _ => U) j
  ext k m
  rw [Matrix.sum_apply]
  refine (sum_congr rfl fun j _ => Matrix.mul_apply).trans ?_
  simp [Matrix.one_apply]

theorem pow_eq_pow2 (U K : M.Sub Unit) : pow σ (U ⊔ K) = pow σ U ⊔ pow σ K := by
  refine le_antisymm ?_ (sup_le (pow_le_pow6 le_sup_left) (pow_le_pow6 le_sup_right))
  rw [← one_matrix_eq_eq, ← one_matrix_eq_eq U]
  exact Finset.sup_le fun j _ => (along_le_along_pow _ _ _).trans (sup_le_sup_right (along_eq_gt_le2 1 (fun _ => U) j) _)
end fn86

section rel
variable (M : LatticeSystemRelFintypeSubImp.{0} ℚ) {ι σ : Type} [Fintype ι] [Fintype σ]

theorem rel_le_rel_add_rel5 (A B C : M.toLatticeSystem.Sub σ) : M.rel (A ⊔ B) C ≤ M.rel A C + M.rel B C := by
  refine (M.rel_le_rel_add_rel _ (C ⊔ B) _).trans (add_le_add (M.rel_le_rel4 _ _ _) (M.rel_eq_rel11 _ _).le)

theorem rel_sup_le_sum {J : Type} (s : Finset J) (A : J → M.toLatticeSystem.Sub σ) (C : M.toLatticeSystem.Sub σ) :
    M.rel (s.sup A) C ≤ ∑ j ∈ s, M.rel (A j) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M.rel2]
  | insert j s hj ih =>
    rw [sup_insert, sum_insert hj]
    exact (rel_le_rel_add_rel5 M _ _ _).trans (add_le_add le_rfl ih)

theorem rel_le_sum_rel2 (q : Matrix σ ι ℚ) (U X : ι → M.toLatticeSystem.Sub Unit) {T : M.toLatticeSystem.Sub σ}
    (h : ∀ i, along (fun m => q m i) (X i) ≤ T) : M.rel (fn86 q U) T ≤ ∑ i, M.rel (U i) (X i) :=
  (rel_sup_le_sum M _ _ _).trans
    (sum_le_sum fun i _ => (M.rel_le_rel3 _ (h i)).trans (M.rel_le_rel6 _ _ _))
end rel

section field147
variable {M : LatticeSystemStrictFintypeSubRel.{0} ℚ} {A B : M.toLatticeSystem.Sub Unit} (W : Zero3 M A B) {ι σ : Type} [Fintype ι] [Fintype σ]

omit [Fintype ι] in
theorem read_sup_eq_gt (hBA : B ≤ A) (q : Matrix σ ι ℚ) {U : ι → M.toLatticeSystem.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) (s : Finset ι) : W.read σ ((s.sup fun i => along (fun m => q m i) (U i)) ⊔ pow σ B) =
      s.sup fun i => along (fun m => q m i) (W.read Unit (U i)) := by
  classical
  have up : ∀ i, along (fun m => q m i) (U i) ≤ pow σ A := fun i => (along_along _ (hA i)).trans (along_le_pow _ _)
  induction s using Finset.induction_on with
  | empty => rw [sup_empty, sup_empty, bot_sup_eq, W.fintypeReadPowEqBot]
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, W.fintypeSubPow _ _ _ le_sup_right (sup_le (up j) (pow_le_pow6 hBA))
      le_sup_right (sup_le (Finset.sup_le fun i _ => up i) (pow_le_pow6 hBA)), ih]
    exact congrArg (· ⊔ _) (W.fintypeMatrixSubPowLe _ _ (by rw [pow_unit_eq2]; exact hB j) (by rw [pow_unit_eq2]; exact hA j))

theorem dimOf_iSup_eq_gt_read_unit_eq (hBA : B ≤ A) (v : Matrix σ ι ℤ) {U : ι → M.toLatticeSystem.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) : FinSystem.dimOf (iSupAlongEq v fun i => W.read Unit (U i)) =
      (M.rel (fn86 (v.map (↑)) U ⊔ pow σ B) (pow σ B)).toReal := by
  rw [← W.field131 _ _ _ le_sup_right (sup_le (le_pow21 _ hA) (pow_le_pow6 hBA)) le_rfl (pow_le_pow6 hBA), fn86,
    read_sup_eq_gt W hBA _ hB hA, W.fintypeReadPowEqBot, iSupAlongEq, ← Finset.sup_univ_eq_iSup]
  rfl
end field147

section prodMemRangeOneAdd
variable {C R : Type} [Preorder C] [Preorder R] {r r' : FintypeImpMatrix C R} {ρ : ZeroImpSubUnitImp r} {ρ' : ZeroImpSubUnitImp r'}
  {ι σ : Type} [Fintype ι] [Fintype σ]

theorem low_unit_eq_gt_eq (ρ : ZeroImpSubUnitImp r) (k : R) : ρ.low (fun _ : Unit => k) = ρ.K k := by simp [ZeroImpSubUnitImp.low]

theorem struct_unit_eq_gt_pow (k : R) : ZeroImpSubUnitImp.Struct58 ρ ρ' (fun _ : Unit => k) σ (pow σ (ρ.K k)) (pow σ (ρ'.K k)) := by
  have := ZeroImpSubUnitImp.Struct58.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k) (μ := σ) (ν := Empty)
    (Empty.elim : Empty → C) (Empty.elim : Empty → R) 0 0 0
  rwa [eq250 (_ ⊓ _) ⊥, eq250 (_ ⊓ _) ⊥, Sub.bot_sub_map_eq, Sub.bot_sub_map_eq, bot_sup_eq, bot_sup_eq, low_unit_eq_gt_eq,
    low_unit_eq_gt_eq] at this

theorem struct_unit_eq_gt2 {k : R} (q : Matrix σ ι ℚ) {U : ι → ρ.Sub Unit} {U' : ι → ρ'.Sub Unit}
    (h : ∀ i, ZeroImpSubUnitImp.Struct58 ρ ρ' (fun _ : Unit => k) Unit (U i) (U' i)) :
    ZeroImpSubUnitImp.Struct58 ρ ρ' (fun _ : Unit => k) σ (fn86 q U ⊔ pow σ (ρ.K k)) (fn86 q U' ⊔ pow σ (ρ'.K k)) := by
  classical
  rw [fn86, fn86]
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa only [sup_empty, bot_sup_eq] using struct_unit_eq_gt_pow k
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, sup_sup_distrib_right (along _ (U' j))]
    refine .sup ?_ ih
    simpa only [low_unit_eq_gt_eq, along] using (h j).map (Matrix.of fun m _ => q m j)
end prodMemRangeOneAdd

end CoreLib.Networks.NSBotLeLe
