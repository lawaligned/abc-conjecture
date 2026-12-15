module

public import Arithmetic.CoreLib.Networks.ZeroImpSubUnitImp
public import Arithmetic.CoreLib.Networks.AbsSumFintype
public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace CoreLib.Networks.NSAux4
open LatticeSystem.Sub

section Sec16
variable {M : LatticeSystem.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem along_eq_gt_le2 (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : along (fun m => q m i) (U i) ≤ fn86 q U :=
  Finset.le_sup (f := fun i => along (fun m => q m i) (U i)) (mem_univ i)

theorem le118 {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {B : M.Sub μ}
    (h : ∀ i, along (fun m => q m i) (U i) ≤ B) : fn86 q U ≤ B := Finset.sup_le fun i _ => h i

theorem mem_along_one_iff_exists_eq {v : μ → ℚ} {U : M.Sub Unit} {x} :
    x ∈ (along v U).1 ↔ ∃ y, (fun _ => y) ∈ U.1 ∧ x = fun m => v m • y := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun m => Fintype.sum_unique fun i => v m • y i⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, funext fun m => Fintype.sum_unique fun _ : Unit => v m • y⟩

theorem eq_gt_mem_one_of_mem_one {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {x} :
    x ∈ (fn86 q U).1 ↔ ∃ y : ι → M.W, (∀ i, (fun _ => y i) ∈ (U i).1) ∧ x = actOn M.W q y := by
  classical
  constructor
  · have h : fn86 q U ≤ (univ.inf fun i => (U i).pullback (eqOneZeroTheoremCommRing ℚ fun _ : Unit => i)).map q := by
      refine le118 fun i x hx => ?_
      obtain ⟨y, hy, rfl⟩ := mem_along_one_iff_exists_eq.1 hx
      refine ⟨Pi.single i y, mem_inf_one_iff.2 fun j _ => ?_, ?_⟩
      · rw [mem_pullback_one_iff_actOn_mem_one, actOn_eqOne_eq_gt]
        by_cases hj : j = i
        · subst hj; simpa using hy
        · rw [Pi.single_eq_of_ne hj]; exact (U j).1.zero_mem
      · funext m
        simp [actOn_eq_sum_smul, Pi.single_apply]
    intro hx
    obtain ⟨y, hy, rfl⟩ := h hx
    refine ⟨y, fun i => ?_, rfl⟩
    have := mem_inf_one_iff.1 hy i (mem_univ i)
    rwa [mem_pullback_one_iff_actOn_mem_one, actOn_eqOne_eq_gt] at this
  · rintro ⟨y, hy, rfl⟩
    have : actOn M.W q y = ∑ i, fun m => q m i • y i := by funext m; simp [actOn_eq_sum_smul]
    rw [this]
    exact (fn86 q U).1.sum_mem fun i _ => along_eq_gt_le2 q U i (mem_along_one_iff_exists_eq.2 ⟨_, hy i, rfl⟩)

theorem mem_eqGt_one_iff_eq_gt {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (eqGt15 p K).1 ↔ ∀ k, (fun _ => actOn M.W p x k) ∈ (K k).1 := by
  simp only [eqGt15, mem_inf_one_iff, mem_univ, forall_true_left]
  rfl

theorem eqGt_one_matrix_eq_gt_eq_pow [DecidableEq μ] (K : M.Sub Unit) : eqGt15 (1 : Matrix μ μ ℚ) (fun _ => K) = pow μ K :=
  eq213 fun x => by simp only [mem_eqGt_one_iff_eq_gt, actOn_one_matrix_eq2, mem_one_iff_eq_gt_mem]

theorem one_matrix_eq_eq [DecidableEq μ] (U : μ → M.Sub Unit) : fn86 (1 : Matrix μ μ ℚ) U = eqGt15 1 U :=
  eq213 fun x => by
    simp only [mem_eqGt_one_iff_eq_gt, eq_gt_mem_one_of_mem_one, actOn_one_matrix_eq2]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem pow_top_sub_unit_eq_top : pow μ (⊤ : M.Sub Unit) = ⊤ := eq213 fun x => by simp only [mem_one_iff_eq_gt_mem, mem_top_sub_one, implies_true]

theorem pow_le_pow6 {U V : M.Sub Unit} (h : U ≤ V) : pow μ U ≤ pow μ V :=
  fun _ hx => mem_one_iff_eq_gt_mem.2 fun i => h (mem_one_iff_eq_gt_mem.1 hx i)

theorem along_le_pow (v : μ → ℚ) (U : M.Sub Unit) : along v U ≤ pow μ U := by
  have h := pow_map_le_pow (fun i (_ : Unit) => v i) U
  rwa [pow_unit_eq2] at h

theorem along_eq_along (v : μ → ℚ) (U V : M.Sub Unit) : along v (U ⊔ V) = along v U ⊔ along v V := LatticeSystem.Sub.map3 _ U V

theorem le_pow21 (q : Matrix μ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    fn86 q U ≤ pow μ A := le118 fun i => (along_le_pow _ _).trans (pow_le_pow6 (h i))

theorem fromCols_elim_eq (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    fn86 (Matrix.fromCols q q') (Sum.elim U U') = fn86 q U ⊔ fn86 q' U' := by
  refine le_antisymm (le118 ?_) (sup_le (le118 fun i => ?_) (le118 fun i => ?_))
  · rintro (i | i)
    exacts [(along_eq_gt_le2 q U i).trans le_sup_left, (along_eq_gt_le2 q' U' i).trans le_sup_right]
  · exact along_eq_gt_le2 (Matrix.fromCols q q') (Sum.elim U U') (.inl i)
  · exact along_eq_gt_le2 (Matrix.fromCols q q') (Sum.elim U U') (.inr i)

theorem eqGt_fromRows_elim_eq_eqGt (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    eqGt15 (Matrix.fromRows p p') (Sum.elim K K') = eqGt15 p K ⊓ eqGt15 p' K' :=
  eq213 fun x => by simp only [mem_eqGt_one_iff_eq_gt, mem_one_iff_mem_one_and_mem, actOn_fromRows_eq_elim, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem eqGt_eq_top2 [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : eqGt15 p K = ⊤ :=
  eq213 fun x => by simp only [mem_eqGt_one_iff_eq_gt, mem_top_sub_one, IsEmpty.forall_iff]

theorem le_pow14 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) {U : ι → M.Sub Unit} {U' : ι' → M.Sub Unit}
    {K : M.Sub Unit} (h : ∀ i, ∃ (c : ι' → ℚ), (∀ m, q m i = ∑ j, q' m j * c j) ∧ ∀ j, c j ≠ 0 → U i ≤ U' j ⊔ K) :
    fn86 q U ≤ fn86 q' U' ⊔ pow μ K := by
  classical
  refine le118 fun i x hx => ?_
  obtain ⟨c, hc, hU⟩ := h i
  obtain ⟨y, hy, rfl⟩ := mem_along_one_iff_exists_eq.1 hx
  have : (fun m => q m i • y) = ∑ j, c j • fun m => q' m j • y := by
    funext m; simp [hc, Finset.sum_smul, smul_smul, mul_comm]
  rw [this]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : c j = 0
  · rw [hj, zero_smul]; exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ ?_
  have h₁ : along (fun m => q' m j) (U i) ≤ fn86 q' U' ⊔ pow μ K :=
    (map_le_map2 _ (hU j hj)).trans ((LatticeSystem.Sub.map3 _ _ _).le.trans (sup_le_sup (along_eq_gt_le2 q' U' j) (along_le_pow _ K)))
  exact h₁ (mem_along_one_iff_exists_eq.2 ⟨y, hy, rfl⟩)

def left (κ : Type) [Fintype κ] (S : M.Sub ι) : M.Sub (ι × κ) :=
  univ.inf fun k : κ => S.pullback (eqOneZeroTheoremCommRing ℚ fun i => (i, k))
def right (ι : Type) [Fintype ι] (T : M.Sub κ) : M.Sub (ι × κ) :=
  univ.inf fun i : ι => T.pullback (eqOneZeroTheoremCommRing ℚ fun k => (i, k))

theorem mem_left_one_iff {S : M.Sub ι} {x} : x ∈ (left κ S).1 ↔ ∀ k, (fun i => x (i, k)) ∈ S.1 := by
  simp only [left, mem_inf_one_iff, mem_univ, forall_true_left, mem_pullback_one_iff_actOn_mem_one, actOn_eqOne_eq_gt]
theorem mem_right_one_iff {T : M.Sub κ} {x} : x ∈ (right ι T).1 ↔ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  simp only [right, mem_inf_one_iff, mem_univ, forall_true_left, mem_pullback_one_iff_actOn_mem_one, actOn_eqOne_eq_gt]

theorem eq_left_right (S : M.Sub ι) (T : M.Sub κ) : S.fn169 T = left κ S ⊓ right ι T := by
  refine eq213 fun x => ?_
  rw [mem_one_iff_mem_one_and_mem, mem_left_one_iff, mem_right_one_iff]
  refine and_congr mem_piProd_one_iff_eq_gt (mem_pullback_one_iff_actOn_mem_one.trans (mem_piProd_one_iff_eq_gt.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (actOn_eq_gt Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)

omit [Fintype μ] in
theorem actOn_tensor_one_matrix [DecidableEq κ] (t : Matrix μ ι ℚ) (x : ι × κ → M.W) (p : μ × κ) :
    actOn M.W (t ⊗ₖ (1 : Matrix κ κ ℚ)) x p = actOn M.W t (fun i => x (i, p.2)) p.1 := by
  simp [actOn_eq_sum_smul, Fintype.sum_prod_type, Matrix.one_apply]

omit [Fintype μ] in
theorem actOn_one_matrix_tensor [DecidableEq ι] (t : Matrix μ κ ℚ) (x : ι × κ → M.W) (p : ι × μ) :
    actOn M.W ((1 : Matrix ι ι ℚ) ⊗ₖ t) x p = actOn M.W t (fun k => x (p.1, k)) p.2 := by
  simp [actOn_eq_sum_smul, Fintype.sum_prod_type, Matrix.one_apply]

theorem left_eqGt_eq_eqGt [DecidableEq μ'] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    left μ' (eqGt15 p K) = eqGt15 (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun k => K k.1 :=
  eq213 fun x => by simp only [mem_left_one_iff, mem_eqGt_one_iff_eq_gt, actOn_tensor_one_matrix, Prod.forall]; exact forall_comm

theorem right_eqGt_eq_eqGt [DecidableEq μ] (p : Matrix κ μ' ℚ) (K : κ → M.Sub Unit) :
    right μ (eqGt15 p K) = eqGt15 ((1 : Matrix μ μ ℚ) ⊗ₖ p) fun k => K k.2 :=
  eq213 fun x => by simp only [mem_right_one_iff, mem_eqGt_one_iff_eq_gt, actOn_one_matrix_tensor, Prod.forall]

theorem left_eq_tensor_one [DecidableEq μ'] (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    left μ' (fn86 q U) = fn86 (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => U i.1 := by
  refine eq213 fun x => ?_
  simp only [mem_left_one_iff, eq_gt_mem_one_of_mem_one]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.2 i.1, fun i => hy i.2 i.1, funext fun p => by rw [actOn_tensor_one_matrix, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (i, k), fun i => hy (i, k), funext fun i => actOn_tensor_one_matrix q y (i, k)⟩

theorem right_eq_one_matrix [DecidableEq μ] (q : Matrix μ' ι ℚ) (U : ι → M.Sub Unit) :
    right μ (fn86 q U) = fn86 ((1 : Matrix μ μ ℚ) ⊗ₖ q) fun i => U i.2 := by
  refine eq213 fun x => ?_
  simp only [mem_right_one_iff, eq_gt_mem_one_of_mem_one]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.1 i.2, fun i => hy i.1 i.2, funext fun p => by rw [actOn_one_matrix_tensor, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (k, i), fun i => hy (k, i), funext fun i => actOn_one_matrix_tensor q y (k, i)⟩
end Sec16

theorem mem_or_eq_top {M : FinSystem.{0} ℚ} {B : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (h : AbsSumFintype B ι S) : ∃ (κ : Type) (_ : Fintype κ) (U : κ → M.Sub Unit), (∀ k, U k ∈ B ∨ U k = ⊤ ∨ U k = ⊥) ∧
      ((∃ q, S = fn86 q U) ∨ ∃ p, S = eqGt15 p U) := by
  induction h with
  | @sum κ _ _ v U hU =>
    exact ⟨κ, inferInstance, U, fun k => (hU k).imp_right .inl, .inl ⟨v, (Finset.sup_univ_eq_iSup _).symm⟩⟩
  | @ker κ _ _ _ v U hU =>
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim U fun _ => ⊥, ?_, .inr ⟨Matrix.fromRows 1 v, ?_⟩⟩
    · rintro (i | k)
      exacts [(hU i).imp_right .inl, .inr (.inr rfl)]
    · rw [eqGt_fromRows_elim_eq_eqGt, ← one_matrix_eq_eq]
      congr 1
      · rw [← Finset.sup_univ_eq_iSup, fn86]
        congr 1
        funext i
        congr 1
        funext m
        simp [Matrix.one_apply, Pi.single_apply]
      · exact eq213 fun x => by simp only [mem_eqGt_one_iff_eq_gt, mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, funext_iff, Pi.zero_apply, forall_const]

end CoreLib.Networks.NSAux4
