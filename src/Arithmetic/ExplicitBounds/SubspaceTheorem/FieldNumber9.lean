import Arithmetic.Roth.Subspace.Kappa3
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

theorem iSup_fin_succ_le {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ⨆ i : Fin n, f i.succ ≤ ⨆ j, f j :=
  Real.iSup_le (fun i => le_ciSup (Finite.bddAbove_range f) i.succ) (Real.iSup_nonneg hf)

theorem zero_le_infiniteNorm2_2 (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ infiniteNorm2 w x :=
  Real.iSup_nonneg fun _ => apply_nonneg w _

theorem zero_le_finiteNorm2_2 (v : FinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ finiteNorm2 v x :=
  Real.iSup_nonneg fun _ => apply_nonneg v _

theorem infiniteNorm2_le_infiniteNorm2_cons (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    infiniteNorm2 w x ≤ infiniteNorm2 w (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := iSup_fin_succ_le (fun j => w ((Fin.cons 1 x : Fin (n + 1) → K) j))
    (fun _ => apply_nonneg w _)
  unfold infiniteNorm2
  simpa only [Fin.cons_succ] using h

theorem finiteNorm2_le_finiteNorm2_cons (v : FinitePlace K) {n : ℕ} (x : Fin n → K) :
    finiteNorm2 v x ≤ finiteNorm2 v (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := iSup_fin_succ_le (fun j => v ((Fin.cons 1 x : Fin (n + 1) → K) j))
    (fun _ => apply_nonneg v _)
  unfold finiteNorm2
  simpa only [Fin.cons_succ] using h

omit [NumberField K] in
private theorem one_le_infiniteNorm2_cons_one_fin_add (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    1 ≤ infiniteNorm2 w (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := le_ciSup (Finite.bddAbove_range (fun j => w ((Fin.cons 1 x : Fin (n + 1) → K) j))) 0
  unfold infiniteNorm2
  simpa only [Fin.cons_zero, map_one] using h

private theorem one_le_finiteNorm2_cons_one_fin_add (v : FinitePlace K) {n : ℕ} (x : Fin n → K) :
    1 ≤ finiteNorm2 v (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := le_ciSup (Finite.bddAbove_range (fun j => v ((Fin.cons 1 x : Fin (n + 1) → K) j))) 0
  unfold finiteNorm2
  simpa only [Fin.cons_zero, map_one] using h

theorem finitePlace_eq_gt_finiteNorm2 {n : ℕ} (x : Fin n → K) :
    (fun v : FinitePlace K => finiteNorm2 v (Fin.cons 1 x : Fin (n + 1) → K)).HasFiniteMulSupport := by
  have hfin : (⋃ i : Fin n, {v : FinitePlace K | x i ≠ 0 ∧ v (x i) ≠ 1}).Finite := by
    refine Set.finite_iUnion fun i => ?_
    by_cases hi : x i = 0
    · simp [hi]
    · exact (FinitePlace.hasFiniteMulSupport hi).subset fun v fn94 => fn94.2
  refine hfin.subset fun v fn94 => ?_
  by_contra hno
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and, not_not] at hno
  apply fn94
  refine le_antisymm ?_ (one_le_finiteNorm2_cons_one_fin_add v x)
  unfold finiteNorm2
  refine Real.iSup_le (fun j => ?_) zero_le_one
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · simp only [Fin.cons_zero, map_one, le_refl]
  · rw [Fin.cons_succ]
    by_cases hi : x i = 0
    · simp [hi]
    · exact (hno i hi).le

theorem prod_finitePlace_finiteNorm2_le {n : ℕ} (x : Fin n → K) :
    ∏ᶠ v : FinitePlace K, finiteNorm2 v x ≤ ∏ᶠ v : FinitePlace K, finiteNorm2 v (Fin.cons 1 x : Fin (n + 1) →
        K) := by
  by_cases hf : (fun v : FinitePlace K => finiteNorm2 v x).HasFiniteMulSupport
  · exact finprod_le_finprod₀ hf (fun v => zero_le_finiteNorm2_2 v x) (finitePlace_eq_gt_finiteNorm2 x)
      fun v => finiteNorm2_le_finiteNorm2_cons v x
  · rw [finprod_of_not_hasFiniteMulSupport hf]
    exact one_le_finprod fun v => one_le_finiteNorm2_cons_one_fin_add v x

theorem zero_le_relativeLogHeight2 {n : ℕ} (x : Fin n → K) : 0 ≤ relativeLogHeight2 x :=
  mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_infiniteNorm2_2 w x) _)
    (finprod_nonneg fun v => zero_le_finiteNorm2_2 v x)

private theorem one_le_relativeLogHeight2_cons {n : ℕ} (x : Fin n → K) : 1 ≤ relativeLogHeight2 (Fin.cons 1 x : Fin (n + 1) →
    K) :=
  one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (one_le_infiniteNorm2_cons_one_fin_add w x))
    (one_le_finprod fun v => one_le_finiteNorm2_cons_one_fin_add v x)

theorem relativeLogHeight2_le_relativeLogHeight2_cons {n : ℕ} (x : Fin n → K) : relativeLogHeight2 x ≤ relativeLogHeight2 (Fin.cons 1 x : Fin (n + 1) →
    K) :=
  mul_le_mul
    (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (zero_le_infiniteNorm2_2 w x) _)
      fun w _ => pow_le_pow_left₀ (zero_le_infiniteNorm2_2 w x) (infiniteNorm2_le_infiniteNorm2_cons w x) _)
    (prod_finitePlace_finiteNorm2_le x) (finprod_nonneg fun v => zero_le_finiteNorm2_2 v x)
    (Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_infiniteNorm2_2 w _) _)

private theorem zero_le_formHeight2_2 {n : ℕ} (l : Fin n → K) : 0 ≤ formHeight2 l :=
  div_nonneg (Real.log_nonneg (one_le_relativeLogHeight2_cons l)) (Nat.cast_nonneg _)

theorem affineHeight2_le_formHeight2 {n : ℕ} (l : Fin n → K) : affineHeight2 l ≤ formHeight2 l := by
  unfold formHeight2 affineHeight2
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rcases (zero_le_relativeLogHeight2 l).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg (one_le_relativeLogHeight2_cons l)
  · exact Real.log_le_log h (relativeLogHeight2_le_relativeLogHeight2_cons l)

theorem fieldNumber37 : FieldNumberFieldFin11 := by
  intro K _ _ n R L T
  refine ⟨Real.iSup_nonneg fun r => zero_le_formHeight2_2 (L r), ?_, ?_,
    fun r => (affineHeight2_le_formHeight2 (L r)).trans (by
      unfold listHeight2
      exact le_ciSup (Finite.bddAbove_range fun r => formHeight2 (L r)) r)⟩
  · refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  · refine Real.log_nonneg (Finset.one_le_prod₀ fun v _ => ?_)
    exact Nat.one_le_cast.mpr
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot))

end ExplicitBounds2.SubspaceTheorem2
