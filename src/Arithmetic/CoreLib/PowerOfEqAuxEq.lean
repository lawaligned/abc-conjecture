module

public import Arithmetic.CoreLib.DefSumLogStruct

@[expose] public section

open Finset Filter Topology

namespace CoreLib

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem smul_eq_smul11 (A : ∀ v, X v → Y v → ℚ) (c : ℚ) (T : (∀ v, Y v) → ℚ) : fn15 A (c • T) = c • fn15 A T := by
  funext x
  simp only [fn15, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun y _ => mul_left_comm _ _ _

theorem zero_imp_eq_zero (A : ∀ v, X v → Y v → ℚ) : fn15 A (0 : (∀ v, Y v) → ℚ) = 0 := by
  funext x
  simp only [fn15, Pi.zero_apply, mul_zero, sum_const_zero]

theorem sum_mem_eq_sum4 {ι : Type} (s : Finset ι) (A : ∀ v, X v → Y v → ℚ) (T : ι → (∀ v, Y v) → ℚ) :
    fn15 A (∑ i ∈ s, T i) = ∑ i ∈ s, fn15 A (T i) := by
  funext x
  simp only [fn15, Finset.sum_apply, mul_sum]
  exact sum_comm

theorem eq_gt_sum_mul2 (A : ∀ v, X v → Y v → ℚ) (B : ∀ v, Y v → Z v → ℚ) (T : (∀ v, Z v) → ℚ) :
    fn15 A (fn15 B T) = fn15 (fun v x z => ∑ y, A v x y * B v y z) T := by
  funext x
  simp only [fn15, Fintype.prod_sum, prod_mul_distrib, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem eq_gt_sum_eq {ι : V → Type} [∀ v, Fintype (ι v)] (A : ∀ v, ι v → X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) :
    fn15 (fun v x y => ∑ i, A v i x y) T = ∑ i : ∀ v, ι v, fn15 (fun v => A v (i v)) T := by
  funext x
  simp only [fn15, Finset.sum_apply, Fintype.prod_sum, sum_mul]
  exact sum_comm

theorem tensorProd_eq_gt_one {X' Y' : V → Type} [∀ v, Fintype (Y' v)] (A : ∀ v, X v → Y v → ℚ) (B : ∀ v, X' v → Y' v → ℚ)
    (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) :
    tensorProd (fn15 A S) (fn15 B T) = fn15 (fun v x y => A v x.1 y.1 * B v x.2 y.2) (tensorProd S T) := by
  funext x
  rw [fn15, ← (Equiv.arrowProdEquivProdArrow V Y Y').symm.sum_comp, Fintype.sum_prod_type]
  simp only [tensorProd, fn15, sum_mul_sum, prod_mul_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  ring

theorem aux_eq_gt_eq_gt_prod_aux {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    (A : ∀ i v, X i v → Y i v → ℚ) (T : ∀ i, (∀ v, Y i v) → ℚ) :
    aux3 (fun i => fn15 (A i) (T i)) = fn15 (fun v x y => ∏ i, A i v (x i) (y i)) (aux3 T) := by
  funext x
  simp only [aux3, fn15, Fintype.prod_sum, prod_mul_distrib]
  refine Fintype.sum_equiv (Equiv.piComm Y) _ _ fun y => ?_
  rw [Finset.prod_comm]
  rfl

theorem eq_sum_prod_mul {ι : Type} [Fintype ι] {X : V → Type} (A : ∀ v, X v → Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (φ : ι → ∀ v, Y v) (hφ : Function.Injective φ)
    (h : ∀ y, (∀ v, A v (x v) (y v) ≠ 0) → T y ≠ 0 → y ∈ Set.range φ) :
    fn15 A T x = ∑ i, (∏ v, A v (x v) (φ i v)) * T (φ i) := by
  refine (Fintype.sum_of_injective φ hφ _ _ (fun y hy => ?_) fun _ => rfl).symm
  by_contra h6
  exact hy (h y (fun v => prod_ne_zero_iff.1 (left_ne_zero_of_mul h6) v (mem_univ v)) (right_ne_zero_of_mul h6))

theorem eq_prod_mul {X : V → Type} (A : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (y₀ : ∀ v, Y v)
    (h : ∀ y, (∀ v, A v (x v) (y v) ≠ 0) → T y ≠ 0 → y = y₀) :
    fn15 A T x = (∏ v, A v (x v) (y₀ v)) * T y₀ := by
  rw [eq_sum_prod_mul A T x (fun _ : Unit => y₀) (fun _ _ _ => rfl) fun y hA hT => ⟨(), (h y hA hT).symm⟩,
    Fintype.sum_unique]

theorem eq_gt_eq_gt_eq_gt {X : V → Type} (A : ∀ v, X v → Z v → ℚ) {U : (∀ v, Z v) → ℚ} (e : ∀ v, Y v → Z v)
    (he : ∀ v, Function.Injective (e v)) (h0 : ∀ z, U z ≠ 0 → ∀ v, z v ∈ Set.range (e v)) :
    fn15 A U = fn15 (fun v x y => A v x (e v y)) fun y => U fun v => e v (y v) := by
  funext x
  refine eq_sum_prod_mul A U x (fun y v => e v (y v)) (fun y y' h => funext fun v => he v (congrFun h v)) ?_
  intro z _ hz
  choose y hy using h0 z hz
  exact ⟨y, funext hy⟩

theorem eq_gt_eq_zero [∀ v, DecidableEq (Y v)] (a : ∀ v, X v → ℚ) (g : ∀ v, X v → Y v) (T : (∀ v, Y v) → ℚ) (x) :
    fn15 (fun v x y => if y = g v x then a v x else 0) T x = (∏ v, a v (x v)) * T fun v => g v (x v) := by
  rw [eq_prod_mul _ T x (fun v => g v (x v))]
  · simp only [ite_true]
  · intro y hy _
    funext v
    by_contra h6
    exact hy v (ite_eq_right h6)

theorem aux211 {A : ∀ v, X v → Y v → ℚ} {T : (∀ v, Y v) → ℚ} {a : V → ℝ} {t : ℝ}
    (hA : ∀ v x y, |(A v x y : ℝ)| ≤ a v) (hT : ∀ y, |(T y : ℝ)| ≤ t) (x) :
    |(fn15 A T x : ℝ)| ≤ (∏ v, a v * Fintype.card (Y v)) * t := by
  have arg18 : ∀ y : ∀ v, Y v, |(∏ v, (A v (x v) (y v) : ℝ)) * T y| ≤ (∏ v, a v) * t := fun y => by
    have x2 : ∏ v, |(A v (x v) (y v) : ℝ)| ≤ ∏ v, a v :=
      prod_le_prod₀ (fun _ _ => abs_nonneg _) fun v _ => hA v _ _
    rw [abs_mul, abs_prod]
    exact mul_le_mul x2 (hT y) (abs_nonneg _) ((prod_nonneg fun _ _ => abs_nonneg _).trans x2)
  calc |(fn15 A T x : ℝ)| = |∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * T y| := by
        simp only [fn15, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
    _ ≤ ∑ _y : ∀ v, Y v, (∏ v, a v) * t := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => arg18 y)
    _ = (∏ v, a v * Fintype.card (Y v)) * t := by
        rw [sum_const, card_univ, Fintype.card_pi, nsmul_eq_mul, Nat.cast_prod, prod_mul_distrib]
        ring

theorem powerOf_eq_aux_eq (n : ℕ) (T : (∀ v, X v) → ℚ) : powerOf n T = aux3 (X := fun _ : Fin n => X) fun _ => T := rfl

end CoreLib
