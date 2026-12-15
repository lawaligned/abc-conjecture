module

public import Arithmetic.CoreLib.MonoImpLe.Lemmas

@[expose] public section

open Finset

namespace CoreLib.MonoImpLe

open NSAbsLe2

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem existsImp_aux_eq_gt_eq_gt_powerOf {κ : Type} [Fintype κ] [DecidableEq κ] (T : (∀ v, X v) → ℚ) :
    ExistsImpEqGtDef (aux3 (X := fun _ : κ => X) fun _ => T) (powerOf (Fintype.card κ) T) :=
  ExistsImpEqGtDef.sub' (fun _ x i => x ((Fintype.equivFin κ).symm i)) fun x =>
    ((Fintype.equivFin κ).symm.prod_comp fun k => T fun v => x v k).symm

theorem aux143 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n a c : ι → ℕ) :
    ExistsImpEqGtDef (aux3 fun i => powerOf (n i) (tensorProd (powerOf (a i) S) (powerOf (c i) T)))
      (tensorProd (powerOf (∑ i, n i * a i) S) (powerOf (∑ i, n i * c i) T)) := by
  have hcard : ∀ b : ι → ℕ, Fintype.card (Σ i, Fin (n i) × Fin (b i)) = ∑ i, n i * b i := fun b => by simp
  rw [← hcard, ← hcard]
  refine ExistsImpEqGtDef.trans (ExistsImpEqGtDef.sub' (fun _ x => (fun k => (x k.1 k.2.1).1 k.2.2, fun k => (x k.1 k.2.1).2 k.2.2))
    fun x => ?_) ((existsImp_aux_eq_gt_eq_gt_powerOf S).tensorProd (existsImp_aux_eq_gt_eq_gt_powerOf T))
  simp only [aux3, powerOf, tensorProd, prod_mul_distrib, Fintype.prod_sigma, Fintype.prod_prod_type]

def count2 {j : ℕ} (ω : Fin j → ι) (i : ι) : ℕ := Fintype.card {l // ω l = i}

theorem sum_count2_mul_eq {j : ℕ} (ω : Fin j → ι) (a : ι → ℕ) : ∑ i, count2 ω i * a i = ∑ l, a (ω l) := by
  rw [← Fintype.sum_fiberwise' ω a]
  simp [count2]

theorem sum_count2_eq {j : ℕ} (ω : Fin j → ι) : ∑ i, count2 ω i = j := by
  simpa using sum_count2_mul_eq ω fun _ => 1

theorem aux_eq_gt_eq_of_exists_fin {j : ℕ} (ω : Fin j → ι) (B : ι → (∀ v, X v) → ℚ) :
    ∃ g : ∀ v, (Fin j → X v) → ∀ i, Fin (count2 ω i) → X v, ∀ x,
      aux3 (X := fun _ => X) (fun l => B (ω l)) x = aux3 (fun i => powerOf (count2 ω i) (B i)) fun v => g v (x v) := by
  refine ⟨fun _ x i k => x ((Fintype.equivFin {l // ω l = i}).symm k), fun x => ?_⟩
  rw [aux3, ← Fintype.prod_fiberwise ω]
  refine prod_congr rfl fun i _ => ?_
  rw [← (Fintype.equivFin {l // ω l = i}).symm.prod_comp]
  exact prod_congr rfl fun k _ => by rw [((Fintype.equivFin {l // ω l = i}).symm k).2]

variable [Nonempty V]

theorem existsZero_exp_mul_powerOf {T : (∀ v, X v) → ℚ} (hT : Integral T ∧ T ≠ 0) {m n : ℕ} (h : m ≤ n) :
    ExistsZeroLtAndLe (Real.exp (fn72 T * n)) (powerOf m T) (powerOf n T) := by
  refine (ExistsZeroLtAndLe.existsZero_pow_sub_powerOf hT.1 hT.2 (abs_le4 T) h).mono ((pow_le_exp_mul (zero_le17 T) _).trans ?_)
  gcongr
  exacts [zero_le17 T, Nat.sub_le _ _]

theorem ExistsFinImpLeAnd.fn105 {B : ι → (∀ v, X v) → ℚ} {S : (∀ v, Y v) → ℚ} {T : (∀ v, Z v) → ℚ}
    (hS : Integral S ∧ S ≠ 0) (hT : Integral T ∧ T ≠ 0) {a c : ι → ℕ} {K : ι → ℝ} {η H : ℝ}
    (h : ∀ i (n : ℕ), ExistsFinImpLeAnd (K i * Real.exp (η * n)) (H ^ n) (powerOf n (B i)) (powerOf n (tensorProd (powerOf (a i) S) (powerOf (c i) T))))
    {j : ℕ} (ω : Fin j → ι) {α β : ℕ} (hα : ∑ l, a (ω l) ≤ α) (hβ : ∑ l, c (ω l) ≤ β) :
    ExistsFinImpLeAnd ((∏ i, K i) * Real.exp (η * j)) (H ^ j * (Real.exp (fn72 S * α) * Real.exp (fn72 T * β)))
      (aux3 (X := fun _ => X) fun l => B (ω l)) (tensorProd (powerOf α S) (powerOf β T)) := by
  obtain ⟨g, hg⟩ := aux_eq_gt_eq_of_exists_fin ω B
  rw [← sum_count2_mul_eq] at hα hβ
  have key := (((ExistsFinImpLeAnd.aux3 fun i => h i (count2 ω i)).aux301 (aux143 S T _ a c)).aux229
    ((existsZero_exp_mul_powerOf hS hα).tensorProd (existsZero_exp_mul_powerOf hT hβ))).aux36 g hg
  rwa [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, ← Nat.cast_sum, prod_pow_eq_pow_sum, sum_count2_eq] at key

end CoreLib.MonoImpLe
