module

public import Arithmetic.CoreLib.LeMulPowCard
public import Arithmetic.CoreLib.ExistsFinImpSignTypeFin.ExistsFintypeAccMulCard
public import Arithmetic.CoreLib.NSAbsLe.MulLeExpMul

@[expose] public section

open Finset Filter Topology

namespace CoreLib

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace NSAbsLe2

noncomputable def fn72 (T : (∀ v, Y v) → ℚ) : ℝ := ∑ y, |(T y : ℝ)|

theorem zero_le17 (T : (∀ v, Y v) → ℚ) : 0 ≤ fn72 T := sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le4 (T : (∀ v, Y v) → ℚ) (y : ∀ v, Y v) : |(T y : ℝ)| ≤ fn72 T :=
  single_le_sum (f := fun y => |(T y : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ y)

theorem powerOf_eq_pow (n : ℕ) (T : (∀ v, Y v) → ℚ) : fn72 (powerOf n T) = fn72 T ^ n := by
  rw [fn72, fn72, Fintype.sum_pow]
  exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => by simp [powerOf, abs_prod, Equiv.piComm]

theorem powerOf_le_exp_mul (n : ℕ) (T : (∀ v, Y v) → ℚ) : fn72 (powerOf n T) ≤ Real.exp (fn72 T * n) :=
  (powerOf_eq_pow n T).trans_le (pow_le_exp_mul (zero_le17 T) n)

theorem card_fin_imp_eq (X : V → Type) [∀ v, Fintype (X v)] (n : ℕ) :
    Fintype.card (∀ v, Fin n → X v) = Fintype.card (∀ v, X v) ^ n := by
  simp [Fintype.card_pi, prod_pow]

def fn211 (l m : ℕ) (A : Type) : (Fin l → Fin m → A) ≃ (Fin (l * m) → A) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A))

theorem powerOf_eq_powerOf_mul (l m : ℕ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, Fin l → Fin m → Y v) :
    powerOf l (powerOf m T) z = powerOf (l * m) T fun v => fn211 l m _ (z v) := by
  simp only [powerOf]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [fn211]

theorem fin_mul_add_imp (l m r : ℕ) (S : (∀ v, X v) → ℚ) :
    ∃ (g₀ : ∀ v, (Fin (l * m + r) → X v) → Fin r → X v) (g₁ : ∀ v, (Fin (l * m + r) → X v) → Fin l → Fin m → X v),
      ∀ x, powerOf (l * m + r) S x = powerOf r S (fun v => g₀ v (x v)) * powerOf l (powerOf m S) fun v => g₁ v (x v) := by
  refine ⟨fun v x i => x (Fin.natAdd _ i), fun v x => (fn211 l m _).symm fun i => x (Fin.castAdd r i), fun x => ?_⟩
  rw [powerOf_eq_powerOf_mul, mul_comm (powerOf r S _)]
  simp only [Equiv.apply_symm_apply, powerOf, Fin.prod_univ_add]

theorem powerOf_tensorProd_eq_tensorProd (n : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, Fin n → X v × Y v) :
    powerOf n (tensorProd S T) z = tensorProd (powerOf n S) (powerOf n T) fun v => Equiv.arrowProdEquivProdArrow _ _ _ (z v) := by
  simp [powerOf, tensorProd, prod_mul_distrib]

theorem powerOf_allEq_eq_univ {A : Type} [DecidableEq A] (n : ℕ) :
    powerOf n (allEq (A := A) (univ : Finset V)) = allEq (A := Fin n → A) univ := by
  funext z
  simp only [powerOf, allEq, mem_univ, forall_const, prod_ite_zero, prod_const_one, funext_iff]
  exact if_congr ⟨fun h u v i => h i u v, fun h i u v => h u v i⟩ rfl rfl

end NSAbsLe2

open NSAbsLe2

variable {O : MemSetImp} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem ExistsFinImpSignTypeFin.mono {θ acc acc' : ℝ} {J : ℕ} (h : ExistsFinImpSignTypeFin θ acc J S T) (ha : acc ≤ acc') :
    ExistsFinImpSignTypeFin θ acc' J S T :=
  let ⟨A, e, W, h⟩ := h
  ⟨A, e, W, fun x => (h x).trans ha⟩

theorem ZeroLtImpExistsMem.aux423 (hT : Integral T)
    (h : ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ,
      ExistsFintypeImpCardLe θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (Real.exp (η * n))) (powerOf n S) (powerOf n T)) :
    ZeroLtImpExistsMem O S T := by
  intro η hη
  set η' := η / (2 * Fintype.card V + 3) with x2
  have h6 : 0 < η' := by positivity
  refine ((MemSetImp.Le2.eq_gt_mul_le (h η' h6) one_le_two).eq_gt_and (O.eq_gt_le ((9 + 4 / η' ^ 2) / η'))).mono ?_
  rintro C hC n ⟨⟨x3, h⟩, hn⟩ θ
  obtain ⟨a, ha, h8⟩ := aux457 h6 hC (by linarith) hn
  obtain ⟨J, tendstoAtTop, hA⟩ := (h θ).le_mul_pow_card (hT.powerOf n) a
  refine ⟨J, tendstoAtTop.trans ?_, hA.mono ?_⟩
  · calc _ ≤ Real.exp (η' * n) * Real.exp (2 * (η' * n)) ^ (Fintype.card V + 1) := by gcongr
      _ = Real.exp (η * n) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, x2]
        congr 1
        push_cast
        field_simp
        ring
  · have h1 : 1 ≤ C * n := one_le_mul_of_one_le_of_one_le hC (by linarith)
    rw [neg_mul, neg_mul]
    exact (add_le_add le_rfl h8).trans (exp_add_exp_le_exp_add (by linarith) le_rfl)

theorem ZeroLtImpExistsMem.zeroLt21 (hT : Integral T) (r : ℝ)
    (h : ∀ η : ℝ, 0 < η → O.Le2 fun C n => ∀ θ : ℝ,
      ExistsFintypeImpCardLe θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (powerOf n S) (powerOf n T)) : ZeroLtImpExistsMem O S T :=
  ZeroLtImpExistsMem.aux423 hT fun η hη => ((h η hη).eq_gt_and (O.eq_gt_le (2 * r / η ^ 2))).mono fun _ _ _ hn θ =>
    (hn.1 θ).mono le_rfl le_rfl (Real.exp_le_exp.2 (mul_le_exp_mul2 hη hn.2))

theorem ZeroLtImpExistsMem.approx (h : ZeroLtImpExistsMem O S T) : ∃ r : ℝ, 0 ≤ r ∧ ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ,
    n₀ C ≤ n → ∀ θ : ℝ,
      ExistsFintypeImpCardLe θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (r * n)) (powerOf n S) (powerOf n T) := by
  refine ⟨fn72 T, zero_le17 T, fun η hη => MemSetImp.Le2.mono (h η hη) fun C _ n hn θ => ?_⟩
  obtain ⟨J, tendstoAtTop, hA⟩ := hn θ
  exact (hA.existsFintype (Real.one_le_exp (mul_nonneg (zero_le17 T) n.cast_nonneg)) (powerOf_le_exp_mul n T)).mono le_rfl tendstoAtTop le_rfl

end CoreLib
