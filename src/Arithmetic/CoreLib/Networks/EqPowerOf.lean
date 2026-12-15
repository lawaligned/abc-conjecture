module

public import Arithmetic.CoreLib.Networks.SSupAbsExistsImpZero

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks
variable {V : Type} {X Y Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {n : ℕ}

set_option linter.unusedSectionVars false

section count
variable {A L : Type} [Fintype A]

open Classical in
def abs3 (c : A → L) (a : Fin n → A) (l : L) : ℕ := #{i | c (a i) = l}

open Classical in
theorem abs_lt_add_one (c : A → L) (a : Fin n → A) (l : L) : abs3 c a l < n + 1 :=
  Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))

theorem sum_eq_sum_mul_abs [Fintype L] (c : A → L) (a : Fin n → A) (f : L → ℝ) :
    ∑ i, f (c (a i)) = ∑ l, f l * abs3 c a l := by
  classical
  rw [← sum_fiberwise univ fun i => c (a i)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl fun i hi => congrArg f (mem_filter.1 hi).2, sum_const, nsmul_eq_mul, mul_comm, abs3]

theorem abs_eq_abs2 (c : A → L) {a b : Fin n → A} (h : abs3 (fun x => x) a = abs3 (fun x => x) b) :
    abs3 c a = abs3 c b := by
  classical
  have key : ∀ (a : Fin n → A) l, (abs3 c a l : ℝ) = ∑ x, (if c x = l then 1 else 0 : ℝ) * abs3 (fun x => x) a x :=
    fun a l => by rw [← sum_eq_sum_mul_abs (fun x => x) a fun x => if c x = l then 1 else 0]; simp [abs3]
  funext l
  exact Nat.cast_injective (R := ℝ) (by rw [key, key, h])

end count

theorem existsImp8 {R : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = T fun v => f v (x v)) (h6 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0) :
    ExistsImpEqGtDef R T := by
  classical
  refine ExistsImpEqGtDef.aux36 (fun v a => if p v a then 1 else 0) f fun x => ?_
  by_cases hp : ∀ v, p v (x v)
  · simp [hp, hR x hp]
  · obtain ⟨v, fn94⟩ := not_forall.1 hp
    rw [h6 x hp, prod_eq_zero (mem_univ v) (by simp [fn94]), zero_mul]

variable (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ)

theorem eq_powerOf {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : ∀ v, abs3 (c v) (z v) = τ v) :
    eq7 c T n τ z = powerOf n T z := ite_eq_left fun v l => congrFun (h v) l

theorem eq_zero53 {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : ¬∀ v, abs3 (c v) (z v) = τ v) :
    eq7 c T n τ z = 0 := ite_eq_right fun h' => h fun v => funext (h' v)

variable {c T}

theorem abs_eq2 {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : eq7 c T n τ z ≠ 0) :
    ∀ v, abs3 (c v) (z v) = τ v := by_contra fun h' => h (eq_zero53 c T h')

theorem powerOf_ne_zero3 {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : eq7 c T n τ z ≠ 0) : powerOf n T z ≠ 0 :=
  eq_powerOf c T (abs_eq2 h) ▸ h

theorem sumMul_eq_sum [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : ∀ v, abs3 (c v) (z v) = τ v) : sumMulNamespace β τ = ∑ v, ∑ i, β v (c v (z v i)) :=
  sum_congr rfl fun v _ => by rw [sum_eq_sum_mul_abs, h]

theorem existsImp_powerOf (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ) : ExistsImpEqGtDef (eq7 c T n τ) (powerOf n T) :=
  existsImp8 (fun _ a => a) (fun v a => abs3 (c v) a = τ v) (fun _ => eq_powerOf c T)
    fun _ => eq_zero53 c T

def absTheoremFin (c : ∀ v, X v → Λ v) (z : ∀ v, Fin n → X v) (v : V) (l : Λ v) : Fin (n + 1) := ⟨abs3 (c v) (z v) l, abs_lt_add_one ..⟩

theorem absTheorem_eq_iff_abs {z : ∀ v, Fin n → X v} {τ : ∀ v, Λ v → Fin (n + 1)} :
    absTheoremFin c z = τ ↔ ∀ v, abs3 (c v) (z v) = fun l => (τ v l : ℕ) := by
  simp only [funext_iff, Fin.ext_iff, absTheoremFin]

theorem sum_eq_absTheorem [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)]
    (U : (∀ v, Λ v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ)
    (hU : ∀ τ z, ¬(∀ v, abs3 (c v) (z v) = fun l => (τ v l : ℕ)) → U τ z = 0) (z : ∀ v, Fin n → X v) :
    (∑ τ, U τ) z = U (absTheoremFin c z) z := by
  rw [Finset.sum_apply]
  exact sum_eq_single _ (fun τ _ hτ => hU τ z fun h => hτ (absTheorem_eq_iff_abs.2 h).symm) (by simp)

theorem fin_add_one_eq_of_sum [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∑ τ : ∀ v, Λ v → Fin (n + 1), eq7 c T n (fun v l => τ v l) = powerOf n T := by
  funext z
  rw [sum_eq_absTheorem (c := c) _ fun _ _ => eq_zero53 c T]
  exact eq_powerOf c T fun _ => rfl

theorem log_card_imp_fin [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (n : ℕ) :
    Real.log (Fintype.card (∀ v, Λ v → Fin (n + 1))) = (∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1) := by
  simp [prod_pow_eq_pow_sum]

def curryTransArrowCongr (X : Type) (m n : ℕ) : (Fin m → Fin n → X) ≃ (Fin (m * n) → X) :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl X))

theorem prod_eq_gt_curryTrans {M : Type} [CommMonoid M] {m : ℕ} (f : (∀ v, X v) → M) (z : ∀ v, Fin m → Fin n → X v) :
    (∏ k, f fun v => curryTransArrowCongr (X v) m n (z v) k) = ∏ j, ∏ i, f fun v => z v j i := by
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.prod_comp]
  simp [curryTransArrowCongr, Function.uncurry]

theorem powerOf_mul_eq_gt {m : ℕ} (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin m → Fin n → X v) :
    (powerOf (m * n) T fun v => curryTransArrowCongr (X v) m n (z v)) = powerOf m (powerOf n T) z := prod_eq_gt_curryTrans T z

theorem sum_curryTrans_eq_sum {A : Type} {m : ℕ} (f : A → ℝ) (a : Fin m → Fin n → A) :
    ∑ k, f (curryTransArrowCongr A m n a k) = ∑ j, ∑ i, f (a j i) := by
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
  simp [curryTransArrowCongr, Function.uncurry]

end CoreLib.Networks
