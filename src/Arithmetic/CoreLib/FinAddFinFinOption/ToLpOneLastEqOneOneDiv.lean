module

public import Arithmetic.CoreLib.FinAddFinFinOption.ToLpOneSuccEqPointOf
public import Arithmetic.CoreLib.ImpZeroImp.PullbackEq

@[expose] public section

open Finset

namespace CoreLib.finAddFinFinOption.NSEq24

theorem sum_fin_mul_divNat {n h : ℕ} (φ : Fin n → ℕ → ℝ) :
    ∑ x : Fin (n * h), (φ x.divNat x - φ x.divNat (x + 1)) = ∑ a : Fin n, (φ a (a * h) - φ a ((a + 1) * h)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have h6 : ∀ k : Fin h, (finProdFinEquiv (a, k)).divNat = a := fun k =>
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, k))
  have := sum_range_sub' (fun k => φ a (k + h * a)) h
  rw [sum_range, zero_add] at this
  simp only [h6, finProdFinEquiv_apply_val, add_right_comm _ (h * a) 1, this]
  congr 2 <;> ring

variable {P : Type} (F : ImpZeroImp P) {g m h : ℕ} {κ : ℝ} (ι : Pred59 m → P) (Φ : Plane → P)

def fn52 : Prop :=
  ∀ a a' : Plane, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → F.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|

def Eq7 (κ : ℝ) : Prop := ∀ a : Plane, (∀ i, |a i| ≤ 2) → ∀ p, |F.d (Φ a) (ι p) - dist a (toLpEqGtDivSub p)| ≤ κ

noncomputable def fn227 (s : Struct63 (2 * m * h)) (l : NS3) : ℝ :=
  1 / (2 * m * h : ℕ) -
    (F.d (Φ (toLpEqGtSubOne s)) (ι (target (fn237 s) l)) - F.d (Φ (toLpEqGt (oneSuccOne s l))) (ι (target (fn237 s) l)))

variable {F Φ}

theorem fn52.toLp_oneSucc_le_one (hΦ : fn52 F Φ) (s : Struct63 g) (l : NS3) :
    F.d (Φ (toLpEqGtSubOne s)) (Φ (toLpEqGt (oneSuccOne s l))) ≤ 1 / g := by
  obtain ⟨i, b⟩ := l
  refine (hΦ _ _ (abs_toLp_abs_le3 s) (abs_toLp_abs_le2 _)).trans_eq ?_
  have hg : (0 : ℝ) ≤ 1 / g := by positivity
  rw [toLp_eq_pointOf_mid s i, toLp_oneSucc_eq_pointOf, aux347]
  cases b
  · simp only [Bool.false_eq_true, ite_false, mid_sub_subOne_eq, abs_of_nonneg hg]
  · simp only [ite_true, mid_sub_subOne_add, abs_neg, abs_of_nonneg hg]

theorem fn52.le_div_mul_sub (hΦ : fn52 F Φ) (s : Struct63 (2 * m * h)) (i : Fin 2) (b : Bool) :
    fn227 F ι Φ s (i, b) ≤ 2 / (2 * m * h : ℕ) - (if b then 1 else -1) *
      (F.d (Φ (pointOf i (subOneAdd (2 * m * h) (s i)) (mid (2 * m * h) (s i.rev)))) (ι (target (fn237 s) (i, b))) -
        F.d (Φ (pointOf i (subOneAdd (2 * m * h) (s i + 1)) (mid (2 * m * h) (s i.rev)))) (ι (target (fn237 s) (i, b)))) := by
  have h₁ := F.le_add4 (Φ (toLpEqGt (oneSuccOne s (i, !b)))) (Φ (toLpEqGtSubOne s)) (ι (target (fn237 s) (i, b)))
  have h₂ := hΦ.toLp_oneSucc_le_one s (i, !b)
  have h₃ : (2 : ℝ) / (2 * m * h : ℕ) = 1 / (2 * m * h : ℕ) + 1 / (2 * m * h : ℕ) := by ring
  rw [F.eq137] at h₂
  rw [fn227]
  rw [toLp_oneSucc_eq_pointOf] at h₁ h₂ ⊢
  cases b <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] at h₁ h₂ ⊢ <;> linarith

variable {ι}

theorem fn52.sum_eqEq_le_mul (hΦ : fn52 F Φ) (hι : Eq7 F ι Φ κ) (hm : 2 ≤ m) (i : Fin 2) (b : Bool)
    (r : Fin (2 * m * h)) : ∑ x, fn227 F ι Φ (eqEq5 i x r) (i, b) ≤ 2 * m * (1 / m ^ 2 + 2 * κ) := by
  have hg : ((2 * m * h : ℕ) : ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  set φ : Fin (2 * m) → ℕ → ℝ := fun a n =>
    F.d (Φ (pointOf i (subOneAdd (2 * m * h) n) (mid (2 * m * h) r))) (ι (target (eqEq5 i a r.divNat) (i, b))) with hφ
  have hcell : ∀ a : Fin (2 * m),
      1 / m - 1 / m ^ 2 - 2 * κ ≤ (if b then 1 else -1 : ℝ) * (φ a (a * h) - φ a ((a + 1) * h)) := fun a => by
    have hE := one_div_sub_one_div_pow_le hm i b a r
    have h₁ := abs_le.1 (hι _ (abs_pointOf_abs_le i (abs_subOne_abs_le (Nat.mul_le_mul_right h a.2.le)) (abs_mid_abs_le r))
      (target (eqEq5 i a r.divNat) (i, b)))
    have h₂ := abs_le.1 (hι _ (abs_pointOf_abs_le i (abs_subOne_abs_le (Nat.mul_le_mul_right h (Nat.succ_le_of_lt a.2)))
      (abs_mid_abs_le r)) (target (eqEq5 i a r.divNat) (i, b)))
    simp only [hφ]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hE ⊢ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  calc ∑ x, fn227 F ι Φ (eqEq5 i x r) (i, b)
      ≤ ∑ x : Fin (2 * m * h), (2 / (2 * m * h : ℕ) - (if b then 1 else -1 : ℝ) *
          (φ x.divNat x - φ x.divNat (x + 1))) := sum_le_sum fun x _ => by
        simpa only [eqEq_eq3, eqEq_rev_eq, eqEq_eq_eqEq_divNat] using hΦ.le_div_mul_sub ι (eqEq5 i x r) i b
    _ = 2 - ∑ a : Fin (2 * m), (if b then 1 else -1 : ℝ) * (φ a (a * h) - φ a ((a + 1) * h)) := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_fin_mul_divNat, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel₀ _ hg]
    _ ≤ 2 - ∑ _a : Fin (2 * m), (1 / m - 1 / m ^ 2 - 2 * κ) := sub_le_sub_left (sum_le_sum fun a _ => hcell a) _
    _ = 2 * m * (1 / m ^ 2 + 2 * κ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring

theorem fn52.sum_struct_mul_sum (hΦ : fn52 F Φ) (hι : Eq7 F ι Φ κ) (hm : 2 ≤ m) :
    ∑ s : Struct63 (2 * m * h), ∑ l, fn227 F ι Φ s l ≤ 4 * ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) fun l _ => ?_).trans_eq
    (by simp)
  rw [sum_eq_sum_eqEq l.1]
  exact (sum_le_card_nsmul _ _ _ fun r _ => hΦ.sum_eqEq_le_mul hι hm l.1 l.2 r).trans_eq (by simp)

theorem Eq7.aux365 (hι : Eq7 F ι Φ κ) (s : Struct63 (2 * m * h)) (l : NS3) :
    |F.d (Φ (toLpEqGtSubOne s)) (ι (target (fn237 s) l)) - 1| ≤ κ + 2 / m :=
  (abs_sub_le ..).trans (add_le_add (hι _ (abs_toLp_abs_le3 s) _) (aux389 s l))

theorem Eq7.toLp_oneLast_eqOne_oneDiv (hι : Eq7 F ι Φ κ) (e : LabelledNetwork (2 * m * h)) :
    F.d (Φ (toLpEqGt (oneLastZero e))) (ι (eqOne2 (oneDivNatDef e))) ≤ κ + 1 / m := by
  have := (abs_le.1 (hι _ (abs_toLp_abs_le2 (oneLastZero e)) (eqOne2 (oneDivNatDef e)))).2
  linarith [dist_toLp_oneLast_toLp e]

end CoreLib.finAddFinFinOption.NSEq24
