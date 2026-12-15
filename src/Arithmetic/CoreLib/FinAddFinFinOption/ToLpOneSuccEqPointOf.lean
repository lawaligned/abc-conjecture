module

public import Arithmetic.CoreLib.FinAddFinFinOption.OneSuccOne

@[expose] public section

open Finset

namespace CoreLib.finAddFinFinOption.NSEq24

noncomputable def pointOf (i : Fin 2) (x y : ℝ) : Plane := WithLp.toLp 2 fun j => if j = i then x else y

theorem abs_pointOf_abs_le (i : Fin 2) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (j : Fin 2) : |pointOf i x y j| ≤ 2 := by
  simp only [pointOf]
  split_ifs <;> assumption

theorem aux347 (i : Fin 2) (x x' y : ℝ) :
    |pointOf i x y 0 - pointOf i x' y 0| + |pointOf i x y 1 - pointOf i x' y 1| = |x - x'| := by
  fin_cases i <;> simp [pointOf]

theorem field150 (i : Fin 2) (x y x' y' : ℝ) :
    dist (pointOf i x y) (pointOf i x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  fin_cases i <;> simp [pointOf, EuclideanSpace.dist_eq, Real.dist_eq, add_comm]

theorem abs_sub_abs_le_dist_pointOf (i : Fin 2) (x y x' y' : ℝ) : |x - x'| ≤ dist (pointOf i x y) (pointOf i x' y') := by
  rw [field150]
  exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem dist_pointOf_le_abs (i : Fin 2) (x y x' y' : ℝ) : dist (pointOf i x y) (pointOf i x' y') ≤ |x - x'| + |y - y'| := by
  rw [field150, Real.sqrt_le_left (by positivity), add_sq, sq_abs, sq_abs]
  linarith [mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))]

theorem dist_pointOf_le_abs_sub_abs_add (i : Fin 2) {x x' : ℝ} (y y' : ℝ) (hx : 1 / 2 ≤ |x - x'|) :
    dist (pointOf i x y) (pointOf i x' y') ≤ |x - x'| + (y - y') ^ 2 := by
  rw [field150, Real.sqrt_le_left (by positivity), add_sq, sq_abs]
  nlinarith [sq_nonneg (y - y'), sq_nonneg ((y - y') ^ 2)]

variable {g m h : ℕ}

noncomputable def subOneAdd (g n : ℕ) : ℝ := -1 + 2 * (n : ℝ) / g

noncomputable def mid (g n : ℕ) : ℝ := -1 + (2 * (n : ℝ) + 1) / g

theorem abs_subOne_abs_le {n : ℕ} (hn : n ≤ g) : |subOneAdd g n| ≤ 2 := by
  have h0 : 0 ≤ 2 * (n : ℝ) / g := by positivity
  have h1 : 2 * (n : ℝ) / g ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    gcongr
  rw [subOneAdd, abs_le]
  constructor <;> linarith

theorem abs_mid_abs_le (n : Fin g) : |mid g n| ≤ 2 := by
  have h0 : 0 ≤ (2 * (n : ℝ) + 1) / g := by positivity
  have h1 : (2 * (n : ℝ) + 1) / g ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    have : (n : ℝ) + 1 ≤ g := by exact_mod_cast n.2
    linarith
  rw [mid, abs_le]
  constructor <;> linarith

theorem mid_sub_subOne_eq (g n : ℕ) : mid g n - subOneAdd g n = 1 / g := by
  rw [mid, subOneAdd]; ring

theorem mid_sub_subOne_add (g n : ℕ) : mid g n - subOneAdd g (n + 1) = -(1 / g) := by
  rw [mid, subOneAdd]; push_cast; ring

theorem subOne_mul_eq_div (hh : 0 < h) (a : ℕ) : subOneAdd (2 * m * h) (a * h) = a / m - 1 := by
  have : (h : ℝ) ≠ 0 := by positivity
  rw [subOneAdd]; push_cast
  rcases eq_or_ne (m : ℝ) 0 with hm | hm
  · simp [hm]
  · field_simp; ring

theorem mid_mul_sub_divNat (n : Fin (2 * m * h)) :
    mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) ∈ Set.Icc (0 : ℝ) (1 / m) := by
  have hg : 0 < 2 * m * h := n.pos
  have hh : 0 < h := Nat.pos_of_mul_pos_left hg
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by nlinarith [Nat.pos_of_mul_pos_right hg])
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hn : (n : ℝ) = h * (n.divNat : ℕ) + (n % h : ℕ) := by exact_mod_cast (Nat.div_add_mod n h).symm
  have hk : ((n % h : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast Nat.mod_lt n hh
  have e : mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) = (2 * (n % h : ℕ) + 1) / (2 * m * h) := by
    rw [mid, hn]; push_cast; field_simp; ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) hm]
  nlinarith

def eqEq5 (i : Fin 2) (x r : Fin g) : Struct63 g := fun j => if j = i then x else r

@[simp] theorem eqEq_eq3 (i : Fin 2) (x r : Fin g) : eqEq5 i x r i = x := ite_eq_left rfl

@[simp] theorem eqEq_rev_eq (i : Fin 2) (x r : Fin g) : eqEq5 i x r i.rev = r := by
  fin_cases i <;> rfl

theorem eqEq_eq_eqEq_divNat {a : ℕ} (i : Fin 2) (x r : Fin (a * h)) : fn237 (eqEq5 i x r) = eqEq5 i x.divNat r.divNat := by
  funext j
  simp only [fn237, eqEq5]
  split_ifs <;> rfl

theorem sum_eq_sum_eqEq (i : Fin 2) (f : Struct63 g → ℝ) : ∑ s, f s = ∑ r, ∑ x, f (eqEq5 i x r) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun s => (s i.rev, s i), fun p => eqEq5 i p.2 p.1, fun s => ?_, fun p => ?_⟩ _ _
    fun s => congrArg f ?_
  · funext j; fin_cases i <;> fin_cases j <;> rfl
  · simp
  · funext j; fin_cases i <;> fin_cases j <;> rfl

theorem toLp_eq_pointOf_mid (s : Struct63 g) (i : Fin 2) : toLpEqGtSubOne s = pointOf i (mid g (s i)) (mid g (s i.rev)) := by
  ext j; fin_cases i <;> fin_cases j <;> rfl

theorem toLp_eq_pointOf_one (e : Pred58 g) : toLpEqGt e = pointOf e.1 (subOneAdd g e.2.1) (mid g e.2.2) := rfl

theorem toLp_oneSucc_eq_pointOf (s : Struct63 g) (i : Fin 2) (b : Bool) :
    toLpEqGt (oneSuccOne s (i, b)) = pointOf i (subOneAdd g (if b then s i + 1 else s i)) (mid g (s i.rev)) := by
  cases b <;> rfl

theorem abs_toLp_abs_le3 (s : Struct63 g) (j : Fin 2) : |toLpEqGtSubOne s j| ≤ 2 := abs_mid_abs_le (s j)

theorem abs_toLp_abs_le2 (e : Pred58 g) (j : Fin 2) : |toLpEqGt e j| ≤ 2 :=
  abs_pointOf_abs_le _ (abs_subOne_abs_le (Nat.lt_succ_iff.1 e.2.1.2)) (abs_mid_abs_le _) j

theorem toLp_target_eq (α : Struct63 (2 * m)) (i : Fin 2) (b : Bool) : toLpEqGtDivSub (target α (i, b)) =
    pointOf i ((α i : ℕ) / m - 1 + if b then 1 else -1) ((α i.rev : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (α i).pos; omega)
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [toLpEqGtDivSub, target, pointOf] <;> field_simp <;> ring

theorem toLp_eqOne_eq_pointOf (e : LabelledNetwork (2 * m)) :
    toLpEqGtDivSub (eqOne2 e) = pointOf e.1 (if e.2.1 then 1 else -1) ((e.2.2 : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := e.2.2.pos; omega)
  obtain ⟨i, b, r⟩ := e
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [toLpEqGtDivSub, eqOne2, pointOf] <;> field_simp <;> ring

theorem toLp_oneLast_eq_pointOf (e : LabelledNetwork g) : toLpEqGt (oneLastZero e) = pointOf e.1 (if e.2.1 then 1 else -1) (mid g e.2.2) := by
  have hg : (g : ℝ) ≠ 0 := by exact_mod_cast e.2.2.pos.ne'
  obtain ⟨i, b, r⟩ := e
  rw [toLp_eq_pointOf_one]
  cases b
  · simp [oneLastZero, subOneAdd]
  · simp only [oneLastZero, subOneAdd, ite_true, Fin.val_last, mul_div_cancel_right₀ _ hg]
    norm_num

theorem dist_toLp_oneLast_toLp (e : LabelledNetwork (2 * m * h)) : dist (toLpEqGt (oneLastZero e)) (toLpEqGtDivSub (eqOne2 (oneDivNatDef e))) ≤ 1 / m := by
  have fn94 := mid_mul_sub_divNat e.2.2
  have h6 : toLpEqGtDivSub (eqOne2 (oneDivNatDef e)) = pointOf e.1 (if e.2.1 then 1 else -1) ((e.2.2.divNat : ℕ) / m - 1) :=
    toLp_eqOne_eq_pointOf _
  rw [toLp_oneLast_eq_pointOf, h6]
  refine (dist_pointOf_le_abs ..).trans ?_
  rw [sub_self, abs_zero, zero_add, abs_of_nonneg fn94.1]
  exact fn94.2

theorem aux389 (s : Struct63 (2 * m * h)) (l : NS3) :
    |dist (toLpEqGtSubOne s) (toLpEqGtDivSub (target (fn237 s) l)) - 1| ≤ 2 / m := by
  obtain ⟨i, b⟩ := l
  have hu := mid_mul_sub_divNat (s i)
  have fn94 := mid_mul_sub_divNat (s i.rev)
  rw [toLp_eq_pointOf_mid s i, toLp_target_eq]
  simp only [fn237]
  generalize mid _ (s i) = x at *
  generalize mid _ (s i.rev) = y at *
  generalize (((s i).divNat : ℕ) : ℝ) / m - 1 = a at *
  generalize (((s i.rev).divNat : ℕ) : ℝ) / m - 1 = β at *
  have hb : |(if b then 1 else -1 : ℝ)| = 1 := by cases b <;> simp
  generalize (if b then 1 else -1 : ℝ) = σ at *
  have h1 := abs_sub_abs_le_dist_pointOf i x y (a + σ) β
  have h2 := dist_pointOf_le_abs i x y (a + σ) β
  have h3 : |(|x - (a + σ)| - 1)| ≤ x - a := by
    rw [← hb, abs_sub_comm x]
    refine (abs_abs_sub_abs_le _ _).trans_eq ?_
    rw [show a + σ - x - σ = -(x - a) by ring, abs_neg, abs_of_nonneg hu.1]
  rw [abs_of_nonneg fn94.1] at h2
  rw [abs_le] at h3 ⊢
  have h4 : (2 : ℝ) / m = 1 / m + 1 / m := by ring
  constructor <;> linarith [hu.1, hu.2, fn94.1, fn94.2]

theorem one_div_sub_one_div_pow_le (hm : 2 ≤ m) (i : Fin 2) (b : Bool) (a : Fin (2 * m)) (r : Fin (2 * m * h)) :
    1 / m - 1 / m ^ 2 ≤ (if b then 1 else -1 : ℝ) *
      (dist (pointOf i (subOneAdd (2 * m * h) (a * h)) (mid (2 * m * h) r)) (toLpEqGtDivSub (target (eqEq5 i a r.divNat) (i, b))) -
        dist (pointOf i (subOneAdd (2 * m * h) ((a + 1) * h)) (mid (2 * m * h) r))
          (toLpEqGtDivSub (target (eqEq5 i a r.divNat) (i, b)))) := by
  have hh : 0 < h := Nat.pos_of_mul_pos_left r.pos
  have fn94 := mid_mul_sub_divNat r
  have hm0 : (0 : ℝ) ≤ 1 / m := by positivity
  have h6 : (1 : ℝ) / m ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
  rw [toLp_target_eq, subOne_mul_eq_div hh, subOne_mul_eq_div hh, eqEq_eq3, eqEq_rev_eq, Nat.cast_succ, add_div, ← one_div_pow]
  generalize mid _ r = y at *
  generalize ((r.divNat : ℕ) : ℝ) / m - 1 = β at *
  generalize ((a : ℕ) : ℝ) / m = x
  generalize (1 : ℝ) / m = μ at *
  have hsq : (y - β) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ fn94.1 fn94.2 2
  cases b
  · have e₁ : |x - 1 - (x - 1 + -1)| = 1 := by norm_num
    have e₂ : |x + μ - 1 - (x - 1 + -1)| = 1 + μ := by rw [abs_of_nonneg] <;> linarith
    have h₁ := dist_pointOf_le_abs_sub_abs_add i y β ((by norm_num      : (1 : ℝ) / 2 ≤ 1).trans e₁.ge)
    have h₂ := abs_sub_abs_le_dist_pointOf i (x + μ - 1) y (x - 1   + -1) β
    simp only [Bool.false_eq_true, ite_false]
    linarith
  · have e₁ : |x - 1 - (x - 1 + 1)| = 1 := by norm_num
    have e₂ : |x + μ - 1 - (x - 1 + 1)| = 1 - μ := by rw [abs_of_nonpos] <;> linarith
    have h₁ := abs_sub_abs_le_dist_pointOf i (x - 1) y (x - 1 +    1) β
    have h₂ := dist_pointOf_le_abs_sub_abs_add i y β ((by linarith     : (1 : ℝ) / 2 ≤ 1 - μ).trans e₂.ge)
    simp only [ite_true]
    linarith

end CoreLib.finAddFinFinOption.NSEq24
