module

public import Arithmetic.CoreLib.FinAddFinFinOption.OneSuccOne
public import Arithmetic.CoreLib.ImpZeroImp.Lemmas

@[expose] public section

open Finset

namespace CoreLib

namespace finAddFinFinOption.NSAbsSubOne
variable {g m : ℕ}

theorem dist_le_abs_zero (a b : Plane) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

private theorem abs_sub_one_add {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 2 * g) : |-1 + x / g| ≤ 2 := by
  have h1 : 0 ≤ x / g := by positivity
  have h2 : x / g ≤ 2 := div_le_of_le_mul₀ (Nat.cast_nonneg g) zero_le_two h
  rw [abs_le]
  constructor <;> linarith

private theorem mul_add_one_le_mul (j : Fin g) : 2 * (j : ℝ) + 1 ≤ 2 * g := by
  have : (j : ℝ) + 1 ≤ g := by exact_mod_cast j.2
  linarith

theorem abs_toLp_abs_le3 (s : Struct63 g) (i : Fin 2) : |toLpEqGtSubOne s i| ≤ 2 :=
  abs_sub_one_add (by positivity) (mul_add_one_le_mul (s i))

theorem abs_toLp_abs_le2 (e : Pred58 g) (i : Fin 2) : |toLpEqGt e i| ≤ 2 := by
  have h : (e.2.1 : ℝ) ≤ g := by exact_mod_cast e.2.1.is_le
  simp only [toLpEqGt]
  split_ifs
  · exact abs_sub_one_add (by positivity) (by linarith)
  · exact abs_sub_one_add (by positivity) (mul_add_one_le_mul e.2.2)

theorem aux334 (s : Struct63 g) (l : NS3) :
    |toLpEqGtSubOne s 0 - toLpEqGt (oneSuccOne s l) 0| + |toLpEqGtSubOne s 1 - toLpEqGt (oneSuccOne s l) 1| = 1 / g := by
  have hg : (0 : ℝ) ≤ 1 / g := by positivity
  have fwd : ∀ x : ℝ, |(2 * x + 1) / g - 2 * (x + 1) / g| = 1 / g := fun x => by
    rw [abs_sub_comm, ← abs_of_nonneg hg]; congr 1; ring
  have bwd : ∀ x : ℝ, |(2 * x + 1) / g - 2 * x / g| = 1 / g := fun x => by
    rw [← abs_of_nonneg hg]; congr 1; ring
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> simp [toLpEqGtSubOne, toLpEqGt, oneSuccOne, -one_div, fwd, bwd]

theorem abs_toLp_abs_le (p : Pred59 m) (i : Fin 2) : |toLpEqGtDivSub p i| ≤ 2 := by
  have h : (p i : ℝ) ≤ 4 * m := by exact_mod_cast (p i).is_le
  have h1 : 0 ≤ (p i : ℝ) / m := by positivity
  have h2 : (p i : ℝ) / m ≤ 4 := div_le_of_le_mul₀ (Nat.cast_nonneg m) zero_le_four h
  simp only [toLpEqGtDivSub]
  rw [abs_le]
  constructor <;> linarith

theorem toLp_eq_sub (hm : 0 < m) (a b : Bool) :
    toLpEqGtDivSub (fn110 m a b) = !₂[if a then 2 else -2, if b then 2 else -2] := by
  have : (m : ℝ) ≠ 0 := by positivity
  ext i
  fin_cases i <;> cases a <;> cases b <;> simp [toLpEqGtDivSub, fn110, this] <;> norm_num

def mul9 (m : ℕ) : Pred59 m := fun _ => ⟨2 * m, by omega⟩

theorem mul_le14 (hm : 0 < m) {d : Pred59 m → Pred59 m → ℝ} (hd : NeImpLe d) (p : Pred59 m) : d (mul9 m) p ≤ 4 := by
  have h0 : ∀ i, toLpEqGtDivSub (mul9 m) i = 0 := fun i => by
    have : (m : ℝ) ≠ 0 := by positivity
    simp [toLpEqGtDivSub, mul9, this]
  refine (hd _ _ fun a b h => ?_).trans ((dist_le_abs_zero _ _).trans ?_)
  · have := congrArg (fun ne7 => (ne7.1 0 : ℕ)) h
    cases a <;> simp [mul9, fn110] at this <;> omega
  · rw [h0, h0, zero_sub, zero_sub, abs_neg, abs_neg]
    linarith [abs_toLp_abs_le p 0, abs_toLp_abs_le p 1]

private theorem eq_and_eq (hm : 0 < m) {a b a' b' : Bool} (h : fn110 m a b = fn110 m a' b') : a = a' ∧ b = b' := by
  have h0 := congrArg (fun p => (p 0 : ℕ)) h
  have h1 := congrArg (fun p => (p 1 : ℕ)) h
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [fn110] at h0 h1 ⊢ <;> omega

private theorem le156 (hm : 0 < m) {d : Pred59 m → Pred59 m → ℝ} (hd : NeImpLe d) {a b a' b' : Bool}
    (h : a = a' ∨ b = b') : d (fn110 m a b) (fn110 m a' b') ≤ 4 := by
  refine (hd _ _ fun a₀ b₀ h₀ => ?_).trans ((dist_le_abs_zero _ _).trans ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h₀
    obtain ⟨rfl, rfl⟩ := eq_and_eq hm h1
    obtain ⟨rfl, rfl⟩ := eq_and_eq hm h2
    simp at h
  · rw [toLp_eq_sub hm, toLp_eq_sub hm]
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp at h ⊢ <;> norm_num

theorem trueFalse_le_mul_sqrt (hm : 0 < m) (F : ImpZeroImp (Pred59 m)) (hd : NeImpLe F.d) : trueFalseAdd F.d ≤ 8 * √2 := by
  have sq : ∀ {a b a' b' : Bool}, a = a' ∨ b = b' → F.d (fn110 m a b) (fn110 m a' b') ^ 2 ≤ 4 ^ 2 := fun h =>
    pow_le_pow_left₀ (F.zero_le22 ..) (le156 hm hd h) 2
  have hq := F.aux22 (fn110 m true true) (fn110 m true false) (fn110 m false false) (fn110 m false true)
  have h1 := sq (a := true) (b := true) (a' := true) (b' := false) (.inl rfl)
  have h2 := sq (a := true) (b := false) (a' := false) (b' := false) (.inr rfl)
  have h3 := sq (a := false) (b := false) (a' := false) (b' := true) (.inl rfl)
  have h4 := sq (a := false) (b := true) (a' := true) (b' := true) (.inr rfl)
  unfold trueFalseAdd
  generalize F.d (fn110 m true true) (fn110 m false false) = x at hq ⊢
  generalize F.d (fn110 m true false) (fn110 m false true) = y at hq ⊢
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  nlinarith [sq_nonneg (x - y)]

end finAddFinFinOption.NSAbsSubOne

end CoreLib
