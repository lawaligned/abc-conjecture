import Arithmetic.ExplicitBounds.NSDominates.Dominates

section

noncomputable section
namespace ExplicitBounds2.NSDominates
open _root_.NumberField Height Module AbcStatement2 MvPolynomial

namespace Def
variable {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.Def K F)

theorem eq327 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [Arithmetic2.V.Def.val, hx]

theorem zero_eq_zero4 : z.val 0 = 0 :=
  (eq327 z z.A.zero_mem).trans (map_zero z.φ)

theorem eq538 : z.val 1 = 1 :=
  (eq327 z z.A.one_mem).trans (map_one z.φ)

theorem add_eq_add3 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y :=
    by
  rw [eq327 z (add_mem hx hy), eq327 z hx, eq327 z hy, ← map_add]
  rfl

theorem mul_eq_mul5 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y :=
    by
  rw [eq327 z (mul_mem hx hy), eq327 z hx, eq327 z hy, ← map_mul]
  rfl

theorem inv_eq_inv {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [zero_eq_zero4]
  · refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← mul_eq_mul5 z hx hx', mul_inv_cancel₀ h0, eq538]

theorem ne_zero13 {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y ≠ 0 := by
  intro h
  have := mul_eq_mul5 z hy hy'
  rw [mul_inv_cancel₀ h0, eq538, h, zero_mul] at this
  exact one_ne_zero this

theorem eq214 (n : ℕ) : z.val (n : K) = n :=
  (eq327 z (natCast_mem z.A n)).trans (map_natCast z.φ n)

theorem eq134 (a : ℤ) : z.val (a : K) = a :=
  (eq327 z (intCast_mem z.A a)).trans (map_intCast z.φ a)

theorem eq183 [CharZero K] [CharZero F] (r : ℚ) (hr : (r : K) ∈ z.A) :
    z.val (r : K) = (r : F) := by
  have e : (r : K) * r.den = r.num := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz)]
  have h := mul_eq_mul5 z hr (natCast_mem z.A r.den)
  rw [e, eq134, eq214] at h
  rw [show (r : F) = r.num / r.den from Rat.cast_def r, eq_div_iff (Nat.cast_ne_zero.mpr r.den_nz),
    ← h]

theorem aeval_mem_and_aeval {σ : Type} (e : σ → K) (he : ∀ i, e i ∈ z.A) (f : MvPolynomial σ ℤ) :
    aeval e f ∈ z.A ∧ z.val (aeval e f) = aeval (fun i => z.val (e i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A a, eq134 z a⟩
  | add p q hp hq => simpa using ⟨add_mem hp.1 hq.1, by rw [add_eq_add3 z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp => simpa using ⟨mul_mem hp.1 (he i), by rw [mul_eq_mul5 z hp.1 (he i), hp.2]⟩

end Def

section Height
variable {F : Type} [Field F] [NumberField F]

theorem zero_le12 (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem zero_eq_zero2 : ht (0 : F) = 0 := by
  rw [ht, logHeight₁_zero, zero_div]

theorem one_eq_zero2 : ht (1 : F) = 0 := by
  rw [ht, logHeight₁_one, zero_div]

theorem add_le_log_add (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have h := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [← mul_div_cancel_left₀ (Real.log 2) hd.ne', ← add_div, ← add_div]
  gcongr

theorem mul_le_add (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  gcongr
  exact logHeight₁_mul_le x y

theorem inv_eq2 (x : F) : ht x⁻¹ = ht x := by
  rw [ht, ht, logHeight₁_inv]

theorem sub_eq2 (x : F) : ht (-x) = ht x := by
  rw [ht, ht, logHeight₁_neg]

theorem le129 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp [zero_eq_zero2]
  | succ n ih =>
    have h := add_le_log_add (n : F) 1
    rw [one_eq_zero2] at h
    push_cast
    linarith

theorem le_log (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩ <;> simpa [sub_eq2] using le129 n

theorem le_natAbs_add_den (r : ℚ) : ht (r : F) ≤ (r.num.natAbs + r.den) * Real.log 2 := by
  have h := mul_le_add (r.num : F) (r.den : F)⁻¹
  rw [inv_eq2, ← div_eq_mul_inv, ← Rat.cast_def] at h
  have := le_log (F := F) r.num
  have := le129 (F := F) r.den
  linarith

theorem zero_le_log_abs_discr_abs (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem zero_le_logHeight (P : Pair) (z : Arithmetic2.V.Def P.K F) : 0 ≤ logHeightEqGt P z :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

end Height

end ExplicitBounds2.NSDominates
