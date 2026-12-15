import Arithmetic.ExplicitBounds.NSLeExpSub.MulEqMulExistsDerivation

section

noncomputable section

open NS287.V IntermediateField
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

private theorem le_exp_sub_one {x : ℤᵐ⁰} (hx : x < 1) : x ≤ WithZero.exp (-1) := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at hx ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
    exact WithZero.exp_le_exp.2 (by omega)

private theorem one_sub_algebraMap_mul (P : fn3 k F) {g f : F}
    (hg : P.1 g ≤ WithZero.exp 1) (hf : P.1 (f - P.u) = WithZero.exp (-2)) :
    P.1 (g - algebraMap k F (P.ev (g * P.u)) * (existsDerivationEq k P.u f / f)) ≤ 1 := by
  have hu0 : P.u ≠ 0 := P.one_eq_exp_sub_one_and_eq.2.2
  have hu : P.1 P.u = WithZero.exp (-1) := P.one_eq_exp_sub_one_and_eq.1
  set r := f - P.u with hr
  have hr0 : r ≠ 0 := fun e => by
    rw [e, map_zero] at hf
    exact WithZero.exp_ne_zero hf.symm
  have h6 : P.fn66 r = 2 := by
    rw [fn3.fn66, hf, WithZero.log_exp]
    norm_num
  have hfu : f = P.u + r := by
    rw [hr]
    ring
  have hfv : P.1 f = WithZero.exp (-1) := by
    rw [hfu, P.1.map_add_eq_of_lt_left (by rw [hf, hu]; exact WithZero.exp_lt_exp.2 (by norm_num)),
      hu]
  have h8 : f ≠ 0 := fun e => by
    rw [e, map_zero] at hfv
    exact WithZero.exp_ne_zero hfv.symm
  set s := existsDerivationEq k P.u r with x2
  have hs : P.1 s ≤ WithZero.exp (-1) := by
    have := one_existsDerivation_le_exp P hr0
    rw [h6] at this
    exact this.trans (WithZero.exp_le_exp.2 (by norm_num))
  have h9 : existsDerivationEq k P.u f = 1 + s := by
    rw [hfu, map_add, existsDerivation_eq_one (transcendentalAnd2 P)]
  set A := algebraMap k F (P.ev (g * P.u)) with hA
  have key : g - A * (existsDerivationEq k P.u f / f) =
      (g * P.u - A) / P.u + A * (r - P.u * s) / (P.u * f) := by
    rw [h9]
    field_simp
    rw [hfu]
    ring
  have hgu : P.1 (g * P.u) ≤ 1 := by
    rw [map_mul, hu]
    calc P.1 g * WithZero.exp (-1) ≤ WithZero.exp 1 * WithZero.exp (-1) := by gcongr
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  rw [key]
  refine P.1.map_add_le ?_ ?_
  · have h1 := le_exp_sub_one (P.one_sub_algebraMap_lt_one hgu)
    rw [map_div₀, hu, div_eq_mul_inv, ← WithZero.exp_neg]
    calc P.1 (g * P.u - A) * WithZero.exp (-(-1)) ≤ WithZero.exp (-1) * WithZero.exp (-(-1)) :=
          by gcongr
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  · have h2 : P.1 (r - P.u * s) ≤ WithZero.exp (-2) := by
      refine P.1.map_sub_le hf.le ?_
      rw [map_mul, hu]
      have hus : WithZero.exp (-1) * P.1 s ≤ WithZero.exp (-1) * WithZero.exp (-1) := by gcongr
      calc WithZero.exp (-1) * P.1 s ≤ WithZero.exp (-1) * WithZero.exp (-1) := hus
        _ = WithZero.exp (-2) := by rw [← WithZero.exp_add]; norm_num
    rw [map_div₀, map_mul, map_mul, hu, hfv, ← WithZero.exp_add, div_eq_mul_inv,
      ← WithZero.exp_neg]
    calc P.1 A * P.1 (r - P.u * s) * WithZero.exp (-(-1 + -1)) ≤
          1 * WithZero.exp (-2) * WithZero.exp (-(-1 + -1)) :=
          by gcongr; exact one_algebraMap_le_one2 P _
      _ = 1 := by rw [one_mul, ← WithZero.exp_add]; norm_num

private theorem one_algebraMap_mul_existsDerivation (P : fn3 k F) (a : k) {f : F} (hf : P.1 f = 1) :
    P.1 (algebraMap k F a * (existsDerivationEq k P.u f / f)) ≤ 1 := by
  rw [map_mul, map_div₀, hf, div_one]
  exact mul_le_one' (one_algebraMap_le_one2 P a) (one_existsDerivation_le_one P hf.le)

theorem mem_ne_zero_and {w : F} (hw : TranscendentalAndIsSeparable k w) (S : Finset (fn3 k F)) {h : F}
    (hh : ∀ Q ∈ S, Q.1 (h * existsDerivationEq k Q.u w) ≤ WithZero.exp 1) :
    ∃ (f : fn3 k F → F) (a : fn3 k F → k), (∀ Q ∈ S, f Q ≠ 0) ∧ ∀ P ∈ S,
      P.1 ((h - ∑ Q ∈ S, algebraMap k F (a Q) * (existsDerivationEq k w (f Q) / f Q)) * existsDerivationEq k P.u
          w) ≤ 1 := by
  classical
  have h6 : ∀ Q : fn3 k F, ∃ f : F, (Q ∈ S → Q.1 (f - Q.u) = WithZero.exp (-2)) ∧
      ∀ P ∈ S, P ≠ Q → P.1 (f - 1) = WithZero.exp (-1) := fun Q => by
    obtain ⟨f, hf⟩ := approx S (fun P => if P = Q then Q.u else 1)
      (fun P => if P = Q then -2 else -1)
    exact ⟨f, fun hQ => by simpa using hf Q hQ, fun P hP hPQ => by simpa [hPQ] using hf P hP⟩
  choose f h8 hfP using h6
  have h9 : ∀ Q, ∀ P ∈ S, P ≠ Q → P.1 (f Q) = 1 := fun Q P hP hPQ => by
    have fn94 := hfP Q P hP hPQ
    have hsplit : f Q = 1 + (f Q - 1) := by ring
    have hlt : P.1 (f Q - 1) < P.1 1 := by
      rw [fn94, map_one]
      exact WithZero.exp_lt_exp.2 (by norm_num)
    rw [hsplit, P.1.map_add_eq_of_lt_left hlt, map_one]
  have ne_zero : ∀ Q ∈ S, f Q ≠ 0 := fun Q hQ e => by
    have fn94 := h8 Q hQ
    rw [e, zero_sub, Valuation.map_neg, Q.one_eq_exp_sub_one_and_eq.1] at fn94
    have := congrArg WithZero.log fn94
    simp at this
  refine ⟨f, fun Q => Q.ev (h * existsDerivationEq k Q.u w * Q.u), ne_zero, fun P hP => ?_⟩
  have arg18 : ∀ Q, algebraMap k F (Q.ev (h * existsDerivationEq k Q.u w * Q.u)) * (existsDerivationEq k w (f Q) / f Q) *
      existsDerivationEq k P.u w = algebraMap k F (Q.ev (h * existsDerivationEq k Q.u w * Q.u)) *
        (existsDerivationEq k P.u (f Q) / f Q) := fun Q => by
    rw [existsDerivation_eq_existsDerivation_mul (transcendentalAnd2 P) hw (f Q)]
    ring
  rw [sub_mul, Finset.sum_mul, Finset.sum_congr rfl fun Q _ => arg18 Q,
    ← Finset.add_sum_erase S _ hP, ← sub_sub]
  refine P.1.map_sub_le (one_sub_algebraMap_mul P (hh P hP) (h8 P hP))
    (P.1.map_sum_le fun Q hQ => one_algebraMap_mul_existsDerivation P _
      (h9 Q P hP (Finset.ne_of_mem_erase hQ).symm))

end ExplicitBounds2.NSLeExpSub
