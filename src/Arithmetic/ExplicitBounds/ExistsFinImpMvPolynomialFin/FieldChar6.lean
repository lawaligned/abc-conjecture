import Arithmetic.ExplicitBounds.ExistsFinImpMvPolynomialFin.FieldCharImpFieldPowerImpFieldPower

section

noncomputable section
namespace ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
namespace FieldCharImpFieldPower2
open Polynomial NS393.NSAddLePow

variable {L : Type} [Field L] [CharZero L]

theorem coeff_eq_zero4 {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hm : P.natDegree = m)
    (hs : ∀ s ∈ NSAddLePow.fn111 m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ)
    (hk : PowerSeries.coeff 0 (P.coeff k) = 0) : P.coeff k = 0 := by
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    apply hs _ _ hk
    simp only [NSAddLePow.fn111, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, h, rfl⟩)
  · rw [← hm, hP.coeff_natDegree] at hk
    simp at hk
  · exact coeff_eq_zero_of_natDegree_lt (hm ▸ h)

theorem addOne_monic_and_addOne_natDegree_eq {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (addOneInv n g).Monic ∧ (addOneInv n g).natDegree = n := by
  have hle : (addOneInv n g).natDegree ≤ n := by
    unfold addOneInv
    refine (natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans ?_)
    omega
  have hc : (addOneInv n g).coeff n = 1 := by
    have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
    simp only [addOneInv, coeff_smul, coeff_derivative, h1, one_mul]
    rw [show ((n : PowerSeries L) + 1) =
        algebraMap ℚ (PowerSeries L) (n + 1) by simp, Algebra.smul_def,
      ← map_mul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n), map_one]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one n hle hc, le_antisymm hle ?_⟩
  exact le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)

theorem aevalEq_monic_and_aevalEq_natDegree_eq (n k : ℕ) (g : (PowerSeries L)[X]) :
    (aevalEqGtAddOne n k g).Monic ∧ (aevalEqGtAddOne n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [aevalEqGtAddOne, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem mem_addOne_imp_mem {n : ℕ} {g : (PowerSeries L)[X]} {s : PowerSeries L} :
    (s ∈ NSAddLePow.fn111 n (addOneInv n g) → s ∈ NSAddLePow.fn111 (n + 1) g) ∧
    (∀ k ≤ n, s ∈ NSAddLePow.fn111 n (aevalEqGtAddOne n k g) → s ∈ NSAddLePow.fn111 (n + 1) g) ∧
    (∀ k ≤ n, s = g.coeff k → s ∈ NSAddLePow.fn111 (n + 1) g) := by
  simp only [NSAddLePow.fn111, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun h => Or.inl (Or.inr h), fun k hk h => Or.inr ⟨k, by omega, h⟩,
    fun k hk h => Or.inl (Or.inl ⟨k, by omega, h.symm⟩)⟩

omit [CharZero L] in
theorem hasseDeriv_add_one_eq_one {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    hasseDeriv (n + 1) g = 1 := by
  have h0 : (hasseDeriv (n + 1) g).natDegree = 0 := by
    have := natDegree_hasseDeriv_le g (n + 1)
    omega
  have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
  rw [eq_C_of_natDegree_eq_zero h0, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one,
      one_mul, h1, C_1]

omit [CharZero L] in
theorem hasseDeriv_eval_zero_eq_coeff (k : ℕ) (g : (PowerSeries L)[X]) : (hasseDeriv k g).eval 0 =
    g.coeff k := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul]

omit [CharZero L] in
theorem eval_coeff_zero_eq_constantCoeff_eval (p : (PowerSeries L)[X]) (a : PowerSeries L) :
    PowerSeries.coeff 0 (p.eval a) = (p.map PowerSeries.constantCoeff).eval
        (PowerSeries.coeff 0 a) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    eval_map, eval₂_hom]

omit [CharZero L] in
theorem derivative_eval_one_eq_sum_mem_range {N : ℕ} {G : L[X]} (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  have hlt : (derivative G).natDegree < N + 1 := by
    have := natDegree_derivative_le G
    omega
  rw [eval_eq_sum_range' hlt, Finset.sum_range_succ' (fun k => (k : L) * G.coeff k),
    Finset.sum_range_succ, coeff_derivative,
        coeff_eq_zero_of_natDegree_lt (show G.natDegree < N + 1 by omega)]
  simp only [one_pow, mul_one, zero_mul, add_zero, Nat.cast_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_derivative]
  push_cast
  ring

omit [CharZero L] in
theorem coeff_zero_mul_coeffOne {s : PowerSeries L} (hs : s = 0 ∨ PowerSeries.coeff 0 s ≠ 0) :
    PowerSeries.coeff 0 s * coeffOneDiv s = PowerSeries.coeff 1 s := by
  rcases hs with rfl | hs
  · simp [coeffOneDiv]
  · rw [coeffOneDiv]
    field_simp

theorem mul_add_one_mul_pow_add {n d : ℕ} {M : ℝ} (hnd : n + 1 ≤ d) (hM : 1 ≤ M) :
    2 + (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ 4 * d * 4 ^ d * M := by
  have h4 : (4 : ℝ) ^ (n + 1) ≤ 4 ^ d := pow_le_pow_right₀ (by norm_num) hnd
  have h8 : (n : ℝ) + 1 ≤ d := by exact_mod_cast hnd
  have h6 : (1 : ℝ) ≤ d := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h9 : (4 : ℝ) ≤ 4 ^ d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : 1 ≤ d)
  have hP : (4 : ℝ) ≤ 4 ^ d * M := by nlinarith
  have h1 : (n + 2 : ℝ) * 4 ^ (n + 1) ≤ (d + 1) * 4 ^ d :=
    mul_le_mul (by linarith) h4 (by positivity) (by positivity)
  have h2 : (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ (d + 1) * (4 ^ d * M) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 h6) (by positivity : (0 : ℝ) ≤ 4 ^ d * M)]

end FieldCharImpFieldPower2

open Polynomial NS393.NSAddLePow FieldCharImpFieldPower2 in
theorem fieldChar15 : FieldCharImpFieldPower2 := by
  intro hCB h8 x2 x3 x4 h9 L _ _ _ w d n hnd ih g hg h10 hsym x hx hx0
  set M := max 1 (w (d.factorial : L))⁻¹ with x5
  set c := 4 * (d : ℝ) * 4 ^ d * M with x6
  set B := c ^ n with x7
  have hM : 1 ≤ M := le_max_left _ _
  have h6 : (1 : ℝ) ≤ 4 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hc : 1 ≤ c :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h6
        (one_le_pow₀ (by norm_num))) hM
  have hB : 1 ≤ B := one_le_pow₀ hc
  have m2 : MemCoeffZero w n (addOneInv n g) := by
    intro s hs
    exact hsym s (mem_addOne_imp_mem.1 hs)
  have h11 : ∀ k ≤ n, MemCoeffZero w n (aevalEqGtAddOne n k g) := by
    intro k hk s hs
    exact hsym s (mem_addOne_imp_mem.2.1 k hk hs)
  have h14 : ∀ k ≤ n, w (coeffOneDiv (g.coeff k)) ≤ 1 :=
      fun k hk => (hsym _ (mem_addOne_imp_mem.2.2 k hk rfl)).2
  obtain ⟨h15, h16⟩ := addOne_monic_and_addOne_natDegree_eq hg h10
  have hxu : PowerSeries.coeff 0 x ≠ 0 :=
    h8 L g x hg (coeff_eq_zero4 hg h10 fun s hs => (hsym s hs).1) hx hx0
  obtain ⟨a, ha, hy, hyx, hyb, hc0, x8⟩ := x4 L w n g x hg h10 (fun s hs => (hsym s hs).1) hx
  have h17 : coeffOneDiv (0 : PowerSeries L) = 0 := by simp [coeffOneDiv]
  have h18 : coeffOneDiv (1 : PowerSeries L) = 0 := by simp [coeffOneDiv]
  have h19 : w (coeffOneDiv a) ≤ B := by
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [h17, map_zero]
      linarith
    · exact ih _ h15 h16 m2 a (ha.resolve_left ha0) ha0
  have hau : a = 0 ∨ PowerSeries.coeff 0 a ≠ 0 := by
    rcases eq_or_ne a 0 with h | ha0
    · exact Or.inl h
    · exact Or.inr (h8 L _ a h15 (coeff_eq_zero4 h15 h16 fun s hs => (m2 s hs).1)
        (ha.resolve_left ha0) ha0)
  have h20 : ∀ k < n + 1 + 1, w (coeffOneDiv ((hasseDeriv k g).eval a)) ≤ B := by
    intro k hk
    by_cases hz : (hasseDeriv k g).eval a = 0
    · rw [hz, h17, map_zero]
      linarith
    by_cases h22 : k ≤ n
    · rcases eq_or_ne a 0 with rfl | ha0
      · rw [hasseDeriv_eval_zero_eq_coeff]
        exact (h14 k h22).trans hB
      · obtain ⟨h24, h25⟩ := aevalEq_monic_and_aevalEq_natDegree_eq n k g
        exact ih _ h24 h25 (h11 k h22) _ (x8 ha0 k h22) hz
    · obtain rfl : k = n + 1 := by omega
      rw [hasseDeriv_add_one_eq_one hg h10, eval_one, h18, map_zero]
      linarith
  rcases hy with hy0 | h26
  · obtain rfl : x = a := sub_eq_zero.1 hy0
    calc w (coeffOneDiv x) ≤ B := h19
      _ ≤ c * B := le_mul_of_one_le_left (by linarith) hc
      _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]
  have h27 : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 x := by
    intro h
    apply h26
    rw [map_sub, h, sub_self]
  have hg0 : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 x) = 0 := by
    rw [← eval_coeff_zero_eq_constantCoeff_eval, hx, map_zero]
  have h28 : ∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 x - b) := by
    intro b hb
    rw [← map_sub]
    exact hyb b hb
  obtain ⟨h29, h30, hgd, h33, h34⟩ := x3 L w _ _ _ hg0 h27 h28
  have h35 : ((g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X)).natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (C (PowerSeries.coeff 0 a) + C
        (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    have h2 := (natDegree_map_le (f := PowerSeries.constantCoeff) (p := g)).trans h10.le
    nlinarith
  generalize (g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) = G at h29 h30 h33 h34 h35
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 (x - a) ^ k =
      G.coeff k := by
    intro k
    rw [h34 k, eval_coeff_zero_eq_constantCoeff_eval, ← hasseDeriv_map, map_sub]
  obtain ⟨-, h36⟩ := x2 L g a (x - a) (by rw [show a + (x - a) = x by ring]; exact hx) h26 hc0
  rw [h10] at h36
  simp only [hz] at h36
  rw [← derivative_eval_one_eq_sum_mem_range h35] at h36
  have h37 : (derivative G).eval 1 ≠ 0 := by
    rw [h30]
    exact mul_ne_zero (sub_ne_zero.2 h27.symm) hgd
  have h38 : ∀ k, w (G.coeff k) ≤ 4 ^ (n + 1) * M * w ((derivative G).eval 1) := by
    intro k
    refine (hCB L w G (n + 1) k h35 h29 h33).1.trans ?_
    gcongr
    exact h9 L w (n + 1) d hnd
  have h39 : w (coeffOneDiv (x - a)) ≤ (n + 2) * 4 ^ (n + 1) * M * B := by
    have h40 : 0 < w ((derivative G).eval 1) := w.pos h37
    have h1 : w ((derivative G).eval 1) * w (coeffOneDiv (x - a)) ≤
        ∑ k ∈ Finset.range (n + 1 + 1), 4 ^ (n + 1) * M * w ((derivative G).eval 1) * B := by
      rw [← map_mul, eq_neg_of_add_eq_zero_left h36, AbsoluteValue.map_neg]
      refine (AbsoluteValue.sum_le w _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [map_mul]
      exact mul_le_mul (h38 k) (h20 k (Finset.mem_range.1 hk)) (w.nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) h40
    push_cast
    ring
  have hsum : PowerSeries.coeff 0 x * coeffOneDiv x =
      PowerSeries.coeff 0 a * coeffOneDiv a + PowerSeries.coeff 0 (x - a) * coeffOneDiv (x - a) := by
    rw [coeff_zero_mul_coeffOne (Or.inr hxu), coeff_zero_mul_coeffOne hau,
      coeff_zero_mul_coeffOne (Or.inr h26), ← map_add]
    congr 1
    ring
  have ha0 : w (PowerSeries.coeff 0 a) ≤ 2 * w (PowerSeries.coeff 0 x) := by
    have h : PowerSeries.coeff 0 a = PowerSeries.coeff 0 x + -PowerSeries.coeff 0 (x - a) := by
      rw [map_sub]
      ring
    rw [h]
    refine (w.add_le _ _).trans ?_
    rw [AbsoluteValue.map_neg]
    linarith
  have hwx : 0 < w (PowerSeries.coeff 0 x) := w.pos hxu
  have hfin : w (PowerSeries.coeff 0 x) * w (coeffOneDiv x) ≤
      w (PowerSeries.coeff 0 x) * ((2 + (n + 2) * 4 ^ (n + 1) * M) * B) := by
    rw [← map_mul, hsum]
    refine (w.add_le _ _).trans ?_
    rw [map_mul, map_mul]
    have e1 := mul_le_mul ha0 h19 (w.nonneg _) (by positivity)
    have e2 := mul_le_mul hyx h39 (w.nonneg _) (w.nonneg _)
    calc _ ≤ 2 * w (PowerSeries.coeff 0 x) * B +
          w (PowerSeries.coeff 0 x) * ((n + 2) * 4 ^ (n + 1) * M * B) := add_le_add e1 e2
      _ = _ := by ring
  calc w (coeffOneDiv x) ≤ (2 + (n + 2) * 4 ^ (n + 1) * M) * B := le_of_mul_le_mul_left hfin hwx
    _ ≤ c * B := mul_le_mul_of_nonneg_right (mul_add_one_mul_pow_add hnd hM) (by linarith)
    _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]

end ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
