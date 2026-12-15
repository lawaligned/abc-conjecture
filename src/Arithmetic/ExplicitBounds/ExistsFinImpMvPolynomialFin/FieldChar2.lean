import Arithmetic.ExplicitBounds.ExistsFinImpMvPolynomialFin.FieldCharImpFieldPowerImpFieldPower

section

noncomputable section
namespace ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
open Polynomial NS393.NSAddLePow

namespace FieldCharImpFieldPowerImpFieldPower

section Ring
variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem addOne_monic_and_addOne_natDegree_eq [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (addOneInv n g).Monic ∧ (addOneInv n g).natDegree = n := by
  have hc : ∀ m, (addOneInv n g).coeff m =
      ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * ((m : R) + 1)) := by
    intro m
    rw [addOneInv, coeff_smul, coeff_derivative]
  have hlead : g.coeff (n + 1) = 1 := hd ▸ hg.coeff_natDegree
  have hn : (addOneInv n g).coeff n = 1 := by
    rw [hc, hlead, one_mul, Algebra.smul_def]
    have h : ((n : R) + 1) = algebraMap ℚ R (n + 1) := by simp
    rw [h, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hle : (addOneInv n g).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [hc, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, smul_zero]
  have h6 : (addOneInv n g).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hn]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, h6, hn], h6⟩

theorem aevalEq_monic_and_aevalEq_natDegree_eq [Nontrivial R] (n k : ℕ) (g : R[X]) :
    (aevalEqGtAddOne n k g).Monic ∧ (aevalEqGtAddOne n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [aevalEqGtAddOne, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem coeff_mem2 {m k : ℕ} (g : R[X]) (hk : k < m) : g.coeff k ∈ NSAddLePow.fn111 m g := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [NSAddLePow.fn111, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, hk, rfl⟩)

theorem mem_add_one5 {n : ℕ} {g : R[X]} {s : R}
    (hs : s ∈ NSAddLePow.fn111 n (addOneInv n g)) :
    s ∈ NSAddLePow.fn111 (n + 1) g := by
  simp only [NSAddLePow.fn111, List.mem_append]
  exact Or.inl (Or.inr hs)

theorem mem_add_one {n k : ℕ} {g : R[X]} {s : R} (hk : k ≤ n)
    (hs : s ∈ NSAddLePow.fn111 n (aevalEqGtAddOne n k g)) : s ∈ NSAddLePow.fn111 (n + 1) g := by
  simp only [NSAddLePow.fn111, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩

end Ring

variable {L : Type} [Field L]

theorem coeff_eq_zero_of_coeff_zero [CharZero L] {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hd : P.natDegree = m)
    (h : ∀ s ∈ NSAddLePow.fn111 m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ) :
    PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0 := by
  intro h0
  rcases lt_trichotomy k m with hk | rfl | hk
  · exact h _ (coeff_mem2 P hk) h0
  · rw [← hd, hP.coeff_natDegree] at h0
    simp at h0
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem coeff_one_eq_coeff_zero {s : PowerSeries L} (h : PowerSeries.coeff 0 s = 0 → s = 0) :
    PowerSeries.coeff 1 s = PowerSeries.coeff 0 s * coeffOneDiv s := by
  by_cases h0 : PowerSeries.coeff 0 s = 0
  · simp [h h0]
  · rw [coeffOneDiv]
    field_simp

theorem map_constantCoeff_eval_coeff (p : (PowerSeries L)[X]) (s : PowerSeries L) :
    (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 s) =
        PowerSeries.coeff 0 (p.eval s) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    eval_map, eval₂_at_apply]

theorem derivative_eval_one_eq_sum_mem_range (G : L[X]) (N : ℕ) (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  rw [derivative_eval, sum_over_range' G (fun m => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

theorem sum_mem_le2 (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) (s : Finset ℕ)
    (f : ℕ → L) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, w (f i) ≤ B) : w (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hna _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem factorial_eq_one (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) {m d : ℕ}
    (h8 : m ≤ d)
    (hd : w (d.factorial : L) = 1) : w (m.factorial : L) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h8
  have h1 : ∀ k : ℕ, w (k : L) ≤ 1 := fun k =>
      IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h2 : w (d.factorial : L) = w (m.factorial : L) * w (c : L) := by
    rw [hc, Nat.cast_mul, map_mul]
  refine le_antisymm (h1 _) ?_
  nlinarith [h1 c, w.nonneg (m.factorial : L), w.nonneg (c : L)]

end FieldCharImpFieldPowerImpFieldPower

theorem fieldChar16 : FieldCharImpFieldPowerImpFieldPower := by
  intro hCB h9 x2 x3 x4 L _ _ _ w d n hnd hna x5 hB g hg h6 hS x hx hx0
  have h8 := FieldCharImpFieldPowerImpFieldPower.addOne_monic_and_addOne_natDegree_eq hg h6
  have m2 : MemCoeffZero w n (addOneInv n g) :=
    fun s hs => hS s (FieldCharImpFieldPowerImpFieldPower.mem_add_one5 hs)
  have hunit : ∀ s ∈ NSAddLePow.fn111 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 :=
      fun s hs => (hS s hs).1
  have hlead : g.coeff (n + 1) = 1 := h6 ▸ hg.coeff_natDegree
  have h10 : PowerSeries.coeff 0 x ≠ 0 :=
    h9 L g x hg (FieldCharImpFieldPowerImpFieldPower.coeff_eq_zero_of_coeff_zero hg h6 hunit) hx hx0
  obtain ⟨a, ha, hy, hwy, h11, hc, x6⟩ := x4 L w n g x hg h6 hunit hx
  have h14 : w (coeffOneDiv a) ≤ 1 := by
    by_cases ha0 : a = 0
    · simp [ha0, coeffOneDiv]
    · exact hB _ h8.1 h8.2 m2 a (ha.resolve_left ha0) ha0
  have h15 : PowerSeries.coeff 1 a = PowerSeries.coeff 0 a * coeffOneDiv a := by
    refine FieldCharImpFieldPowerImpFieldPower.coeff_one_eq_coeff_zero fun h0 => ?_
    by_contra ha0
    exact h9 L _ a h8.1 (FieldCharImpFieldPowerImpFieldPower.coeff_eq_zero_of_coeff_zero h8.1 h8.2 fun s hs => (m2 s hs).1)
      (ha.resolve_left ha0) ha0 h0
  obtain ⟨y, rfl⟩ : ∃ y, x = a + y := ⟨x - a, by ring⟩
  simp only [add_sub_cancel_left] at hy hwy h11
  rcases hy with hy0 | hy0
  · rw [hy0, add_zero]
    exact h14
  have hjc : ∀ k ∈ Finset.range (n + 1 + 1), w (coeffOneDiv ((hasseDeriv k g).eval a)) ≤ 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases h16 : k = n + 1
    · subst h16
      have h1 : hasseDeriv (n + 1) g = 1 := by
        ext m
        rw [hasseDeriv_coeff, coeff_one]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [hlead]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [hm.ne']
      rw [h1, eval_one]
      simp [coeffOneDiv]
    have hk' : k ≤ n := by omega
    by_cases h17 : (hasseDeriv k g).eval a = 0
    · rw [h17]
      simp [coeffOneDiv]
    by_cases ha0 : a = 0
    · have h0 : (hasseDeriv k g).eval a = g.coeff k := by
        rw [ha0, ← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
        simp
      rw [h0]
      exact (hS _ (FieldCharImpFieldPowerImpFieldPower.coeff_mem2 g (by omega))).2
    · have h18 := FieldCharImpFieldPowerImpFieldPower.aevalEq_monic_and_aevalEq_natDegree_eq n k g
      exact hB _ h18.1 h18.2 (fun s hs => hS s (FieldCharImpFieldPowerImpFieldPower.mem_add_one hk' hs)) _
        (x6 ha0 k hk') h17
  have hsub : PowerSeries.coeff 0 (a + y) - PowerSeries.coeff 0 a = PowerSeries.coeff 0 y := by
    rw [map_add]
    ring
  have h19 : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 (a + y)) = 0 := by
    rw [FieldCharImpFieldPowerImpFieldPower.map_constantCoeff_eval_coeff, hx, map_zero]
  have h20 : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 (a + y) := by
    intro h
    apply hy0
    rw [map_add] at h
    linear_combination -h
  obtain ⟨h22, h24, h25, h26, h27⟩ := x3 L w (g.map PowerSeries.constantCoeff) _ _ h19 h20
    fun b hb => by rw [hsub]; exact h11 b hb
  rw [hsub] at h22 h24 h26 h27
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 y) * X)
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k =
      G.coeff k := by
    intro k
    rw [h27, hasseDeriv_map, FieldCharImpFieldPowerImpFieldPower.map_constantCoeff_eval_coeff]
  have h28 : G.natDegree ≤ n + 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [← hz, hasseDeriv_eq_zero_of_lt_natDegree g m (by omega), eval_zero, map_zero, zero_mul]
  have hD0 : (derivative G).eval 1 ≠ 0 := by
    rw [h24]
    exact mul_ne_zero hy0 h25
  have hfac : w ((n + 1).factorial : L) = 1 := FieldCharImpFieldPowerImpFieldPower.factorial_eq_one w hna hnd x5
  have h29 : ∀ k, w (G.coeff k) ≤ w ((derivative G).eval 1) := by
    intro k
    have := (hCB L w G (n + 1) k h28 h22 h26).2 hna
    rwa [hfac, inv_one, one_mul] at this
  obtain ⟨-, hT⟩ := x2 L g a y hx hy0 hc
  rw [h6] at hT
  simp only [hz] at hT
  rw [← FieldCharImpFieldPowerImpFieldPower.derivative_eval_one_eq_sum_mem_range G (n + 1) h28] at hT
  have h30 : w (coeffOneDiv y) ≤ 1 := by
    have hpos : 0 < w ((derivative G).eval 1) := w.pos hD0
    have hsum : w ((derivative G).eval 1 * coeffOneDiv y) ≤ w ((derivative G).eval 1) * 1 := by
      rw [eq_neg_of_add_eq_zero_left hT, w.map_neg, mul_one]
      refine FieldCharImpFieldPowerImpFieldPower.sum_mem_le2 w hna _ _ hpos.le fun k hk => ?_
      rw [map_mul]
      calc w (G.coeff k) * w (coeffOneDiv ((hasseDeriv k g).eval a))
          ≤ w ((derivative G).eval 1) * 1 := mul_le_mul (h29 k) (hjc k hk) (w.nonneg _) hpos.le
        _ = w ((derivative G).eval 1) := mul_one _
    rw [map_mul] at hsum
    exact le_of_mul_le_mul_left hsum hpos
  have hy1 : PowerSeries.coeff 1 y = PowerSeries.coeff 0 y * coeffOneDiv y :=
      FieldCharImpFieldPowerImpFieldPower.coeff_one_eq_coeff_zero fun h => absurd h hy0
  have h33 : coeffOneDiv (a + y) =
      (PowerSeries.coeff 0 a * coeffOneDiv a + PowerSeries.coeff 0 y * coeffOneDiv y) / PowerSeries.coeff 0
          (a + y) := by
    rw [coeffOneDiv, map_add, h15, hy1]
  have hxpos : 0 < w (PowerSeries.coeff 0 (a + y)) := w.pos h10
  have hwa : w (PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 (a + y)) := by
    have h := hna (PowerSeries.coeff 0 (a + y)) (-PowerSeries.coeff 0 y)
    have e : PowerSeries.coeff 0 (a + y) + -PowerSeries.coeff 0 y = PowerSeries.coeff 0 a := by
      rw [map_add]
      ring
    rw [e, w.map_neg] at h
    exact h.trans (max_le le_rfl hwy)
  rw [h33, map_div₀, div_le_one hxpos]
  refine (hna _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_mul hwa h14 (w.nonneg _) hxpos.le).trans (mul_one _).le
  · exact (mul_le_mul hwy h30 (w.nonneg _) hxpos.le).trans (mul_one _).le

end ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
