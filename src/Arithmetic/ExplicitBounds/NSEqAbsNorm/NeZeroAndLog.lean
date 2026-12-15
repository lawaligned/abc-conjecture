import Arithmetic.ExplicitBounds.NSEqAbsNorm.RingCharAsIdealTheorem

section

noncomputable section

namespace ExplicitBounds2.NSEqAbsNorm

open NumberField Module

private theorem prod_mem_pow_eq_mem_pow_one {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) (q : ℕ) (hq : ∀ q' : ℕ, q'.Prime → q' ≠ q → w (q' : F) = 1)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k : ℕ → ℕ) :
    w ((∏ p ∈ P, p ^ k p : ℕ) : F) = if q ∈ P then w (q : F) ^ k q else 1 := by
  simp_rw [Nat.cast_prod, map_prod, Nat.cast_pow, map_pow]
  split_ifs with h
  · refine Finset.prod_eq_single_of_mem q h fun p hp h6 => ?_
    rw [hq p (hP p hp) h6, one_pow]
  · refine Finset.prod_eq_one fun p hp => ?_
    rw [hq p (hP p hp) (fun e => h (e ▸ hp)), one_pow]

private theorem sum_mem_log_le (F : Type) [Field F] [NumberField F] (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hd : ∀ p ∈ P, (p : ℤ) ∣ discr F) :
    ∑ p ∈ P, Real.log p ≤ Real.log |(discr F : ℝ)| := by
  have hdvd : (∏ p ∈ P, p) ∣ (discr F).natAbs := Finset.prod_primes_dvd _
    (fun p hp => (hP p hp).prime) fun p hp => Int.natCast_dvd.1 (hd p hp)
  have hle : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ ((discr F).natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero F)) hdvd
  rw [← Real.log_prod fun p hp => by exact_mod_cast (hP p hp).ne_zero, ← Int.cast_abs,
    ← Nat.cast_natAbs, ← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast Finset.prod_pos fun p hp => (hP p hp).pos) hle

theorem ne_zero_and_log (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ)
    (A : ℕ) (hA : 0 < A) (hfin : (Function.support n).Finite)
    (hn : ∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) :
    ∃ (u : ℕ) (S : Finset (FinitePlace F)), u ≠ 0 ∧ Real.log u ≤ 2 * ∑ᶠ w, n w ∧
      (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
      (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
        n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
      ∑ w ∈ S, -Real.log (w (u : F)) ≤
        finrank ℚ F * (2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)|) := by
  obtain ⟨q, hq, hsum⟩ := sum_mem_sub_log F
  classical
  have h6 : (0 : ℝ) < A := by exact_mod_cast hA
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  set T := hfin.toFinset with hT
  have h8 : ∀ w, w ∈ T ↔ n w ≠ 0 := fun w => by simp [hT]
  have h9 : ∀ w : FinitePlace F, (1 : ℝ) < q w := fun w => by exact_mod_cast (hq w).1.one_lt
  have h10 : ∀ w : FinitePlace F,
      Real.log (q w) ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    fun w => Real.log_le_log (by linarith [h9 w]) (by exact_mod_cast (hq w).2.1)
  have hnn : ∀ w, 0 ≤ n w := fun w =>
    (hn w).elim (fun h => h.ge) fun h => (Real.log_pos (h9 w)).le.trans ((h10 w).trans h)
  have h11 : ∀ w ∈ T, Real.log (q w) ≤ n w := fun w hw =>
    (hn w).elim (fun h => absurd h ((h8 w).1 hw)) fun h => (h10 w).trans h
  set Q := T.image q
  have hQp : ∀ p ∈ Q, p.Prime := by
    intro p hp
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hp
    exact (hq w).1
  have h14 : ∀ p ∈ Q, 0 < Real.log p := fun p hp =>
    Real.log_pos (by exact_mod_cast (hQp p hp).one_lt)
  let f3 : ℕ → ℝ := fun p => ∑ w ∈ T with q w = p, n w
  have h15 : ∀ p, 0 ≤ f3 p := fun p => Finset.sum_nonneg fun w _ => hnn w
  have h16 : ∀ w ∈ T, n w ≤ f3 (q w) := fun w hw =>
    Finset.single_le_sum (f := n) (fun w _ => hnn w) (Finset.mem_filter.2 ⟨hw, rfl⟩)
  have x2 : ∑ᶠ w, n w = ∑ p ∈ Q, f3 p := by
    rw [finsum_eq_sum n hfin, ← hT]
    exact (Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem q hw) n).symm
  have h17 : ∀ p ∈ Q, Real.log p ≤ f3 p := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
    exact (h11 w hw).trans (h16 w hw)
  let field129 : ℕ → Prop := fun p => (p : ℤ) ∣ discr F ∨ A * Real.log p < f3 p
  let k : ℕ → ℕ := fun p => if field129 p then ⌊f3 p / (A * Real.log p)⌋₊ + 1 else 1
  have h18 : ∀ p, k p ≠ 0 := fun p => by
    simp only [k]
    split_ifs <;> omega
  have h19 : ∀ p ∈ Q, field129 p → (k p : ℝ) * Real.log p ≤ f3 p / A + Real.log p := by
    intro p hp hc
    have hl := h14 p hp
    have hx : (⌊f3 p / (A * Real.log p)⌋₊ : ℝ) ≤ f3 p / (A * Real.log p) :=
      Nat.floor_le (div_nonneg (h15 p) (mul_pos h6 hl).le)
    simp only [k, ite_eq_left hc]
    push_cast
    calc ((⌊f3 p / (A * Real.log p)⌋₊ : ℝ) + 1) * Real.log p
        ≤ (f3 p / (A * Real.log p) + 1) * Real.log p := by gcongr
      _ = f3 p / A + Real.log p := by field_simp
  have h20 : ∀ p ∈ Q, (k p : ℝ) * Real.log p ≤ 2 * f3 p := by
    intro p hp
    by_cases hc : field129 p
    · linarith [h19 p hp hc, div_le_self (h15 p) hA1, h17 p hp]
    · simp only [k, ite_eq_right hc]
      push_cast
      linarith [h17 p hp, h15 p]
  set x3 := Q.filter field129
  have h22 : ∀ p ∈ x3, p.Prime := fun p hp => hQp p (Finset.mem_filter.1 hp).1
  have h24 := fun w => prod_mem_pow_eq_mem_pow_one (F := F) w (q w) (hq w).2.2.2.1
  refine ⟨∏ p ∈ Q, p ^ k p, T.filter (fun w => field129 (q w)), ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hQp p hp).ne_zero
  · rw [x2, Nat.cast_prod, Finset.mul_sum,
      Real.log_prod fun p hp => by exact_mod_cast pow_ne_zero _ (hQp p hp).ne_zero]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Nat.cast_pow, Real.log_pow]
    exact h20 p hp
  · intro w hw
    obtain ⟨x4, hc⟩ := Finset.mem_filter.1 hw
    rw [h24 w Q hQp k, ite_eq_left (Finset.mem_image_of_mem q x4)]
    have h0 : 0 < w (q w : F) := FinitePlace.pos_iff.2 (by exact_mod_cast (hq w).1.ne_zero)
    have h1 : w (q w : F) < 1 := (hq w).2.2.1.trans_lt (inv_lt_one_of_one_lt₀ (h9 w))
    refine ⟨pow_lt_one₀ h0.le h1 (h18 (q w)), ?_⟩
    have h25 : Real.log (q w) ≤ -Real.log (w (q w : F)) := by
      have := Real.log_le_log h0 (hq w).2.2.1
      rw [Real.log_inv] at this
      linarith
    have hlt : f3 (q w) < A * (k (q w) * Real.log (q w)) := by
      have := Nat.lt_floor_add_one (f3 (q w) / (A * Real.log (q w)))
      rw [div_lt_iff₀ (mul_pos h6 (Real.log_pos (h9 w)))] at this
      simp only [k, ite_eq_left hc]
      push_cast
      linarith
    rw [Real.log_pow, neg_mul_eq_mul_neg]
    calc n w ≤ f3 (q w) := h16 w x4
      _ ≤ A * (k (q w) * Real.log (q w)) := hlt.le
      _ ≤ A * (k (q w) * -Real.log (w (q w : F))) := by gcongr
  · intro w hw
    refine or_iff_not_imp_left.2 fun h0 => ?_
    have x4 : w ∈ T := (h8 w).2 h0
    have hc : ¬ field129 (q w) := fun hc => hw (Finset.mem_filter.2 ⟨x4, hc⟩)
    have hk : k (q w) = 1 := by simp only [k, ite_eq_right hc]
    simp only [field129, not_or, not_lt] at hc
    rw [h24 w Q hQp k, ite_eq_left (Finset.mem_image_of_mem q x4), hk, pow_one]
    exact ⟨(hq w).2.2.2.2 hc.1,
      (h16 w x4).trans (hc.2.trans (mul_le_mul_of_nonneg_left (h10 w) h6.le))⟩
  ·
    have hm0 : (∏ p ∈ x3, p ^ k p) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (h22 p hp).ne_zero
    have heq : ∀ w ∈ T.filter (fun w => field129 (q w)),
        w ((∏ p ∈ Q, p ^ k p : ℕ) : F) = w ((∏ p ∈ x3, p ^ k p : ℕ) : F) := by
      intro w hw
      obtain ⟨x4, hc⟩ := Finset.mem_filter.1 hw
      rw [h24 w Q hQp k, h24 w x3 h22 k, ite_eq_left (Finset.mem_image_of_mem q x4),
        ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem q x4, hc⟩)]
    rw [Finset.sum_congr rfl fun w hw => congrArg (fun x => -Real.log x) (heq w hw)]
    refine (hsum _ _ hm0).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [Nat.cast_prod,
      Real.log_prod fun p hp => by exact_mod_cast pow_ne_zero _ (h22 p hp).ne_zero]
    simp_rw [Nat.cast_pow, Real.log_pow]
    have hdisc := sum_mem_log_le F (x3.filter fun p : ℕ => (p : ℤ) ∣ discr F)
      (fun p hp => h22 p (Finset.mem_filter.1 hp).1) fun p hp => (Finset.mem_filter.1 hp).2
    have h26 : ∑ p ∈ x3 with ¬ ((p : ℕ) : ℤ) ∣ discr F, Real.log p ≤ ∑ p ∈ Q, f3 p / A :=
      calc _ ≤ ∑ p ∈ x3 with ¬ ((p : ℕ) : ℤ) ∣ discr F, f3 p / A := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpc, hnd⟩ := Finset.mem_filter.1 hp
            rw [le_div_iff₀ h6]
            linarith [((Finset.mem_filter.1 hpc).2).resolve_left hnd]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
            fun p _ _ => div_nonneg (h15 p) h6.le
    have h27 : ∑ p ∈ x3, f3 p / A ≤ ∑ p ∈ Q, f3 p / A :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun p _ _ => div_nonneg (h15 p) h6.le
    have h28 : ∑ p ∈ Q, f3 p / A = (∑ᶠ w, n w) / A := by rw [x2, Finset.sum_div]
    calc ∑ p ∈ x3, (k p : ℝ) * Real.log p ≤ ∑ p ∈ x3, (f3 p / A + Real.log p) :=
          Finset.sum_le_sum fun p hp =>
            h19 p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
      _ = ∑ p ∈ x3, f3 p / A + (∑ p ∈ x3 with ((p : ℕ) : ℤ) ∣ discr F, Real.log p +
            ∑ p ∈ x3 with ¬ ((p : ℕ) : ℤ) ∣ discr F, Real.log p) := by
          rw [Finset.sum_add_distrib, Finset.sum_filter_add_sum_filter_not]
      _ ≤ 2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)| := by
          rw [mul_div_assoc]
          linarith

end ExplicitBounds2.NSEqAbsNorm
