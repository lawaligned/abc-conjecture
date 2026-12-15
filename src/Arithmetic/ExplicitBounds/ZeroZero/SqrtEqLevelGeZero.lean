import Arithmetic.ExplicitBounds.ZeroZero.CardDepBoolDepLePowAndCard

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib CoreLib.NSAbsFinEq MetricCone Arithmetic2
open Arithmetic2.G (Struct4 bool)

section Sec42
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
private theorem aux120 {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    |eqMin σ n κ x y| ≤ if x.1 = y.1 then (n : ℝ) * κ else 0 := by
  have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
    exact_mod_cast (min_le_left _ _).trans_lt x.2.isLt
  unfold eqMin
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by simpa using hm) hκ
  · simp

private theorem sumMul_le_mul_sum_abs_pow (S : FinsetPrimesMem d n) (v : σ × Fin n → ℝ) :
    NSEqGtExists.sumMulEqMin S v v ≤ n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
  calc NSEqGtExists.sumMulEqMin S v v = ∑ x, ∑ y, v x * eqMin σ n S.κ x y * v y := rfl
    _ ≤ ∑ x, ∑ y, (if x.1 = y.1 then |v x| * (n * S.κ) * |v y| else 0) := by
        gcongr with x _ y _
        calc v x * eqMin σ n S.κ x y * v y ≤ |v x| * |eqMin σ n S.κ x y| * |v y| := by
              rw [← abs_mul, ← abs_mul]; exact le_abs_self _
          _ ≤ |v x| * (if x.1 = y.1 then (n : ℝ) * S.κ else 0) * |v y| := by
              gcongr; exact aux120 S.zeroLe5 x y
          _ = _ := by split_ifs <;> simp
    _ = ∑ α, ∑ j, ∑ k, |v (α, j)| * (n * S.κ) * |v (α, k)| := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp
    _ = n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
        simp_rw [Finset.mul_sum, sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

private theorem sqrtEq_le (S : FinsetPrimesMem d n) (a b : σ × Fin n → ℝ≥0) (B : σ → ℝ) {c : ℝ}
    (hB : ∀ α, ∑ j, |(a (α, j) : ℝ) - b (α, j)| ≤ B α) (hc : 0 ≤ c)
    (h : n * S.κ * ∑ α, B α ^ 2 ≤ c ^ 2) : NSEqGtExists.sqrtEqGt S a b ≤ c := by
  have hsq : ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ≤ ∑ α, B α ^ 2 := by
    gcongr with α; exact hB α
  have hnk : 0 ≤ (n : ℝ) * S.κ := mul_nonneg n.cast_nonneg S.zeroLe5
  rw [NSEqGtExists.sqrtEqGt, ← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt ((sumMul_le_mul_sum_abs_pow S _).trans ((mul_le_mul_of_nonneg_left hsq hnk).trans h))

end Sec42

section Weights
variable {n : ℕ}

private theorem sum_fin_eq_zero {c : ℝ} (hc : 0 ≤ c) (o : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = o then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  exact mul_le_of_le_one_left hc (by exact_mod_cast h1)

private theorem sum_le_add {c : ℝ} (hc : 0 ≤ c) (o : ℕ) (f : Fin n → ℝ)
    (hf : ∀ j, f j ≤ (if (j : ℕ) = o then c else 0) + 1) : ∑ j, f j ≤ c + n := by
  calc ∑ j, f j ≤ ∑ j : Fin n, ((if (j : ℕ) = o then c else 0) + 1) := by gcongr with j; exact hf j
    _ = (∑ j : Fin n, if (j : ℕ) = o then c else 0) + n := by rw [Finset.sum_add_distrib]; simp
    _ ≤ c + n := by gcongr; exact sum_fin_eq_zero hc o

private theorem eqLt_le_eq_zero_add_one (o i : ℕ) (j : Fin n) :
    (eqLtOneZeroSection o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold eqLtOneZeroSection
  split_ifs <;> simp

private theorem sum_fin_eqLt_le_add (o i : ℕ) : ∑ j : Fin n, (eqLtOneZeroSection o i j : ℝ) ≤ i + n :=
  sum_le_add i.cast_nonneg o _ (eqLt_le_eq_zero_add_one o i)

end Weights

variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelDefImp d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem sum_bool_zero_pow {β : Type} [Fintype β] (M : ℝ) :
    ∑ x : β × Bool, (if x.2 then M else 0) ^ 2 = Fintype.card β * M ^ 2 := by
  simp [Fintype.sum_prod_type]

private theorem pow_add_one_le_div_mul_pow (h : K.LeZeroLt) :
    (K.Q : ℝ) ^ 13 + K.Q + 1 ≤ 11 / 10 * (K.Q : ℝ) ^ 13 := by
  have h1 := h.mul_pow_le_pow2 (i := 1) (j := 13) (by norm_num)
  rw [pow_one] at h1
  linarith [h.one_le21]

omit [Fintype ι] [DecidableEq ι] in
private theorem dep_le_eq_one {s t : Struct4 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) (β : Struct4 dep)
    (b : Bool) (j : Fin n) :
    (G.wt dep s t ((β, b), j) : ℝ) ≤ if (j : ℕ) = G.Struct4.eq40 β then 1 else 0 := by
  unfold G.wt
  split_ifs <;> simp [(hst β).1, (hst β).2]

theorem sqrtEq_level_absInl_dep (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) :
    NSEqGtExists.sqrtEqGt K.level (absInlEqGtDep K dep τ) (absInlEqGtOneAdd K dep τ) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.lamDefEq := by
  have hc : (Fintype.card (Struct4 dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.cardStructDep
  refine sqrtEq_le K.level _ _
    (Sum.elim (fun _ => 0) fun x : bool dep => if x.2 then 0 else (n : ℝ)) ?_
    (by have := h.zero_lt_lamDef; positivity) ?_
  · rintro (x | ⟨β, _ | _⟩)
    · simp [absInlEqGtDep, absInlEqGtOneAdd]
    · calc ∑ j, |(absInlEqGtDep K dep τ (.inr (β, false), j) : ℝ) -
              absInlEqGtOneAdd K dep τ (.inr (β, false), j)|
            ≤ ∑ j : Fin n, (1 : ℝ) := by
              gcongr with j
              simpa [absInlEqGtDep, absInlEqGtOneAdd] using eqLt_le_eq_zero_add_one (n := n) (G.Struct4.eq40 β) 0 j
        _ = _ := by simp
    · simp [absInlEqGtDep, absInlEqGtOneAdd]
  · have hsum : ∑ α : DepBoolDep K dep,
        (Sum.elim (fun _ => (0 : ℝ)) (fun x : bool dep => if x.2 then 0 else (n : ℝ)) α) ^ 2 =
        Fintype.card (Struct4 dep) * (n : ℝ) ^ 2 := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [hsum]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lamDefEq ^ 2 := by positivity
    calc n * K.level.κ * (Fintype.card (Struct4 dep) * (n : ℝ) ^ 2)
        ≤ (2 / 5 * K.Q * K.lamDefEq ^ 2) * (K.Q * (K.Q : ℝ) ^ 2) := by
          refine mul_le_mul h.mul_le_div_mul_lamDef_pow ?_ (by positivity) (by positivity)
          have := h.le191
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lamDefEq) ^ 2 := by nlinarith [h4]

theorem divPow_mul_sqrtEq_level (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) :
    K.divPowDef * NSEqGtExists.sqrtEqGt K.level (absInlEqGtDep K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 *
        K.lamDefEq * K.J / 2 := by
  have hc : (Fintype.card (Struct4 dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.cardStructDep
  have hM := pow_add_one_le_div_mul_pow h
  have h6 : (K.Q : ℝ) ^ 13 + 1 ≤ 2 * (K.Q : ℝ) ^ 13 := by linarith [h.one_le_pow2 13]
  have hgd : NSEqGtExists.sqrtEqGt K.level (absInlEqGtDep K dep τ) 0 ≤ (K.Q : ℝ) ^ 21 * K.lamDefEq
      / 2 := by
    refine sqrtEq_le K.level _ _
      (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) fun _ => 0) ?_
      (by have := h.zero_lt_lamDef; positivity) ?_
    · rintro (⟨β, i⟩ | x)
      · have hi : ((i : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
        calc ∑ j, |(absInlEqGtDep K dep τ (.inl (β, i), j) : ℝ) - (0 : ℝ≥0)|
              ≤ ∑ j : Fin n, (eqLtOneZeroSection (G.Struct4.eq40 β) ((i : ℕ) + 1) j : ℝ) := by
                gcongr with j
                rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq]
                simp only [absInlEqGtDep, oneAddOneLeMulPow]
                split_ifs <;> simp
          _ ≤ (((i : ℕ) + 1 : ℕ) : ℝ) + n := sum_fin_eqLt_le_add _ _
          _ ≤ _ := by simp only [Sum.elim_inl]; push_cast; linarith [h.le191]
      · simp [absInlEqGtDep]
    · have hsum : ∑ α : DepBoolDep K dep,
          (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) (fun _ : bool dep => (0 : ℝ)) α) ^ 2 =
          Fintype.card (Struct4 dep) * ((K.Q : ℝ) ^ 13 + 1) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 := by
        simp [Fintype.sum_sum_type, Fintype.card_prod]
      rw [hsum]
      have h8 : 0 ≤ (K.Q : ℝ) ^ 41 * K.lamDefEq ^ 2 := by positivity
      calc n * K.level.κ * (Fintype.card (Struct4 dep) * ((K.Q : ℝ) ^ 13 + 1) *
            ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
          ≤ (2 / 5 * K.Q * K.lamDefEq ^ 2) *
              (K.Q * (2 * (K.Q : ℝ) ^ 13) * (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2) := by
            refine mul_le_mul h.mul_le_div_mul_lamDef_pow ?_ (by positivity) (by positivity)
            gcongr
        _ ≤ ((K.Q : ℝ) ^ 21 * K.lamDefEq / 2) ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 h.le197) h8]
  calc K.divPowDef * NSEqGtExists.sqrtEqGt K.level (absInlEqGtDep K dep τ) 0
      ≤ K.divPowDef * ((K.Q : ℝ) ^ 21 * K.lamDefEq / 2) := by
        gcongr; exact h.zero_lt_divPow.le
    _ = (K.Q : ℝ) ^ 13 * K.divPowDef * ((K.Q : ℝ) ^ 8 * K.lamDefEq / 2) := by ring
    _ = _ := by rw [h.pow_mul_divPow_eq]; ring

theorem sqrtEq_level_absTrue_dep (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (ω : ι → ℝ≥0) :
    NSEqGtExists.sqrtEqGt K.level (absTrueEq K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 *
        K.lamDefEq := by
  have hc : (Fintype.card (Struct4 dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.cardStructDep
  have hM := pow_add_one_le_div_mul_pow h
  refine sqrtEq_le K.level _ _ (fun x : bool dep => if x.2 then (K.Q : ℝ) ^ 13 + K.Q + 1 else 0)
    ?_ (by have := h.zero_lt_lamDef; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [absTrueEq]
    · have hr : (mulPowAdd K τ (G.Struct4.eq38 β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by
        exact_mod_cast (one_le_mulPow_and hs (G.Struct4.eq38 β)).2.1
      calc ∑ j, |(absTrueEq K dep τ ω ((β, true), j) : ℝ) - (0 : ℝ≥0)|
            ≤ ∑ j : Fin n, (eqLtOneZeroSection (G.Struct4.eq40 β) (mulPowAdd K τ (G.Struct4.eq38 β)) j : ℝ) := by
              gcongr with j
              rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq]
              simp only [absTrueEq]
              split_ifs <;> simp
        _ ≤ (mulPowAdd K τ (G.Struct4.eq38 β) : ℝ) + n := sum_fin_eqLt_le_add _ _
        _ ≤ _ := by simp only [↓reduceIte]; linarith [h.le191]
  · rw [sum_bool_zero_pow]
    have h6 : 0 ≤ (K.Q : ℝ) ^ 28 * K.lamDefEq ^ 2 := by positivity
    calc n * K.level.κ * (Fintype.card (Struct4 dep) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
        ≤ (2 / 5 * K.Q * K.lamDefEq ^ 2) * (K.Q * (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2) := by
          refine mul_le_mul h.mul_le_div_mul_lamDef_pow ?_ (by positivity) (by positivity)
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 14 * K.lamDefEq) ^ 2 := by nlinarith [h6]

theorem sqrtEq_level_absTrue_dep_pow_ge_zero (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (ω : ι → ℝ≥0)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0) :
    NSEqGtExists.sqrtEqGt K.level (absTrueEq K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0
        fun β => ω (G.Struct4.eq38 β)) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.lamDefEq := by
  have hc : (Fintype.card (Struct4 dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.cardStructDep
  refine sqrtEq_le K.level _ _ (fun x : bool dep => if x.2 then 2 + (n : ℝ) else 0) ?_
    (by have := h.zero_lt_lamDef; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [absTrueEq, G.wt]
    · refine sum_le_add (by norm_num) (G.Struct4.eq40 β) _ fun j => ?_
      simp only [absTrueEq, G.wt, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
      by_cases hτ : ω (G.Struct4.eq38 β) = τ (G.Struct4.eq38 β)
      · obtain ⟨-, -, h1, h2⟩ := one_le_mulPow_and hs (G.Struct4.eq38 β)
        by_cases hj : (j : ℕ) = G.Struct4.eq40 β
        · simp only [hτ, hj, eqLtOneZeroSection, ↓reduceIte]
          push_cast
          rw [abs_le]
          constructor <;> linarith
        · simp only [hτ, hj, eqLtOneZeroSection, ↓reduceIte, mul_zero]
          split_ifs <;> simp
      · simp only [hτ, ↓reduceIte]
        rw [(hω _).resolve_left hτ]
        split_ifs <;> norm_num
  · rw [sum_bool_zero_pow]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lamDefEq ^ 2 := by positivity
    have hn2 : 2 + (n : ℝ) ≤ 11 / 10 * K.Q := by linarith [h.le191, h.le197]
    calc n * K.level.κ * (Fintype.card (Struct4 dep) * (2 + (n : ℝ)) ^ 2)
        ≤ (2 / 5 * K.Q * K.lamDefEq ^ 2) * (K.Q * (11 / 10 * (K.Q : ℝ)) ^ 2) := by
          refine mul_le_mul h.mul_le_div_mul_lamDef_pow ?_ (by positivity) (by positivity)
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lamDefEq) ^ 2 := by nlinarith [h4]

theorem sqrtEq_level_ge_zero (h : K.LeZeroLt) (hs : ZeroLtDep K dep τ) (N : ℕ) (s t : Struct4 dep → ℝ≥0)
    (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    NSEqGtExists.sqrtEqGt K.level ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lamDefEq)
        ∧
      ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := by
  have hc : (Fintype.card (Struct4 dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.cardStructDep
  have hcard : ∑ _x : bool dep, (1 : ℝ) = 2 * Fintype.card (Struct4 dep) := by
    simp [Fintype.card_prod]
    ring
  constructor
  · refine sqrtEq_le K.level _ _ (fun _ : bool dep => (N : ℝ)) ?_
      (by have := h.zero_lt_lamDef; positivity) ?_
    · rintro ⟨β, b⟩
      calc ∑ j, |(((N : ℝ≥0) • G.wt dep s t) ((β, b), j) : ℝ) - (0 : ℝ≥0)|
            ≤ ∑ j : Fin n, (N : ℝ) * (if (j : ℕ) = G.Struct4.eq40 β then 1 else 0) := by
              gcongr with j
              rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq, Pi.smul_apply, smul_eq_mul,
                NNReal.coe_mul, NNReal.coe_natCast]
              gcongr
              exact dep_le_eq_one hst β b j
        _ ≤ N := by simpa using sum_fin_eq_zero (n := n) N.cast_nonneg (G.Struct4.eq40 β)
    · have hsum : ∑ _x : bool dep, (N : ℝ) ^ 2 = 2 * Fintype.card (Struct4 dep) * (N : ℝ) ^ 2 := by
        rw [← hcard, Finset.sum_mul, one_mul]
      rw [hsum]
      have h2 : 0 ≤ (N : ℝ) ^ 2 * (K.Q : ℝ) ^ 2 * K.lamDefEq ^ 2 := by positivity
      calc n * K.level.κ * (2 * Fintype.card (Struct4 dep) * (N : ℝ) ^ 2)
          ≤ (2 / 5 * K.Q * K.lamDefEq ^ 2) * (2 * K.Q * (N : ℝ) ^ 2) := by
            refine mul_le_mul h.mul_le_div_mul_lamDef_pow ?_ (by positivity) (by positivity)
            gcongr
        _ ≤ ((N : ℝ) * (9 / 10 * K.Q * K.lamDefEq)) ^ 2 := by nlinarith [h2]
  · calc ∑ x, (G.wt (n := n) dep s t x : ℝ)
          = ∑ α : bool dep, ∑ j : Fin n, (G.wt dep s t (α, j) : ℝ) := Fintype.sum_prod_type _
      _ ≤ ∑ _α : bool dep, (1 : ℝ) := by
          gcongr with α
          exact (Finset.sum_le_sum fun j _ => dep_le_eq_one hst α.1 α.2 j).trans
            (sum_fin_eq_zero zero_le_one _)
      _ = 2 * Fintype.card (Struct4 dep) := hcard
      _ ≤ 2 * K.Q := by linarith

end ExplicitBounds2.ZeroZero2
