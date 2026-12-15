module

public import Arithmetic.CoreLib.CardMulCard.LogSum

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib
namespace CardMulCard
open GlobalSystem LatticeSystem.Sub Matrix
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

theorem sumLog_fromRows_eq_sumLog_add_sumLog (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) : sumLogOne (fromRows g g') = sumLogOne g + sumLogOne g' :=
  Fintype.sum_sum_type _

theorem sumLog_le_card {g : Matrix κ ι ℤ} {n : ℕ} (h : ∀ k, ∃ s : Finset ι, s.card ≤ n ∧ ∀ i, g k i ≠ 0 → i ∈ s) :
    sumLogOne g ≤ Fintype.card κ * Real.log (1 + n) := by
  rw [sumLogOne, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => Real.log_le_log (by positivity) ?_
  obtain ⟨s, hs, mem⟩ := h k
  have : (Finset.univ.filter fun i => g k i ≠ 0).card ≤ n :=
    (Finset.card_le_card fun i hi => mem i (Finset.mem_filter.1 hi).2).trans hs
  exact add_le_add_right (Nat.cast_le.2 this) 1

theorem mul_log_le_mulLog {m : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ 1 + m) : m * Real.log x ≤ mulLogMul m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [mulLogMul]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hx (by linarith)) (by positivity)

theorem mul_log_le_mulLog3 (m : ℕ) : m * Real.log 2 ≤ mulLogMul m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [mulLogMul]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_log_le_mulLog two_pos     (by linarith)

theorem log_supEq_le_log {g : Matrix κ ι ℤ} {q : ℕ} (h : ∀ k i, (g k i).natAbs ≤ q) :
    Real.log (supEqGtOneNatAbs g) ≤ Real.log q := by
  rcases (supEqGtOneNatAbs g).eq_zero_or_pos with h₀ | h₀
  · rw [h₀, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h₀) (Nat.cast_le.2 (Finset.sup_le fun p _ => h p.1 p.2))

variable {A : GlobalSystem} (d : DegreeFn A) {S S' : A.M.Sub ι}

theorem le_dimOf_mul_log [DecidableEq ι] (hS : A.Struct70 S) {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0)
    (hs : s * g = c • 1) {q : ℕ} (hq : ∀ k i, (g k i).natAbs ≤ q) :
    d.fn269 S g ≤ FinSystem.dimOf S * Real.log q + sumLogOne g := by
  have inj : Function.Injective g.mulVec := fun x y h => by
    have := congrArg s.mulVec h
    simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
    exact smul_right_injective _ hc this
  have hs' : ((c : ℚ)⁻¹ • castMat ℚ s) * castMat ℚ g = 1 := by
    rw [Matrix.smul_mul, ← castMat_mul_eq_castMat_mul_castMat2, hs, castMat_smul_eq_smul, castMat_one_matrix_eq_one2, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc),
      one_smul]
  have := d.aux23 g S hS inj
  have := mul_le_mul_of_nonneg_left (log_supEq_le_log hq) (FinSystem.zero_le_dimOf S)
  rw [DegreeFn.fn269, botEq, pullback_bot_sub_eq2 hs', inf_bot_eq, deg_bot_sub_eq_zero]
  linarith

theorem eqInl_le_card_mul {X : A.M.Sub (ι ⊕ κ)} (hX : A.Struct70 X) :
    d.fn269 X (eqInlOne ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2 := by
  have := d.cut X hX
  rw [DegreeFn.fn269, botEq_eqInl_eq_aux_flat, d.oplus _ _ struct_bot_sub2 (struct_pullback_sub _ hX), deg_bot_sub_eq_zero]
  linarith

theorem smul_eqInr_eq_dimOf (hS : A.Struct70 S) {q : ℤ} (hq : q ≠ 0) :
    d.fn269 S (q • eqInrOne κ ι) = FinSystem.dimOf S * Real.log |(q : ℝ)| := by
  classical
  have split : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * eqInrOne κ ι = 1 := by
    ext i j
    simp [mul_apply, eqInrOne, one_apply]
  rw [smul_eq_smul_eq d hS hq, eq441 d split, aux_eqInr_eq_aux, d.oplus _ _ struct_bot_sub2 hS, deg_bot_sub_eq_zero, FinSystem.dimOf_oplus_sub_eq, FinSystem.dimOf_bot_sub_eq]
  ring

theorem le181 (hS : A.Struct70 S) {t : Matrix κ ι ℤ} {q : ℕ} (hq : q ≠ 0) (ht : ∀ k i, (t k i).natAbs ≤ q) :
    d.fn269 S t ≤ FinSystem.dimOf (aux23 t S) * Real.log q + 2 * mulLogMul (Fintype.card ι + Fintype.card κ) := by
  classical
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  let g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1)
  have proj : eqInlOne κ ι * g = t := by
    ext k i
    simp [g, mul_apply, eqInlOne]
  have left : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * g = (q : ℤ) • 1 := by
    rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]
  have norm : ∀ k i, (g k i).natAbs ≤ q := by
    rintro (k | k) i
    · exact ht k i
    · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
      rw [one_apply]
      split_ifs <;> simp
  have h9 : botEq t S ≤ pullback (castMat ℚ g - castMat ℚ ((q : ℤ) • eqInrOne κ ι)) ⊥ := fun x hx => by
    rw [mem_pullback_one_iff_actOn_mem_one, mem_bot_sub_one_iff_eq_zero, actOn_sub_eq_actOn_sub_actOn, sub_eq_zero, castMat_fromRows_eq_fromRows, actOn_fromRows_eq_elim, mem_bot_sub_one_iff_eq_zero.1 (mem_pullback_one_iff_actOn_mem_one.1 hx.2),
      castMat_smul_eq_smul, castMat_smul_eq_smul, smul_eq_smul40, smul_eq_smul40, castMat_one_matrix_eq_one2, actOn_one_matrix_eq2, actOn_castMat_eqInr_eq_elim_eq]
    ext (k | i) <;> simp
  have hmul := mul_add_botEq_mul_eq_add_aux d hS (eqInlOne κ ι) g
  rw [proj, eq_eq8 d h9, smul_eqInr_eq_dimOf d (struct_botEq t hS) hq', Int.cast_natCast, Nat.abs_cast] at hmul
  have h6 := le_dimOf_mul_log d hS hq' left norm
  have h8 := eqInl_le_card_mul d (struct_map_sub (castMat ℚ g) hS)
  have hrows := sumLog_le_card (g := g) fun _ => ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := mul_log_le_mulLog (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := mul_log_le_mulLog3 (Fintype.card (κ ⊕ ι))
  rw [FinSystem.dimOf_eq_dimOf_map (castMat ℚ t) S, add_mul] at h6
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith

theorem aux214 [DecidableEq ι] (hS : A.Struct70 S) (hS' : A.Struct70 S') :
    d.deg S + d.deg S' + A.fn119 (fromCols (1 : Matrix ι ι ℤ) 1) (aux51 S S') - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  have hX := struct_aux2 hS hS'
  let g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 1 0 1
  have split : fromBlocks 1 (-1) 0 1 * g = 1 := by simp [g, fromBlocks_multiply]
  have proj : eqInlOne ι ι * g = fromCols 1 1 := by
    ext k (i | i) <;> simp [g, mul_apply, eqInlOne]
  have cast : castMat ℚ g = fromBlocks 1 1 0 1 := by
    ext (k | k) (i | i) <;> simp [g, one_apply]
  have h9 : aux50 (aux23 g (aux51 S S')) = S ⊔ S' := by
    rw [aux50, ← aux23, ← aux_mul_eq_aux2, proj, aux23, castMat_fromCols_eq_fromCols, castMat_one_matrix_eq_one2, oplus_map_fromCols_eq, LatticeSystem.Sub.map_one_matrix_eq, LatticeSystem.Sub.map_one_matrix_eq]
  have h10 : flat (aux23 g (aux51 S S')) = S ⊓ S' := eq213 fun y => by
    simp only [mem_pullback_one_iff_actOn_mem_one, mem_map_one_iff_exists_mem_one, mem_one_iff_mem_one_and_mem, mem_oplus_one_iff_eq_gt_inl, actOn_castMat_eqInr_eq_elim_eq, cast, actOn_fromBlocks_eq_elim_actOn_eq, actOn_one_matrix_eq2, actOn_zero_eq_zero, zero_add]
    constructor
    · rintro ⟨x, ⟨h, h'⟩, e⟩
      have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 := funext fun i => congrFun e (.inl i)
      obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
      exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
    · rintro ⟨h, h'⟩
      refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
      ext (i | i) <;> simp
  have norm : ∀ k i, (g k i).natAbs ≤ 1 := by
    rintro (k | k) (i | i) <;> by_cases h : k = i <;> simp [g, h]
  have hrows : sumLogOne g ≤ Fintype.card ι * Real.log (1 + (2 : ℕ)) + Fintype.card ι * Real.log (1 + (1 : ℕ)) := by
    refine (sumLog_fromRows_eq_sumLog_add_sumLog (fromCols 1 1) (fromCols 0 1)).trans_le (add_le_add (sumLog_le_card fun k => ?_)
      (sumLog_le_card fun k => ?_))
    · refine ⟨{.inl k, .inr k}, Finset.card_le_two, ?_⟩
      rintro (i | i) <;> simp +contextual [one_apply, eq_comm]
    · refine ⟨{.inr k}, (Finset.card_singleton _).le, ?_⟩
      rintro (i | i) <;> simp +contextual [one_apply, eq_comm]
  have h11 := mul_add_botEq_mul d hX (eqInlOne ι ι) g
  rw [proj, eq_zero82 split, eq_zero82 split] at h11
  have h6 := le_dimOf_mul_log d hX one_ne_zero (split.trans (one_smul _ _).symm) norm
  rw [eq441 d split, d.oplus _ _ hS hS', Nat.cast_one, Real.log_one] at h6
  have h8 := d.cut _ (struct_map_sub (castMat ℚ g) hX)
  rw [h9, h10, Fintype.card_sum] at h8
  have h14 : Real.log (1 + (2 : ℕ)) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have x2 := Real.log_two_lt_d9
  have card : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [Nat.cast_one, one_add_one_eq_two] at hrows
  push_cast at h8
  nlinarith

end CardMulCard
end CoreLib
