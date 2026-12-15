import Arithmetic.ExplicitBounds.NSEq.MaxZeroAdd

section

noncomputable section
namespace ExplicitBounds2.NSEq
open MvPolynomial _root_.NumberField IsDedekindDomain
namespace ImpMonotoneImp

private theorem eq_inv_or_eq {L : Type} [Field L] {a b : L} (h : (a * b) ^ 2 = 1) :
    a = b⁻¹ ∨ a = -b⁻¹ := by
  rcases mul_self_eq_one_iff.1 ((sq (a * b)).symm.trans h) with h | h
  · exact .inl (eq_inv_of_mul_eq_one_left h)
  · exact .inr (neg_eq_iff_eq_neg.1 (eq_inv_of_mul_eq_one_left (by rw [neg_mul, h, neg_neg])))

private theorem divDef_eq_sub_divDef {L : Type} [Field L] [NumberField L] (w : heightOneSpectrumSectionVariable L) (q : ℕ) {a b : L}
    (h : (a * b) ^ 2 = 1) : divDefValuationLe w q a = -divDefValuationLe w q b := by
  have : w.valuation L a = (w.valuation L b)⁻¹ := by
    rcases eq_inv_or_eq h with rfl | rfl <;> simp
  rw [divDefValuationLe, divDefValuationLe, subLogValuation, this, WithZero.log_inv, ← neg_div, subLogValuation,
      subLogValuation]
  push_cast
  rfl

private theorem log_norm_eq_sub {L : Type} [Field L] (τ : L →+* ℂ) {a b : L} (h : (a * b) ^ 2 = 1) :
    Real.log ‖τ a‖ = -Real.log ‖τ b‖ := by
  rcases eq_inv_or_eq h with rfl | rfl <;> simp

private theorem valuation_pow_eq_one {L : Type} [Field L] [NumberField L] (w : heightOneSpectrumSectionVariable L) (y :
    L)
    {N : ℕ} (hN : N ≠ 0) : w.valuation L (y ^ N) = 1 ↔ w.valuation L y = 1 := by
  rw [map_pow]
  exact ⟨fun h => le_antisymm ((pow_le_one_iff hN).1 h.le) ((one_le_pow_iff hN).1 h.ge),
    fun h => by rw [h, one_pow]⟩

theorem card_le_pow {s κ : ℕ} {H : MvPolynomial (Fin s) ℤ} (h : H.totalDegree ≤ κ) :
    H.support.card ≤ (κ + 1) ^ s := by
  have := Finset.card_le_card_of_injOn (s := H.support)
    (t := Fintype.piFinset fun _ : Fin s => Finset.range (κ + 1))
    (fun a => (a : Fin s → ℕ)) (fun a ha => ?_) fun a _ b _ e => DFunLike.coe_injective e
  · simpa using this
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_)
    exact Nat.lt_succ_of_le ((monomial_le_degreeOf i ha).trans
      ((degreeOf_le_totalDegree H i).trans h))

theorem existsMv_mul_add_one {s κ m X : ℕ} {J : ℝ} {t : Fin s → ℚ} (hs : 0 < s)
    (hm : 0 < m) (hX : 2 ≤ X) (tendstoAtTop : J ≤ m * Real.log X) (h : NSEq.ExistsMvPolynomialNeZeroAnd κ m J t) :
    ExistsMvPolynomialFin X (κ * s + 1) t := by
  obtain ⟨H, H0, ⟨hd, hc⟩, x2⟩ := h
  refine ⟨H, H0, ⟨hd.trans ((Nat.le_mul_of_pos_right κ hs).trans (Nat.le_succ _)), ?_⟩, x2⟩
  have coef : ∀ a, (H.coeff a).natAbs ≤ X := fun a => by
    have h₁ : Arithmetic2.logPlus (H.coeff a) ≤ Real.log X :=
      le_of_mul_le_mul_left ((hc a).trans tendstoAtTop) (Nat.cast_pos.2 hm)
    have h₂ := (le_max_right _ _).trans
      ((Real.log_le_log_iff (by positivity) (Nat.cast_pos.2 (by omega : 0 < X))).1 h₁)
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h₂
    exact_mod_cast h₂
  refine (Finset.sum_le_card_nsmul _ _ X fun a _ => coef a).trans ?_
  rw [smul_eq_mul, pow_succ, pow_mul]
  exact Nat.mul_le_mul_right X ((card_le_pow hd).trans
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hX κ)) s))

private theorem mul_mul_add {s b n c : ℕ} {J Y : ℝ} (hs : 0 < s) (h10 : s ≤ b) (hc : c ≤ b)
    (hn : 2 * (n + 2) ≤ b) (hY : J / (n + 2) ≤ Y) (tendstoAtTop : 100 * ((b : ℝ) + 1) ^ 5 ≤ J) :
    J / b ≤ s * Y - 4 * (s + 1) * (c + 1) ^ 2 := by
  have inlAbbrevFinPow : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have h11 : 0 ≤ J := le_trans (by positivity) tendstoAtTop
  have h1 : 2 * (J / b) ≤ J / (n + 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ inlAbbrevFinPow (by positivity)]
    have : (2 * (n + 2) : ℝ) ≤ b := by exact_mod_cast hn
    nlinarith
  have h6 : 0 ≤ Y := le_trans (by positivity) hY
  have h2 : Y ≤ s * Y := le_mul_of_one_le_left h6 (Nat.one_le_cast.2 hs)
  have h3 : 4 * ((s : ℝ) + 1) * (c + 1) ^ 2 ≤ 4 * (b + 1) * (b + 1) ^ 2 := by gcongr
  have h4 : 4 * ((b : ℝ) + 1) * (b + 1) ^ 2 ≤ J / b := by
    rw [le_div_iff₀ inlAbbrevFinPow]
    refine le_trans ?_ tendstoAtTop
    have : (0 : ℝ) ≤ (b + 1) ^ 3 := by positivity
    nlinarith [mul_nonneg this (sq_nonneg (b : ℝ)), mul_nonneg this inlAbbrevFinPow.le]
  linarith

variable {d : ℕ} {G : ℕ → ℕ} {fn35 : ℕ → ℕ → ℕ} {F : Type} [Field F] [NumberField F] {x₀ : F}

private theorem factorRel (hH : FieldNumberFieldStructFinrankEq G) (hS : FieldNumberFieldStruct G) (hW : Pred18 d G fn35)
    (hP : FieldNumberFieldIsGaloisFieldNumberField) (hF : FieldNumberFieldFinImpAlgEquiv) (hd : Module.finrank ℚ F = d) (h0 : x₀ ≠ 0) (h1 : x₀ ≠ 1)
    {X b s r m n : ℕ} (S₀ : Struct43 X b s r (coeff2 d x₀)) (hsr : s + r = d) (hs : 0 < s)
    (hX : 2 ≤ X) (hb : d ≤ b) (hG : b ≤ G b) (hn : 2 * (n + 2) ≤ b)
    (hY : AbcStatement2.ht x₀ / (n + 2) ≤ AbcStatement2.ht x₀ - AbcStatement2.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d)
    (tendstoAtTop : 100 * ((G b : ℝ) + 1) ^ 5 ≤ AbcStatement2.ht x₀) (h10 : Real.log X ≤ AbcStatement2.ht x₀)
    (ht : fn35 (G b) m * Real.log X ≤ AbcStatement2.ht x₀) :
    ExistsMvPolynomialFin X (G b) S₀.fn150 ∨ NSEq.ExistsMvPolynomialNeZeroAnd (G (G b)) m (AbcStatement2.ht x₀)
        S₀.fn150 := by
  refine (hS X b s r d F x₀ S₀ hd hsr h0 h1 hX hb hs).imp_right ?_
  rintro ⟨L, _, _, _, σ, ζ, ϑ, g, A, S, 𝓜, x2, hat, hgen, x3, hfr⟩
  obtain ⟨w, H, τ, OmegaImpIndep, hq, hi, -, hsum⟩ := hP L F σ x₀ ζ g A hd hgen x3
  choose β π hβ hph using fun q => hfr (H q) (hq q).2.1
  obtain ⟨βi, -, -, x4⟩ := hfr OmegaImpIndep hi
  refine hW s S 𝓜 X (G b) m _ _ L ϑ w β τ βi hs (by omega) (hb.trans hG) hX x2 ht hat
    (hH X b s r d F x₀ S₀ hd hX hb h10) (fun q => ⟨(hq q).1, fun hlt i h hh => ?_⟩) ?_
  · obtain ⟨γ, ρ, hγ, hact, h11⟩ := (hq q).2.2.2.2 (hat.card.trans_lt hlt)
    rw [hβ]
    have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H q (π q i)).value2 ζ fun i => σ i x₀) :=
      hF L ζ _ γ _ hgen.prim ((hq q).2.2.1 _) (by rwa [h11])
    exact (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
  · have eps : ∀ q, 𝓜.valuationValue2Eq Empty.elim S₀.fn150 ϑ (w q) (β q) =
        classicalValuationEqOneZero ζ (fun i => σ i x₀) (w q) (H q) := fun q => by
      rw [MvPolynomialFinPolynomial.valuationValue2Eq, classicalValuationEqOneZero]
      refine if_congr ?_ rfl rfl
      simp only [hβ, PermFinCoord.value2, valuation_pow_eq_one _ _ d.factorial_ne_zero]
      exact (π q).forall_congr_right
        (q := fun a => (w q).valuation L ((H q a).eqEq16 ζ fun i => σ i x₀) = 1)
    simp only [fun q => divDef_eq_sub_divDef (w q) (q : Nat.Primes) (hph q), eps, log_norm_eq_sub τ x4,
      sub_neg_eq_add]
    exact (mul_mul_add hs (by omega) hat.card (hn.trans hG) hY tendstoAtTop).trans hsum

theorem aux284 {J : ℝ} {Q X : ℕ} (hQ : 0 < Q) (hX : 2 ≤ X)
    (h : 4 * Q * Real.log X ≤ J) :
    ∃ X' : ℕ, X ≤ X' ∧ Q * Real.log X' ≤ J ∧ J ≤ (2 * Q : ℕ) * Real.log X' := by
  have h8 : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  have h10 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have field51 : Real.log 2 ≤ Real.log X := Real.log_le_log two_pos h10
  have relAlgDef : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hy : 4 * Real.log X ≤ J / Q := (le_div_iff₀ h8).2 (by linarith)
  have h9 : X ≤ ⌊Real.exp (J / Q)⌋₊ :=
    Nat.le_floor ((Real.log_le_iff_le_exp (by linarith)).1 (by linarith))
  have h11 : (2 : ℝ) ≤ ⌊Real.exp (J / Q)⌋₊ := h10.trans (Nat.cast_le.2 h9)
  refine ⟨_, h9, ?_, ?_⟩
  · rw [← le_div_iff₀' h8, Real.log_le_iff_le_exp (by linarith)]
    exact Nat.floor_le (Real.exp_pos _).le
  · have h₁ : J / Q ≤ Real.log 2 + Real.log ⌊Real.exp (J / Q)⌋₊ := by
      rw [← Real.log_mul two_ne_zero (by linarith), Real.le_log_iff_exp_le (by linarith)]
      linarith [Nat.lt_floor_add_one (Real.exp (J / Q))]
    have h₂ : J / Q ≤ 2 * Real.log ⌊Real.exp (J / Q)⌋₊ := by linarith
    rw [div_le_iff₀ h8] at h₂
    push_cast
    linarith

def fn7 (b : ℕ) (a : Fin d → ℚ) : Struct43 2 b d 0 a where
  left := (1 : Matrix (Fin d) (Fin d) ℤ).submatrix (Equiv.sumEmpty (Fin d) (Fin 0)) (Equiv.refl _)
  right := (1 : Matrix (Fin d) (Fin d) ℤ).submatrix (Equiv.refl _) (Equiv.sumEmpty (Fin d) (Fin 0))
  inv := by
    have one : ∀ i j : Fin d, ((1 : Matrix (Fin d) (Fin d) ℤ) i j).natAbs ≤ 2 ^ b := fun i j => by
      rw [Matrix.one_apply]
      split_ifs
      · exact Nat.one_le_two_pow
      · exact Nat.zero_le _
    exact ⟨by rw [Matrix.submatrix_mul_equiv, mul_one, Matrix.submatrix_one_equiv],
      by rw [Matrix.submatrix_mul_equiv, mul_one, Matrix.submatrix_one_equiv],
      fun _ _ => one _ _, fun _ _ => one _ _⟩
  scale := 1
  scaleNeZero := ⟨one_ne_zero, Nat.one_le_two_pow⟩
  eqn := Fin.elim0
  eqnMonicAnd := fun i => i.elim0

end ImpMonotoneImp
open ImpMonotoneImp

theorem impMonotone : ImpMonotoneImp := by
  intro d G fn35 _ hG hD eqGt5 hH hS hW hP hF hM n F _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have sq : ∀ b, b * b + b + 1 ≤ G b := fun b =>
    le_trans (by nlinarith [Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num : 2 ≤ 5)]) (hG b)
  have up : ∀ b, b < G b := fun b => by have := sq b; omega
  have pos : ∀ s b, 0 < absZeroEq21 G fn35 s b := by
    rintro (_ | s) b
    · exact (Nat.zero_le _).trans_lt (up b)
    · have := up (G b)
      rw [absZeroEq21]
      omega
  have h6 : 0 ≤ AbcStatement2.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d :=
    add_nonneg (Arithmetic2.zero_le_logarithmicRadical x₀) (div_nonneg
      (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg d))
  have C0 : (0 : ℝ) ≤ addMulAddDefEq G fn35 d n := Nat.cast_nonneg _
  have hC : (addMulAddDefEq G fn35 d n : ℝ) ≤ AbcStatement2.ht x₀ := by
    have : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (AbcStatement2.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d) := by
      positivity
    linarith
  have hY : AbcStatement2.ht x₀ / (n + 2) ≤
      AbcStatement2.ht x₀ - AbcStatement2.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : (n + 2) / (n + 1) * (AbcStatement2.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d) ≤
        AbcStatement2.ht x₀ := by rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ (by positivity)]
    linarith
  have eq_zero_and_pderivEq : ∀ s r b X : ℕ, s + r = d → d + 2 * n + 5 ≤ b → 2 ≤ X →
      Struct43 X b s r (coeff2 d x₀) →
      absZeroEq21 G fn35 s b * Real.log X ≤ AbcStatement2.ht x₀ → False := by
    intro s
    induction s with
    | zero =>
      intro r b X hr hb hX S tendstoAtTop
      obtain rfl : r = d := by omega
      exact (eqGt5 X b r F x₀ hd hX (by omega) S).not_ge tendstoAtTop
    | succ s ih =>
      intro r b X hr hb hX S tendstoAtTop
      have h10 : G^[4] b = G (G (G (G b))) := rfl
      rw [absZeroEq21, h10] at tendstoAtTop
      have h8 := pos s (G (G (G (G b))))
      generalize hQ : absZeroEq21 G fn35 s (G (G (G (G b)))) = Q at tendstoAtTop h8
      push_cast at tendstoAtTop
      have field51 : 1 / 2 ≤ Real.log X :=
        le_trans (by linarith [Real.log_two_gt_d9])
          (Real.log_le_log two_pos (by exact_mod_cast hX))
      have relAlgDef : 0 ≤ Real.log X := by linarith
      have t1 : 0 ≤ fn35 (G b) (2 * Q) * Real.log X := by positivity
      have t2 : Real.log X ≤ Q * Real.log X := le_mul_of_one_le_left relAlgDef (Nat.one_le_cast.2 h8)
      have h11 : (G (G b) : ℝ) * (1 / 2) ≤ G (G b) * Real.log X :=
        mul_le_mul_of_nonneg_left field51 (Nat.cast_nonneg _)
      have h14 : 100 * ((G b : ℝ) + 1) ^ 5 ≤ G (G b) := by exact_mod_cast hG (G b)
      have h15 : (0 : ℝ) ≤ G (G b) := Nat.cast_nonneg _
      obtain ⟨X', h9, hX1, hX2⟩ := aux284 (J := AbcStatement2.ht x₀) h8 hX (by linarith)
      have u1 := up b
      have x2 := up (G b)
      have x3 := up (G (G b))
      have u4 := up (G (G (G b)))
      have hrel : ExistsMvPolynomialFin X' (G (G (G b))) S.fn150 := by
        rcases factorRel (m := 2 * Q) hH hS hW hP hF hd h0 h1 S hr s.succ_pos hX (by omega) u1.le
          (by omega) hY (by linarith) (by linarith) (by linarith) with h | h
        · exact hM.2 _ _ _ _ _ _ hX h9 (by omega) h
        · refine hM.2 _ _ _ _ _ _ (hX.trans h9) le_rfl ?_
            (existsMv_mul_add_one s.succ_pos (by omega) (hX.trans h9) hX2 h)
          have := Nat.mul_le_mul_left (G (G b)) (by omega : s + 1 ≤ G (G b))
          have := sq (G (G b))
          omega
      obtain ⟨S', hS'⟩ := hM.1 X X' b (G (G (G b))) _ _ _ _ S hX h9 (by omega)
      obtain ⟨S''⟩ := hD X' _ s r d _ S' hr (hX.trans h9) (by omega) (hS' ▸ hrel)
      exact ih (r + 1) _ X' (by omega) (by omega) (hX.trans h9) S'' (hQ ▸ hX1)
  refine eq_zero_and_pderivEq d 0 _ 2 rfl le_rfl le_rfl (fn7 _ _) (le_trans (mul_le_of_le_one_right C0 ?_) hC)
  push_cast
  linarith [Real.log_two_lt_d9]

end ExplicitBounds2.NSEq
