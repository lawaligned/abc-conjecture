import Arithmetic.ExplicitBounds.Curves.EvalCoeffLeAdd
import Arithmetic.ExplicitBounds.NSZeroLeOne.NeZeroAndEqMulAndLogMax
import Arithmetic.ExplicitBounds.NSAbsLeMul.CardAlgHomEqFinrank
import Arithmetic.ExplicitBounds.NSZeroLeOne.ZeroLeLogNormAnd

noncomputable section

namespace ExplicitBounds2.Curves

open NumberField Polynomial Module CoreLib Arithmetic2 Arithmetic2.D

def mulAddPowTheoremOne (a N d : ℕ) : ℕ := 100 * (a * N + d + 2) ^ 3

private theorem mul_add_le_mulAdd_and_add_pow (a N d : ℕ) (ha : 1 ≤ a) :
    (2 : ℝ) * (a * N + d + 2) + 3 ≤ mulAddPowTheoremOne a N d ∧
    ((d : ℝ) + 2) ^ 2 + 2 * d + 4 ≤ mulAddPowTheoremOne a N d ∧
    (d : ℝ) + 2 ≤ mulAddPowTheoremOne a N d ∧ (N : ℝ) + 1 ≤ mulAddPowTheoremOne a N d ∧
    (2 : ℝ) ≤ mulAddPowTheoremOne a N d := by
  have hN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left N.cast_nonneg (by exact_mod_cast ha)
  have h9 : (d : ℝ) + 2 ≤ a * N + d + 2 := by linarith [N.cast_nonneg (α := ℝ)]
  have h6 : (N : ℝ) + 1 ≤ a * N + d + 2 := by linarith [d.cast_nonneg (α := ℝ)]
  have hK : (mulAddPowTheoremOne a N d : ℝ) = 100 * ((a : ℝ) * N + d + 2) ^ 3 := by
    simp [mulAddPowTheoremOne]
  rw [hK]
  generalize (a : ℝ) * N + d + 2 = S at h9 h6 ⊢
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have hS : 4 * S ^ 2 ≤ 100 * S ^ 3 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem le_one_mul_add {v h c K Y : ℝ} (hY : 0 ≤ Y) (hc : c ≤ K) (fn94 : v ≤ h + c * Y) :
    v ≤ 1 * (h + K * Y) := by
  nlinarith

private theorem add_mul_add_mul {a N Λ Y S K h : ℝ} (ha : 1 ≤ a) (hY : 1 ≤ Y) (h8 : Λ ≤ Y)
    (h6 : N + a * N ≤ 2 * S) (hS : 0 ≤ S) (hK : 2 * S + 3 ≤ K) :
    N + a * N + Λ + a * (h + 2 * Y) ≤ a * (h + K * Y) := by
  have h9 : 1 ≤ a * Y := one_le_mul_of_one_le_of_one_le ha hY
  nlinarith [mul_le_mul_of_nonneg_left hK (by linarith : 0 ≤ a * Y)]

private theorem sub_mul_zero_sub {R : Type} [CommRing R] [Nontrivial R] (m : R) :
    (MvPolynomial.C m - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
      MvPolynomial (Fin 5) R).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le
    ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
  · simp
  all_goals exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private theorem sub_mul_zero_sub_mul_mvPolynomial_fin {F : Type} [Field F] [NumberField F] (m : 𝓞 F)
    (μ : Fin 5 →₀ ℕ) :
    house (((MvPolynomial.C m - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F) ≤
      house (m : F) + 2 := by
  have h9 : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j :
      MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤ 1 := by
    intro i j
    classical
    rw [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X]
    split_ifs <;> simp [NumberField.house]
  have hC : house ((((MvPolynomial.C m : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤
      house (m : F) := by
    classical
    rw [MvPolynomial.coeff_C]
    split_ifs <;> simp [NumberField.house]
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
  push_cast
  refine (sub_le_add3 _ _).trans ?_
  linarith [sub_le_add3 (((MvPolynomial.C m : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F)
    (((MvPolynomial.X 3 * MvPolynomial.X 0 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F),
    h9 3 0, h9 4 2]

theorem eval₂RenameZeroSubMul_finBool_totalDegree_le :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (finBoolCubeAdd : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s' t' : F) (Λ : ℝ), 0 ≤ Λ → 1 ≤ a → 2 ≤ N →
      MonicNatDegree_eqNatDegree a N finBoolCubeAdd →
      (∀ i m, Real.log (max 1 (house (((finBoolCubeAdd.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      MvPolynomial.eval ![0, 1] (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd))) ≠ 0 →
      MvPolynomial.eval ![1, t'] (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd))) ≠ 0 →
      (mapAlgebraMapAbbrev finBoolCubeAdd).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 →
      (∀ w : InfinitePlace F, w t' ≤ 2) →
      ∃ (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F),
        (∀ i, (eval₂RenameZeroSubMul finBoolCubeAdd m0 i).totalDegree ≤ mulAddOneMulDef a N d ∧
          (∀ m, Real.log (max 1 (house (((eval₂RenameZeroSubMul finBoolCubeAdd m0 i).coeff m : 𝓞 F) : F))) ≤
            mulAddPowTheoremOne a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
          MvPolynomial.eval z (eval₂RenameZeroSubMul finBoolCubeAdd m0 i) = 0) ∧
        Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤
          mulAddPowTheoremOne a N d * (1 + Λ + Real.log |(discr F : ℝ)|) ∧
        (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤
          oneAbbrevFin a l *
            (AbcStatement2.ht t' + mulAddPowTheoremOne a N d * (1 + Λ + Real.log |(discr F : ℝ)|))) ∧
        (d : ℝ) *
            (AbcStatement2.ht t' - mulAddPowTheoremOne a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ≤
          Arithmetic2.logPlus (Algebra.norm ℤ (z 0)) ∧
        Arithmetic2.logPlus (Algebra.norm ℤ (z 0)) ≤
          (d : ℝ) *
            (AbcStatement2.ht t' + mulAddPowTheoremOne a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
        m0 ≠ 0 ∧ z 0 ≠ 0 ∧
        MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)]
          (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd))) ≠ 0 := by
  intro a N d F _ _ hd finBoolCubeAdd s' t' Λ hΛ ha hN hG hc _ h₁ x2 ht
  subst hd
  have h9 : (0 : ℝ) ≤ finrank ℚ F := (finrank ℚ F).cast_nonneg
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h10 : 1 + Real.log |(discr F : ℝ)| ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have h8 : Λ ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have h11 : NSFactPrimeField.oneAddLog4 F ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by
    unfold NSFactPrimeField.oneAddLog4; linarith
  generalize 1 + Λ + Real.log |(discr F : ℝ)| = Y at h10 h8 h11 ⊢
  have hY : 1 ≤ Y := by linarith
  obtain ⟨h14, h15, h16, h17, x3⟩ := mul_add_le_mulAdd_and_add_pow a N (finrank ℚ F) ha
  generalize (mulAddPowTheoremOne a N (finrank ℚ F) : ℝ) = K at h14 h15 h16 h17 x3 ⊢
  have h18 : 2 * Y ≤ K * Y := mul_le_mul_of_nonneg_right x3 (by linarith)
  have h19 : (finrank ℚ F + 2) * Y ≤ K * Y := mul_le_mul_of_nonneg_right h16 (by linarith)
  have hh : 0 ≤ AbcStatement2.ht t' := div_nonneg (Height.zero_le_logHeight₁ t') (Nat.cast_nonneg _)
  have h20 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  obtain ⟨z, x, hx, hzx, h22, h24, -, h25, hm⟩ :=
    NSZeroLeOne.ne_zero_and_eq_mul_and_logMax t'
      (Real.log 2) (Real.log_nonneg one_le_two) (fun w => by rw [Real.exp_log two_pos]; exact ht w)
  generalize AbcStatement2.ht t' = h at hh h22 h24 h25 ⊢
  have hxh : house (x : F) ≤ Real.exp (h + Y) :=
    (le_exp_logMax3 x).trans (Real.exp_le_exp.2 (by linarith))
  have h26 : house (z : F) ≤ Real.exp (h + 2 * Y) :=
    (le_exp_logMax3 z).trans (Real.exp_le_exp.2 (by linarith))
  set I := Ideal.span {z, x}
  have hI : Ideal.absNorm I ≠ 0 := fun h0 =>
    hx <| (Ideal.mem_bot).1 <| Ideal.absNorm_eq_zero_iff.1 h0 ▸ Ideal.subset_span (by simp)
  have hm₀ : house ((Ideal.absNorm I : 𝓞 F) : F) = Ideal.absNorm I := by
    simpa using house_intCast (K := F) (Ideal.absNorm I : ℤ)
  have h27 : house ((Ideal.absNorm I : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * Y) := by
    rw [hm₀, ← Real.exp_log (by positivity : (0 : ℝ) < Ideal.absNorm I)]
    exact Real.exp_le_exp.2 (hm.trans (mul_le_mul_of_nonneg_left h11 h9))
  have hN1 := NSAbsLeMul2.one_le_abs_norm_abs hx
  have h28 : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Real.exp_log (one_pos.trans_le hN1)]
    refine Real.exp_le_exp.2 (le_trans ?_ h25)
    nlinarith [mul_le_mul_of_nonneg_left h20 h9]
  obtain ⟨u₁, powMulAddPowAdd, hrel, hu₂, hu₁⟩ :=
    mul_add_powMul_mul x z _ hx hh h10 hxh h26 h27 h28 (Ideal.absNorm_mem I)
  obtain ⟨y, -, hy0, hyh⟩ := eq_mul_pow_and hG (by omega) hc x2 x z hzx
    (Real.one_le_exp (by linarith)) (hxh.trans (Real.exp_le_exp.2 (by linarith))) h26
  have h29 : a * N ≤ mulAddOneMulDef a N (finrank ℚ F) := by
    have : a * N ≤ addMulPow a N := by
      unfold addMulPow
      nlinarith [Nat.zero_le (mulPowMulAdd a N), Nat.le_mul_of_pos_right (a * N) (by positivity :
        0 < a * N ^ 3)]
    exact this.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h30 : 2 ≤ mulAddOneMulDef a N (finrank ℚ F) := le_trans (by nlinarith) h29
  have h33 : Arithmetic2.logPlus (Algebra.norm ℤ x) = NSZeroLeOne.logNorm x := by
    rw [Arithmetic2.logPlus, NSZeroLeOne.logNorm, max_eq_right hN1]
  have h34 : ∀ i m, house (((finBoolCubeAdd.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := fun i m =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 (hc i m))
  refine ⟨Ideal.absNorm I, ![x, y, z, u₁, powMulAddPowAdd], fun i => ?_, ?_, fun l => ?_, ?_, ?_,
    by exact_mod_cast hI, hx, ?_⟩
  · fin_cases i
    · refine ⟨(eval₂RenameZero_totalDegree_le_mul ha hG).trans h29,
        fun m => ?_, by simpa [eval₂RenameZeroSubMul, eval_eval₂RenameZero_eq_eval₂]⟩
      have hb : house (((eval₂RenameZero finBoolCubeAdd).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
        refine (eval₂RenameZero_coeff_le_add hG (Real.exp_pos Λ).le h34 m).trans ?_
        rw [Real.exp_add]
        gcongr
        linarith [Real.add_one_le_exp (N : ℝ)]
      refine (logMax_le5 _ (by positivity) hb).trans ?_
      linarith [mul_le_mul_of_nonneg_right h17 (by linarith : 0 ≤ Y),
        le_mul_of_one_le_right N.cast_nonneg hY]
    · refine ⟨(sub_mul_zero_sub _).trans (by omega), fun m => ?_, ?_⟩
      · have hb : house (((eval₂RenameZeroSubMul finBoolCubeAdd (Ideal.absNorm I : 𝓞 F) 1).coeff m : 𝓞 F) : F) ≤
            Real.exp (finrank ℚ F * Y + 2) := by
          refine (sub_mul_zero_sub_mul_mvPolynomial_fin _ m).trans ?_
          have h3 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          have h1 : 1 ≤ Real.exp (finrank ℚ F * Y) := Real.one_le_exp (by positivity)
          rw [Real.exp_add]
          linarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ Real.exp (finrank ℚ F * Y))]
        refine (logMax_le5 _ (by positivity) hb).trans ?_
        linarith
      · simp [eval₂RenameZeroSubMul]
        linear_combination -hrel
  · refine (logMax_le5 _ (by positivity) h27).trans ?_
    linarith
  · fin_cases l
    · change NSFactPrimeField.logMaxOne x ≤ 1 * _
      linarith
    · change NSFactPrimeField.logMaxOne y ≤ (a : ℝ) * _
      have hb : house (y : F) ≤ Real.exp (N + a * N + Λ + a * (h + 2 * Y)) := by
        refine hyh.trans ?_
        rw [← Real.exp_nat_mul]
        calc (N : ℝ) * ((a * N + 1) * Real.exp Λ * Real.exp (a * (h + 2 * Y)))
            ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * (h + 2 * Y))) := by
              gcongr
              · linarith [Real.add_one_le_exp (N : ℝ)]
              · exact Real.add_one_le_exp _
          _ = _ := by simp only [← Real.exp_add]; ring_nf
      refine (logMax_le5 _ (by positivity) hb).trans ?_
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
      exact add_mul_add_mul ha' hY h8 (S := (a : ℝ) * N + finrank ℚ F + 2)
        (by nlinarith) (by positivity) h14
    · change NSFactPrimeField.logMaxOne z ≤ 1 * _
      linarith
    · exact le_one_mul_add (by linarith) h15 (logMax_le5 _ (by positivity) hu₁)
    · exact le_one_mul_add (by linarith) (by linarith) (logMax_le5 _ (by positivity) hu₂)
  · change _ ≤ Arithmetic2.logPlus (Algebra.norm ℤ x)
    rw [h33]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) h9) h25
  · change Arithmetic2.logPlus (Algebra.norm ℤ x) ≤ _
    rw [h33]
    exact (NSZeroLeOne.zero_le_logNorm_and x hx).2.trans
      (mul_le_mul_of_nonneg_left (by linarith) h9)
  · simpa [hzx, mul_comm] using eval_mul_derivative_ne (covec_mapAlgebra_finBool hG) (by exact_mod_cast hx) h₁

end ExplicitBounds2.Curves
