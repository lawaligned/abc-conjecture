import Arithmetic.ExplicitBounds.Curves.FilterEqGtAdd

noncomputable section

namespace ExplicitBounds2.Curves

open NumberField Polynomial Module CoreLib Arithmetic2 Arithmetic2.D CoreLib.JetTheory.Jet
open CoreLib.ModP (Fbar)

section
variable {F : Type} [Field F] [NumberField F]

def addMulSubOneDef (a N d : ℕ) : ℕ := d + N * (a * (N - 1))

def mulAddMulAddMulAdd (a N d : ℕ) : ℕ := (a * N + 2) * (addMulSubOneDef a N d + d + 2)

def mulOneAddOneAdd (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cr a N d * (1 + N + mulAddMulAddMulAdd a N d) + 1 + addMulSubOneDef a N d + mulAddMulAddMulAdd a N d

private theorem add_one_add_mul {a N d n c j : ℕ} (hn : n ≤ a * N) (hc : 1 + n + c ≤ a * N + 2)
    (hj : j ≤ addMulSubOneDef a N d) {X : ℝ} (hX : 1 ≤ X) :
    (n : ℝ) + (1 + n + c) * (d * X) + n * j ≤ mulAddMulAddMulAdd a N d * X := by
  have key : n + (1 + n + c) * d + n * addMulSubOneDef a N d ≤ mulAddMulAddMulAdd a N d := by
    have h1 := Nat.mul_le_mul_right d hc
    have h2 := Nat.mul_le_mul_right (addMulSubOneDef a N d) hn
    unfold mulAddMulAddMulAdd
    nlinarith
  have h6 : (n : ℝ) + (1 + n + c) * d + n * addMulSubOneDef a N d ≤ mulAddMulAddMulAdd a N d := by
    exact_mod_cast key
  have hj' : (j : ℝ) ≤ addMulSubOneDef a N d := by exact_mod_cast hj
  have h8 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : (n : ℝ) ≤ n * X := le_mul_of_one_le_right h8 hX
  have e2 : (n : ℝ) * j ≤ n * addMulSubOneDef a N d * X :=
    (mul_le_mul_of_nonneg_left hj' h8).trans (le_mul_of_one_le_right (by positivity) hX)
  calc (n : ℝ) + (1 + n + c) * (d * X) + n * j
      ≤ (n + (1 + n + c) * d + n * addMulSubOneDef a N d) * X := by nlinarith
    _ ≤ mulAddMulAddMulAdd a N d * X := mul_le_mul_of_nonneg_right h6 (by linarith)

private theorem log_max_one_derivative_finBool_coeff_le {a N : ℕ}
    {finBoolCubeAdd : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MonicNatDegree_eqNatDegree a N finBoolCubeAdd) {L : ℝ} (hL : 0 ≤ L)
    (h6 : ∀ i e, Real.log (max 1 (house (((finBoolCubeAdd.coeff i).coeff e : 𝓞 F) : F))) ≤ L) (i e) :
    Real.log (max 1 (house ((((derivative finBoolCubeAdd).coeff i).coeff e : 𝓞 F) : F))) ≤ N + L := by
  rw [derivative_coeff_eq_add, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · refine log_max_one_le2 (by positivity) ?_
    have e1 : ((((i : 𝓞 F) + 1) * (finBoolCubeAdd.coeff (i + 1)).coeff e : 𝓞 F) : F) =
        ((i + 1 : ℕ) : F) * (((finBoolCubeAdd.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
      push_cast
      ring
    rw [e1, Real.exp_add]
    refine (house_mul_le _ _).trans (mul_le_mul ?_ (le_exp (h6 (i + 1) e))
      (house_nonneg _) (Real.exp_pos _).le)
    rw [eq165]
    calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
      _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.natDegree_eq]; omega)]
    refine (log_max_one_eq ?_).trans_le (by positivity)
    simp [zero_eq_zero3]

private theorem and_mul (G : (mvPolynomialFinSection F)[X]) (α β : F) (lam : mvPolynomialFinSection F) :
    ∃ m : ℕ, 1 ≤ m ∧
      Real.log m ≤ finrank ℚ F * (sumMemSupport6 G + hP3 lam + AbcStatement2.ht α + AbcStatement2.ht β) ∧
      (∀ i e, (m : F) * (G.coeff i).coeff e ∈ (algebraMap (𝓞 F) F).range) ∧
      (∀ e, (m : F) * lam.coeff e ∈ (algebraMap (𝓞 F) F).range) ∧
      (m : F) * α ∈ (algebraMap (𝓞 F) F).range ∧ (m : F) * β ∈ (algebraMap (𝓞 F) F).range := by
  classical
  obtain ⟨m₁, hm₁, hy₁, hl₁⟩ := zero_lt_and_mem
    (G.support.sigma fun i => (G.coeff i).support) fun p => (G.coeff p.1).coeff p.2
  obtain ⟨m₂, hm₂, hy₂, hl₂⟩ := zero_lt_and_mem lam.support lam.coeff
  obtain ⟨m₃, x2, x3, x4⟩ := zero_lt_and_mem Finset.univ ![α, β]
  set R := (algebraMap (𝓞 F) F).range
  have hR (k n : ℕ) (x : F) (h : ∃ y : 𝓞 F, (y : F) = n * x) : ((k * n : ℕ) : F) * x ∈ R := by
    rw [Nat.cast_mul, mul_assoc]
    exact R.mul_mem (natCast_mem R k) (RingHom.mem_range.2 h)
  refine ⟨m₂ * m₃ * m₁, Nat.mul_pos (Nat.mul_pos hm₂ x2) hm₁, ?_, fun i e => ?_, fun e => ?_,
    ?_, ?_⟩
  · have e₁ : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support),
        (finrank ℚ F : ℝ) * AbcStatement2.ht ((G.coeff p.1).coeff p.2) = finrank ℚ F * sumMemSupport6 G := by
      rw [Finset.sum_sigma, sumMemSupport6, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hP3, Finset.mul_sum]
    have e₂ : ∑ e ∈ lam.support, (finrank ℚ F : ℝ) * AbcStatement2.ht (lam.coeff e) =
        finrank ℚ F * hP3 lam := by
      rw [hP3, Finset.mul_sum]
    have e₃ : ∑ i : Fin 2, (finrank ℚ F : ℝ) * AbcStatement2.ht (![α, β] i) =
        finrank ℚ F * (AbcStatement2.ht α + AbcStatement2.ht β) := by
      simp [Fin.sum_univ_two, mul_add]
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    linarith only [e₁ ▸ hl₁, e₂ ▸ hl₂, e₃ ▸ x4]
  · by_cases he : (G.coeff i).coeff e = 0
    · rw [he, mul_zero]
      exact R.zero_mem
    refine hR _ _ _ (hy₁ ⟨i, e⟩ (Finset.mem_sigma.2 ⟨Polynomial.mem_support_iff.2 fun h =>
      he (by rw [h]; rfl), MvPolynomial.mem_support_iff.2 he⟩))
  · by_cases he : e ∈ lam.support
    · rw [show m₂ * m₃ * m₁ = m₃ * m₁ * m₂ by ring]
      exact hR _ _ _ (hy₂ e he)
    · rw [MvPolynomial.notMem_support_iff.1 he, mul_zero]
      exact R.zero_mem
  · rw [show m₂ * m₃ * m₁ = m₂ * m₁ * m₃ by ring]
    simpa using hR (m₂ * m₁) m₃ (![α, β] 0) (x3 0 (Finset.mem_univ _))
  · rw [show m₂ * m₃ * m₁ = m₂ * m₁ * m₃ by ring]
    simpa using hR (m₂ * m₁) m₃ (![α, β] 1) (x3 1 (Finset.mem_univ _))

end

theorem le_mulOne_mulAdd_mul :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (mvPolynomialFinSection F)[X]) (α β : F) (lam : mvPolynomialFinSection F), Data2 a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
      AbcStatement2.ht t ≤ (mulOneAddOneAdd mulAddOnePowMul) a N d * oneAddSumMem G α β lam ∨
      ∃ (finBoolCubeAdd : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (p3 : MvPolynomial (Fin 2) (𝓞 F))
        (s' t' : F),
        MonicNatDegree_eqNatDegree a N finBoolCubeAdd ∧
        Data2 a N (mapAlgebraMapAbbrev finBoolCubeAdd) (α₁ : F) (β₁ : F) (p3.map (algebraMap (𝓞 F) F)) ∧
        (∀ i m, Real.log (max 1 (house (((finBoolCubeAdd.coeff i).coeff m : 𝓞 F) : F))) ≤
          (mulOneAddOneAdd mulAddOnePowMul) a N d * oneAddSumMem G α β lam) ∧
        Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ (mulOneAddOneAdd mulAddOnePowMul) a N d *
          oneAddSumMem G α β lam ∧
        Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ (mulOneAddOneAdd mulAddOnePowMul) a N d *
          oneAddSumMem G α β lam ∧
        (∀ m, Real.log (max 1 (house ((p3.coeff m : 𝓞 F) : F))) ≤
          (mulOneAddOneAdd mulAddOnePowMul) a N d * oneAddSumMem G α β lam) ∧
        MvPolynomial.eval ![0, 1] (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd))) ≠ 0 ∧
        MvPolynomial.eval ![1, t'] (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd))) ≠ 0 ∧
        (mapAlgebraMapAbbrev finBoolCubeAdd).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧
        AbcStatement2.ht t ≤ AbcStatement2.ht t' + (mulOneAddOneAdd mulAddOnePowMul) a N d * oneAddSumMem G α β lam ∧
        AbcStatement2.ht t' ≤ AbcStatement2.ht t + (mulOneAddOneAdd mulAddOnePowMul) a N d * oneAddSumMem G α β lam ∧
        ∀ w : InfinitePlace F, w t' ≤ 2 := by
  intro a N d F _ _ hd G α β lam hD s t hst
  set X := oneAddSumMem G α β lam with h6
  set J := addMulSubOneDef a N d with h8
  set K0 := mulAddMulAddMulAdd a N d with x2
  set cm := (mulOneAddOneAdd mulAddOnePowMul a N d : ℝ) with h9
  set cr := (mulAddOnePowMul a N d : ℝ) with h10
  have hN := hD.N2
  have ha := hD.a1
  have hsum : sumMemSupport6 G + hP3 lam + AbcStatement2.ht α + AbcStatement2.ht β ≤ X := by
    simp only [h6, oneAddSumMem]
    linarith [zero_le_log_abs_discr_abs F]
  have hX1 : 1 ≤ X := by
    simp only [h6, oneAddSumMem]
    linarith [zero_le_sumMem6 G, zero_le53 lam, zero_le12 α, zero_le12 β, zero_le_log_abs_discr_abs F]
  have h11 : 0 ≤ X := by linarith
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have h14 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h15 : cm = cr * (1 + N + K0) + 1 + J + K0 := by
    simp only [h9, h10, mulOneAddOneAdd, h8, x2]
    push_cast
    ring
  have h16 : 0 ≤ cr := Nat.cast_nonneg _
  have h17 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have h18 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have h19 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h20 : 0 ≤ cr * (1 + N + K0) := by positivity
  have h22 : (K0 : ℝ) * X ≤ cm * X := by
    refine mul_le_mul_of_nonneg_right ?_ h11
    linarith
  have h24 : (J : ℝ) * X ≤ cm * X := by
    refine mul_le_mul_of_nonneg_right ?_ h11
    linarith
  have h25 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h26 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases h27 : t = 0
  · left
    rw [h27, zero_eq_zero2]
    exact mul_nonneg (by positivity) h11
  have x3 := derivative_isHomogeneous_mul_sub hD.form
  obtain ⟨j, h28, h29, x4⟩ := aux74 t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (eq52 G (derivative G)))
    (aeval_one_fin_imp_ne_zero x3 (derivative_ne_zero2 hD))
  have h30 : j ≤ J := h28.trans (by
    rw [hd, h8, addMulSubOneDef]
    exact Nat.add_le_add_left (aeval_one_fin_imp_natDegree_le x3) _)
  have h33 : MvPolynomial.eval ![-(j : F), 1] (eq52 G (derivative G)) ≠ 0 := by
    rwa [aeval_one_fin_imp_eval_eq_eval] at h29
  have h34 : (j : ℝ) ≤ J := by exact_mod_cast h30
  have h35 : (j : ℝ) * Real.log 2 ≤ J * X :=
    mul_le_mul h34 (h25.trans hX1) h26 h18
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := x4 (InfinitePlace.mk φ)
    rw [h0, map_zero] at h
    norm_num at h
  have h36 : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ h27]; ring
    rw [e]
    exact mul_ne_zero h27 hu0
  have h37 : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    field_simp
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    rw [h37, map_inv₀]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) (x4 w)
      _ = 2 := by norm_num
  have h38 := (NSZeroLeOne.add_one_le_add_log_and_mul F (t⁻¹ + (j : F))).2.2.1
  have h39 := (NSZeroLeOne.add_one_le_add_log_and_mul F t).2.2.1
  have h40 : AbcStatement2.ht (t / (1 + (j : F) * t)) ≤ AbcStatement2.ht t + j * Real.log 2 := by
    rw [h37, h38, ← h39]
    exact add_le_add_mul t⁻¹ j
  have h41 : AbcStatement2.ht t ≤ AbcStatement2.ht (t / (1 + (j : F) * t)) + j * Real.log 2 := by
    rw [h37, h38, ← h39]
    simpa using sub_le_add_mul_log (t⁻¹ + (j : F)) j
  obtain ⟨m, hm1, h42, x5, x6, h43, x7⟩ := and_mul G α β lam
  set R := (algebraMap (𝓞 F) F).range
  have x8 (n : ℕ) : (n : F) ∈ R := natCast_mem R n
  replace h42 : Real.log m ≤ d * X :=
    hdR ▸ h42.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have x9 (x : F) (hx : AbcStatement2.ht x ≤ X) : Real.log (max 1 (house x)) ≤ d * X := by
    obtain ⟨-, -, -, -, h⟩ := zero_lt_and_exists_eq_mul_and x
    rw [hdR] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx h14)
  have x10 (i e) : Real.log (max 1 (house ((G.coeff i).coeff e))) ≤ d * X := by
    refine x9 _ ?_
    by_cases he : (G.coeff i).coeff e = 0
    · rw [he, zero_eq_zero2]
      exact h11
    have hi : i ∈ G.support := Polynomial.mem_support_iff.2 fun h => he (by rw [h]; rfl)
    calc AbcStatement2.ht ((G.coeff i).coeff e) ≤ hP3 (G.coeff i) :=
          Finset.single_le_sum (f := fun e => AbcStatement2.ht ((G.coeff i).coeff e))
            (fun _ _ => zero_le12 _) (MvPolynomial.mem_support_iff.2 he)
      _ ≤ sumMemSupport6 G := Finset.single_le_sum (f := fun i => hP3 (G.coeff i)) (fun _ _ => zero_le53 _) hi
      _ ≤ X := by linarith [zero_le53 lam, zero_le12 α, zero_le12 β]
  have x11 (e) : Real.log (max 1 (house (lam.coeff e))) ≤ d * X := by
    refine x9 _ ?_
    by_cases he : e ∈ lam.support
    · calc AbcStatement2.ht (lam.coeff e) ≤ hP3 lam :=
            Finset.single_le_sum (f := fun e => AbcStatement2.ht (lam.coeff e)) (fun _ _ => zero_le12 _) he
        _ ≤ X := by linarith [zero_le_sumMem6 G, zero_le12 α, zero_le12 β]
    · rw [MvPolynomial.notMem_support_iff.1 he, zero_eq_zero2]
      exact h11
  have h44 : Real.log (max 1 (house α)) ≤ d * X :=
    x9 α (by linarith [zero_le_sumMem6 G, zero_le53 lam, zero_le12 β])
  have h45 : Real.log (max 1 (house β)) ≤ d * X :=
    x9 β (by linarith [zero_le_sumMem6 G, zero_le53 lam, zero_le12 α])
  have h46 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h47 : (m : ℝ) ≤ Real.exp (d * X) := (Real.log_le_iff_le_exp (by positivity)).1 h42
  have m2 : MonicNatDegree_eqNatDegree a N G := ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩
  have h48 : G.coeff N = 1 := by
    simpa [hD.form.deg] using hD.form.monic.coeff_natDegree
  have x12 (i) : (G.map (aevalMulZeroSubMul (m : F) (j : F) : mvPolynomialFinSection F →+* mvPolynomialFinSection F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | rfl | hi
    · have h := pow_mul_aevalMul_mem (G.coeff i) m j 0 fun e he => by
        have hk : 1 ≤ e 0 + e 1 :=
          (le_and_zero_add m2 he).2 ▸ Nat.mul_pos (by omega) (by omega)
        obtain ⟨y, hy⟩ := RingHom.mem_range.1
          (R.mul_mem (R.pow_mem (x8 m) (e 0 + e 1 - 1)) (x5 i e))
        refine ⟨y, ?_⟩
        rw [show ((y : 𝓞 F) : F) = algebraMap (𝓞 F) F y from rfl, hy,
          show e 0 + e 1 + 0 = (e 0 + e 1 - 1) + 1 by omega, pow_succ]
        ring
      rwa [pow_zero, map_one, one_mul] at h
    · rw [h48, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hD.form.deg]), map_zero]
      exact Subring.zero_mem _
  obtain ⟨finBoolCubeAdd, x13⟩ :=
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (x12 i))
  have h49 : mapAlgebraMapAbbrev finBoolCubeAdd = G.map (aevalMulZeroSubMul (m : F) (j : F) : mvPolynomialFinSection F →+* mvPolynomialFinSection F) := x13
  obtain ⟨p3, h50⟩ := RingHom.mem_range.1 (pow_mul_aevalMul_mem lam m j 2 fun e _ => by
    obtain ⟨y, hy⟩ := RingHom.mem_range.1
      (R.mul_mem (R.pow_mem (x8 m) (e 0 + e 1 + 1)) (x6 e))
    refine ⟨y, ?_⟩
    rw [show ((y : 𝓞 F) : F) = algebraMap (𝓞 F) F y from rfl, hy, pow_succ _ (e 0 + e 1 + 1)]
    ring)
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem h43 (R.mul_mem (x8 j) x7))
  obtain ⟨β₁, hβ₁⟩ := RingHom.mem_range.1 x7
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have h51 : ((β₁ : 𝓞 F) : F) = (m : F) * β := hβ₁
  have d4 : Data2 a N (mapAlgebraMapAbbrev finBoolCubeAdd) (α₁ : F) (β₁ : F) (p3.map (algebraMap (𝓞 F) F)) := by
    rw [h49, h50, hα₁', h51]
    exact data2_map_aevalMul_mvPolynomial hD h46 (j : F)
  have m3 : MonicNatDegree_eqNatDegree a N finBoolCubeAdd := monicNat2 RingOfIntegers.coe_injective
    ⟨d4.form.monic, d4.form.deg, d4.form.hom⟩
  have h52 : eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd)) =
      aevalMulZeroSubMul (m : F) (j : F) (eq52 G (derivative G)) := by
    rw [h49]
    exact map_aevalMul_mvPolynomial_ringHom_mvPolynomial hD.form.monic _ _
  have h53 :
      MvPolynomial.eval ![0, 1] (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd))) ≠ 0 := by
    rw [h52, eval_aevalMul_eq_eval, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      eval_mul_eq_pow_mul_eval x3]
    exact mul_ne_zero (pow_ne_zero _ h46) h33
  set t' := t / (1 + (j : F) * t) with ht'
  have h54 : MvPolynomial.eval ![1, t'] (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) *
        MvPolynomial.eval ![1, t] (eq52 G (derivative G)) := by
    rw [h52, eval_aevalMul_eq_eval, ← eval_mul_eq_pow_mul_eval x3]
    congr 2
    ext i
    fin_cases i <;> simp [ht'] <;> field_simp; ring
  have x14 : (mapAlgebraMapAbbrev finBoolCubeAdd).eval₂ (MvPolynomial.eval ![1, t'])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [h49, map_aevalMul_mvPolynomial_ringHom hD.form (m : F) (j : F) s t h36, hst, mul_zero]
  have x15 (i e) : Real.log (max 1 (house (((finBoolCubeAdd.coeff i).coeff e : 𝓞 F) : F))) ≤ K0 * X := by
    have hc : (((finBoolCubeAdd.coeff i).coeff e : 𝓞 F) : F) =
        ((G.map (aevalMulZeroSubMul (m : F) (j : F) : mvPolynomialFinSection F →+* mvPolynomialFinSection F)).coeff i).coeff e := by
      rw [← h49, Polynomial.coeff_map, MvPolynomial.coeff_map]
    rw [hc, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have h := log_max_one_pow (hD.form.hom i hi.le) m j 0 hm1 (by positivity)
        (x10 i) h42 e
      rw [pow_zero, map_one, one_mul] at h
      have hn : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact h.trans (add_one_add_mul hn (by omega) h30 hX1)
    · refine (log_max_one_eq ?_).trans_le (by positivity)
      rcases hi.lt_or_eq with hi | rfl
      · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hD.form.deg]), map_zero]
        exact zero_eq_zero3.trans_le zero_le_one
      · rw [h48, map_one, MvPolynomial.coeff_one]
        split_ifs
        · exact one_eq_one.le
        · exact zero_eq_zero3.trans_le zero_le_one
  have x16 (e) : Real.log (max 1 (house ((p3.coeff e : 𝓞 F) : F))) ≤ K0 * X := by
    have hce : ((p3.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * aevalMulZeroSubMul (m : F) (j : F) lam).coeff e := by
      rw [← h50, MvPolynomial.coeff_map]
    rw [hce]
    have haN : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
    exact (log_max_one_pow hD.isHomogeneousSubOne2 m j 2 hm1 (by positivity) x11 h42
      e).trans (add_one_add_mul (by omega) (by omega) h30 hX1)
  have h55 (x : F) (hx : Real.log (max 1 (house x)) ≤ d * X) :
      house ((m : F) * x) ≤ Real.exp (2 * (d * X)) :=
    calc house ((m : F) * x) ≤ house (m : F) * house x := house_mul_le _ _
      _ ≤ Real.exp (d * X) * Real.exp (d * X) := by
          rw [eq165]
          exact mul_le_mul h47 (le_exp hx) (house_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * (d * X)) := by rw [← Real.exp_add, two_mul]
  have h56 := add_one_add_mul (a := a) (N := N) (d := d) (n := 1) (c := 0) (j := j)
    (Nat.mul_pos (by omega) (by omega)) (by omega) h30 hX1
  push_cast at h56
  have h57 : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ K0 * X := by
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (j + 2 * (d * X)) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring,
        Real.exp_add]
      calc house ((m : F) * α + (j : F) * ((m : F) * β))
          ≤ house ((m : F) * α) + house (j : F) * house ((m : F) * β) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ (1 + j) * Real.exp (2 * (d * X)) := by
            rw [eq165, add_mul, one_mul]
            gcongr
            exacts [h55 α h44, h55 β h45]
        _ ≤ Real.exp j * Real.exp (2 * (d * X)) := by
            gcongr
            linarith [Real.add_one_le_exp (j : ℝ)]
    refine (log_max_one_le2 (by positivity) h).trans ?_
    linarith only [h56]
  have h58 : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ K0 * X := by
    rw [h51]
    refine (log_max_one_le2 (by positivity) (h55 β h45)).trans ?_
    linarith only [h56, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  by_cases hz : MvPolynomial.eval ![1, t] (eq52 G (derivative G)) = 0
  · left
    have hz' :
        MvPolynomial.eval ![1, t'] (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd))) = 0 := by
      rw [h54, hz, mul_zero]
    have h59 : (0 : ℝ) ≤ K0 * X := by positivity
    have x17 := le_mulAdd_mul_one hd m3 (L := N + K0 * X) (by positivity)
      (fun i e => (x15 i e).trans (by linarith only [h19])) (log_max_one_derivative_finBool_coeff_le m3
        h59 x15) h53 hz' hw'
    have h60 : cr ≤ cr * X := le_mul_of_one_le_right h16 hX1
    have e1 : cr * (1 + (N + K0 * X)) = cr + cr * N + cr * K0 * X := by ring
    have e2 : cm * X = cr * X + cr * N * X + cr * K0 * X + X + J * X + K0 * X := by
      rw [h15]
      ring
    have h61 : cr * N ≤ cr * N * X := le_mul_of_one_le_right (by positivity) hX1
    linarith only [h41, x17, h35, h60, h25, hX1, e1, e2, h59, h61]
  · right
    refine ⟨finBoolCubeAdd, α₁, β₁, p3, ((m : F) / (1 + (j : F) * t)) ^ a * s, t', m3, d4,
      fun i e => (x15 i e).trans h22, h57.trans h22, h58.trans h22,
      fun e => (x16 e).trans h22, h53, ?_, x14, by linarith only [h41, h35, h24],
      by linarith only [h40, h35, h24], hw'⟩
    rw [h54]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero h46 h36)) hz

end ExplicitBounds2.Curves
