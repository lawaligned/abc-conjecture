import Arithmetic.ExplicitBounds.RothTheorem.EvalDefOneZeroEq

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2
namespace IsHomogeneousAndSquarefree
open Polynomial

theorem finSuccEquiv_one_map_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.finSuccEquiv S 1 (MvPolynomial.map φ f) =
      (MvPolynomial.finSuccEquiv R 1 f).map (MvPolynomial.map φ) := by
  ext i d
  simp only [MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_map, MvPolynomial.coeff_map]

theorem squarefree3 {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {x : A}
    (hx : Squarefree x) : Squarefree (e x) := by
  intro y hy
  have h1 : e.symm y * e.symm y ∣ x := by
    have := map_dvd e.symm hy
    simpa only [map_mul, RingEquiv.symm_apply_apply] using this
  have h2 := (hx _ h1).map e
  simpa using h2

theorem resultant2 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) (ha : evalDefMvPolynomial F 1 0 ≠ 0) :
    resultant (MvPolynomial.finSuccEquiv ℤ 1 F) (derivative (MvPolynomial.finSuccEquiv ℤ 1 F)) d
        (d - 1) ≠ 0 := by
  have hQ : MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.map (Int.castRingHom ℚ) F) =
      (MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ)) :=
          finSuccEquiv_one_map_eq _ F
  have h16 : Squarefree
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))) := by
    rw [← hQ]; exact squarefree3 (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv hsq
  have hlead :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff d =
      MvPolynomial.C ((evalDefMvPolynomial F 1 0 : ℤ) : ℚ) := by
    rw [coeff_map, finSuccEquiv_one_coeff_eq hF, evalDef_one_zero_eq hF, MvPolynomial.map_C]
    rfl
  have h6 :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ))).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk
        => by rw [coeff_map, finSuccEquiv_one_coeff_eq_zero hF hk, map_zero]
  have x2 : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff
      d ≠ 0 := by
    rw [hlead, Ne, map_eq_zero_iff _ (MvPolynomial.C_injective _ _)]
    exact_mod_cast ha
  have h17 :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ))).natDegree = d :=
    le_antisymm h6 (le_natDegree_of_ne_zero x2)
  have h18 : (derivative ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ)))).natDegree = d - 1 := by
    rw [derivative_natDegree_eq_natDegree, h17]
  intro h0
  apply resultant_ne_zero3 (fun h => x2 (by rw [h, coeff_zero]))
    (false6 _ h16)
  have := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) h0
  rw [map_zero, ← resultant_map_map, ← derivative_map, ← h18, ← h17] at this
  exact this

theorem castRingHom_fbar_ne_zero (p : ℕ) [Fact p.Prime] {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    Int.castRingHom (CoreLib.ModP.Fbar p) c ≠ 0 := by
  have : CharP (CoreLib.ModP.Fbar p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (CoreLib.ModP.Fbar p)).injective p
  rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (CoreLib.ModP.Fbar p) p]
  exact hc

theorem squarefree_map {K : Type*} [Field K] (ψ : ℤ →+* K) {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (h6 : ∀ k, d < k → P.coeff k = 0) (hlead : P.coeff d = MvPolynomial.C (evalDefMvPolynomial F 1 0))
    (ha : ψ (evalDefMvPolynomial F 1 0) ≠ 0) (hr : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) ≠ 0) :
    Squarefree (MvPolynomial.map ψ F) := by
  have h16 : MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map ψ F) = P.map (MvPolynomial.map ψ) := by
    rw [finSuccEquiv_one_map_eq, hP]
  have hres : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) =
      resultant (P.map (MvPolynomial.map ψ)) (derivative (P.map (MvPolynomial.map ψ))) d
          (d - 1) := by
    rw [derivative_map, resultant_map_map]
  have h17 : (P.map (MvPolynomial.map ψ)).coeff d = MvPolynomial.C (ψ (evalDefMvPolynomial F 1 0)) := by
    rw [coeff_map, hlead, MvPolynomial.map_C]
  have h18 : (P.map (MvPolynomial.map ψ)).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [coeff_map, h6 k hk, map_zero]
  generalize P.map (MvPolynomial.map ψ) = Q at h16 hres h17 h18
  have h19 : (derivative Q).natDegree ≤ d - 1 :=
    (natDegree_derivative_le Q).trans (Nat.sub_le_sub_right h18 1)
  obtain ⟨A, B, -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant Q (derivative Q) h18 h19
    (Or.inl (by omega))
  have hr' : resultant Q (derivative Q) d (d - 1) ≠ 0 := hres ▸ hr
  intro x hx
  have h20 : MvPolynomial.finSuccEquiv K 1 x * MvPolynomial.finSuccEquiv K 1 x ∣ Q := by
    have hx' := map_dvd (MvPolynomial.finSuccEquiv K 1) hx
    rw [map_mul] at hx'
    rw [← h16]
    exact hx'
  obtain ⟨h, hh⟩ := h20
  have h1 : MvPolynomial.finSuccEquiv K 1 x ∣ Q :=
      ⟨MvPolynomial.finSuccEquiv K 1 x * h, by rw [hh]; ring⟩
  have h2 : MvPolynomial.finSuccEquiv K 1 x ∣ derivative Q :=
    ⟨2 * derivative (MvPolynomial.finSuccEquiv K 1 x) * h + MvPolynomial.finSuccEquiv K 1 x
        * derivative h,
      by rw [hh, derivative_mul, derivative_mul]; ring⟩
  have h3 : MvPolynomial.finSuccEquiv K 1 x ∣ Polynomial.C
      (resultant Q (derivative Q) d (d - 1)) := by
    rw [← hAB]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have h4 : (MvPolynomial.finSuccEquiv K 1 x).natDegree = 0 := by
    have := natDegree_le_of_dvd h3 (Polynomial.C_ne_zero.mpr hr')
    rwa [natDegree_C, Nat.le_zero] at this
  have h5 := eq_C_of_natDegree_eq_zero h4
  have h22 : (MvPolynomial.finSuccEquiv K 1 x).coeff 0 ∣ MvPolynomial.C (ψ (evalDefMvPolynomial F 1 0)) := by
    rw [← h17]
    have h24 : Polynomial.C ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) ∣ Q :=
        by rw [← h5]; exact h1
    exact (Polynomial.C_dvd_iff_dvd_coeff _ _).mp h24 d
  have h7 : IsUnit ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) :=
    isUnit_of_dvd_unit h22 ((Ne.isUnit ha).map MvPolynomial.C)
  have h25 : IsUnit (MvPolynomial.finSuccEquiv K 1 x) := by rw [h5]; exact h7.map Polynomial.C
  have x2 := h25.map (MvPolynomial.finSuccEquiv K 1).symm
  simpa using x2

theorem resultant_eq_sylvester_det {R : Type*} [CommRing R] (f g : R[X]) (m n : ℕ) :
    resultant f g m n = (sylvester f g m n).det := rfl

theorem eq_of_exists_eval2 {R : Type*} [CommRing R] {D : ℤ} {P : (MvPolynomial (Fin 1) R)[X]}
    (hP : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - k)) (m n : ℕ) :
    ∃ m0, MvPolynomial.eval (fun _ => (1 : R)) (resultant P (derivative P) m n) =
        (resultant P (derivative P) m n).coeff m0 ∧
      ∀ m', (resultant P (derivative P) m n).coeff m' ≠ 0 → m' = m0 := by
  have hW := isWeightedHomogeneous_sum_sub_sum (sylvester P (derivative P) m n) (fun _ => (1 : ℤ)) _
    (sylvester_isWeightedHomogeneous_fin_one m n hP (derivative_coeff_isWeightedHomogeneous_fin hP))
  rw [← resultant_eq_sylvester_det] at hW
  exact eq_of_exists_eval _ _ hW

theorem abs_coeff_abs_le (F : MvPolynomial (Fin 2) ℤ)
    (μ : Fin 2 →₀ ℕ) : |(F.coeff μ : ℝ)| ≤ fn205 F := by
  by_cases h : μ ∈ F.support
  · exact Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun m _ => abs_nonneg _) h
  · rw [MvPolynomial.mem_support_iff, not_not] at h
    rw [h, Int.cast_zero, abs_zero]
    unfold fn205
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_sylvester_abs_le (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) (i j : Fin (m + n)) : |((sylvester f g m n i j : ℤ) : ℝ)| ≤
        B := by
  induction j using Fin.addCases <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;> split_ifs <;>
    first | exact hf _ | exact hg _ | simpa using hB

theorem aux95 (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) :
    |((resultant f g m n : ℤ) : ℝ)| ≤ ((m + n).factorial : ℝ) * B ^ (m + n) := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := (Int.castRingHom ℝ).mapMatrix (sylvester f g m n)) (x := B)
    (fun i j => by simpa using abs_sylvester_abs_le f g m n hB hf hg i j)
  rw [← RingHom.map_det] at h
  simpa [resultant] using h

theorem log_mul_boolFin_le {d N : ℕ} {A boolFinAbbrevAbbrev L : ℝ} (hd : 1 ≤ d) (hN : N ≤ 2 * d) (hA1 : 1 ≤ A) (h8 : A ≤ L)
    (h9 : 1 ≤ boolFinAbbrevAbbrev) (hC : boolFinAbbrevAbbrev ≤ (N.factorial : ℝ) * ((d : ℝ) * L) ^ N) :
    Real.log (A * boolFinAbbrevAbbrev) ≤ (2 * (d : ℝ)) ^ 3 * (1 + Real.log L) := by
  have h16 : 1 ≤ L := hA1.trans h8
  have h10 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h17 : (N : ℝ) ≤ 2 * d := by exact_mod_cast hN
  have h18 : 0 ≤ Real.log L := Real.log_nonneg h16
  have h19 : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h20 : 0 ≤ Real.log d := Real.log_nonneg h10
  have hfac : Real.log (N.factorial : ℝ) ≤ N * (2 * d) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [h0]
    · have h22 : (0 : ℝ) < N := by exact_mod_cast hpos
      have h1 : (N.factorial : ℝ) ≤ (N  : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      have h2 : Real.log (N.factorial   : ℝ) ≤ N * Real.log N := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
      have h3 : Real.log N ≤ 2 * d :=   (Real.log_le_sub_one_of_pos h22).trans (by linarith)
      exact h2.trans (mul_le_mul_of_nonneg_left h3 h22.le)
  have h24 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h11 : (0 : ℝ) < L := by linarith
  have h25 : (0 : ℝ) < d := by linarith
  have h26 : Real.log boolFinAbbrevAbbrev ≤ Real.log (N.factorial : ℝ) + N * (Real.log d + Real.log L) := by
    have := Real.log_le_log (by linarith) hC
    rw [Real.log_mul h24.ne' (by positivity), Real.log_pow, Real.log_mul h25.ne' h11.ne'] at this
    exact this
  have h27 : Real.log A ≤ Real.log L := Real.log_le_log (by linarith) h8
  rw [Real.log_mul (by linarith : (0 : ℝ) < A).ne' (by linarith : (0 : ℝ) < boolFinAbbrevAbbrev).ne']
  have e1 : (N : ℝ) * (Real.log d + Real.log L) ≤ 2 * d * (d + Real.log L) :=
    mul_le_mul h17 (by linarith) (by positivity) (by positivity)
  have e2 : (N : ℝ) * (2 * d) ≤ 2 * d * (2 * d) := mul_le_mul_of_nonneg_right h17 (by positivity)
  have h28 : (d : ℝ) ≤ d ^ 2 := by nlinarith
  have h29 : (d : ℝ) ^ 2 ≤ d ^ 3 := by nlinarith
  have h30 : 2 * (d : ℝ) + 1 ≤ 8 * d ^ 3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h30 h18]

theorem logPlus_evalDef_one_zero {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} {P : (MvPolynomial (Fin 1) ℤ)[X]}
    (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d) (hhom : F.IsHomogeneous d)
        (ha : evalDefMvPolynomial F 1 0 ≠ 0)
    (m0 : Fin 1 →₀ ℕ)
    (h14 : MvPolynomial.eval (fun _ => (1 : ℤ)) (resultant P (derivative P) d (d - 1)) =
      (resultant P (derivative P) d (d - 1)).coeff m0)
    (hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0) :
    Arithmetic2.logPlus (evalDefMvPolynomial F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0) ≤
      (2 * (d : ℝ)) ^ 3 * (1 + Real.log (fn205 F)) := by
  have h15 : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact finSuccEquiv_one_coeff_isWeightedHomogeneous hhom k
  generalize hf : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ)) = f
  have hcf : (resultant P (derivative P) d (d - 1)).coeff m0 = resultant f (derivative f) d
      (d - 1) := by
    rw [← h14, ← hf, derivative_map, resultant_map_map]
  generalize (resultant P (derivative P) d (d - 1)).coeff m0 = c at hcf hc
  have h11 : 0 ≤ fn205 F := by unfold fn205; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h10 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hfB : ∀ k, |((f.coeff k : ℤ) : ℝ)| ≤ fn205 F := by
    intro k
    obtain ⟨m, hm, -⟩ := eq_of_exists_eval (P.coeff k) _ (h15 k)
    rw [← hf, coeff_map, hm, ← hP, MvPolynomial.finSuccEquiv_coeff_coeff]
    exact abs_coeff_abs_le F _
  have h16 : ∀ k, d < k → f.coeff k = 0 := by
    intro k hk
    rw [← hf, coeff_map, ← hP, finSuccEquiv_one_coeff_eq_zero hhom hk, map_zero]
  have h17 : ∀ k, |(((derivative f).coeff k : ℤ) : ℝ)| ≤ d * fn205 F := by
    intro k
    rw [coeff_derivative, Int.cast_mul, abs_mul]
    by_cases hk : k + 1 ≤ d
    · have hk' : |(((k : ℤ) + 1 : ℤ) : ℝ)| ≤ d := by
        push_cast
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk
      calc _ ≤ fn205 F * d := mul_le_mul (hfB _) hk' (abs_nonneg _) h11
        _ = d * fn205 F := mul_comm _ _
    · rw [h16 (k + 1) (by omega), Int.cast_zero, abs_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) h11
  have hres := aux95 f (derivative f) d (d - 1) (mul_nonneg (Nat.cast_nonneg _) h11)
    (fun k => (hfB k).trans (le_mul_of_one_le_left h11 h10)) h17
  rw [← hcf] at hres
  have hA1 : (1 : ℝ) ≤ |((evalDefMvPolynomial F 1 0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have h8 : |((evalDefMvPolynomial F 1 0 : ℤ) : ℝ)| ≤ fn205 F := by rw [evalDef_one_zero_eq hhom]; exact abs_coeff_abs_le F _
  have h9 : (1 : ℝ) ≤ |((c : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  unfold Arithmetic2.logPlus
  rw [Int.cast_mul, abs_mul, max_eq_right (one_le_mul_of_one_le_of_one_le hA1 h9)]
  exact log_mul_boolFin_le hd (by omega) hA1 h8 h9 hres

theorem squarefree_map_castRingHom_fbar (p : ℕ) [Fact p.Prime] {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (hhom : F.IsHomogeneous d) (m0 : Fin 1 →₀ ℕ) (hpa : ¬ (p : ℤ) ∣ evalDefMvPolynomial F 1 0)
    (hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0) :
    Squarefree (MvPolynomial.map (Int.castRingHom (CoreLib.ModP.Fbar p)) F) := by
  refine squarefree_map (K := CoreLib.ModP.Fbar p) (Int.castRingHom _) hP hd
    (fun k hk => by rw [← hP]; exact finSuccEquiv_one_coeff_eq_zero hhom hk)
    (by rw [← hP, finSuccEquiv_one_coeff_eq hhom, evalDef_one_zero_eq hhom]) (castRingHom_fbar_ne_zero p hpa) ?_
  intro h
  apply castRingHom_fbar_ne_zero p hpc
  rw [← MvPolynomial.coeff_map, h]
  simp

end IsHomogeneousAndSquarefree

open Polynomial IsHomogeneousAndSquarefree in
theorem mvPolynomial4 : MvPolynomialFinOne := by
  intro d F hd hF ha
  obtain ⟨hhom, hsq⟩ := hF
  obtain ⟨P, hP⟩ : ∃ P, MvPolynomial.finSuccEquiv ℤ 1 F = P := ⟨_, rfl⟩
  have h15 : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact finSuccEquiv_one_coeff_isWeightedHomogeneous hhom k
  have hr0 := IsHomogeneousAndSquarefree.resultant2 hhom hsq ha
  rw [hP] at hr0
  obtain ⟨m0, h14, huniq⟩ := eq_of_exists_eval2 h15 d (d - 1)
  have hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hr0
    rw [← huniq m hm]
    exact hm
  refine ⟨evalDefMvPolynomial F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0, mul_ne_zero ha hc,
    logPlus_evalDef_one_zero hP hd hhom ha m0 h14 hc, ?_⟩
  intro p _ x2
  have hpa : ¬ (p : ℤ) ∣ evalDefMvPolynomial F 1 0 := fun h => x2 (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0 :=
    fun h => x2 (dvd_mul_of_dvd_right h _)
  exact ⟨hpa, squarefree_map_castRingHom_fbar p hP hd hhom m0 hpa hpc⟩

end ExplicitBounds2.RothTheorem2

end
