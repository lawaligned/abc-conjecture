import Arithmetic.ExplicitBounds.Curves.LogMaxOneNormMv
import Arithmetic.ExplicitBounds.LogPlusMulLeLogPlus

noncomputable section

namespace ExplicitBounds2.Curves

open NumberField Polynomial Module CoreLib Arithmetic2 Arithmetic2.D CoreLib.JetTheory.Jet
open CoreLib.ModP (Fbar)

def mulOneAdd (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (1 + 4 * (N * (a * (N - 1))) + 2 * (cr a N d * (N + 1)))

section

variable {F : Type} [Field F] [NumberField F]

private theorem card_le_add_one2 {R : Type} [CommSemiring R]
    {P : MvPolynomial (Fin 2) R} {D : ℕ} (hP : P.IsHomogeneous D) : P.support.card ≤ D + 1 := by
  have h6 : ∀ m ∈ P.support, m 0 + m 1 = D := fun m hm => by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      hP (MvPolynomial.mem_support_iff.1 hm)
  calc P.support.card ≤ (Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m 0) (fun m hm => ?_) fun m hm m' hm' h => ?_
        · simp only [Finset.coe_range, Set.mem_Iio]
          have := h6 m hm
          omega
        · have h1 := h6 m hm
          have h2 := h6 m' hm'
          simp only at h
          ext i
          fin_cases i <;> simp <;> omega
    _ = D + 1 := Finset.card_range _

private theorem field_ne_zero {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (Fbar p)) (u : 𝓞 F) (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) :
    field10 (σ u) ≠ 0 := by
  intro h0
  obtain ⟨v, fn94⟩ := dvd_norm u
  have h1 := congrArg (field10.comp σ) fn94
  simp only [RingHom.comp_apply, map_intCast, map_mul, h0, zero_mul] at h1
  exact hp ((CharP.intCast_eq_zero_iff (Fbar p) p _).1 h1)

private theorem monicNat_map {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MonicNatDegree_eqNatDegree a N G) (φ : R →+* S) :
    MonicNatDegree_eqNatDegree a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  natDegree_eq := by rw [hG.monic.natDegree_map, hG.natDegree_eq]
  leCoeffIsHomogeneous i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.leCoeffIsHomogeneous i hi).map φ

private theorem eval₂RenameZeroSubMul_map_eq_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (q : Fin 2) :
    eval₂RenameZeroSubMul (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (eval₂RenameZeroSubMul G m0
        q) := by
  fin_cases q
  · simp only [eval₂RenameZeroSubMul, eval₂RenameZero, Fin.zero_eta, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    exact RingHom.ext fun u => (MvPolynomial.map_rename φ _ u).symm
  · simp [eval₂RenameZeroSubMul]

private theorem log_max_one_eval {P : MvPolynomial (Fin 2) (𝓞 F)} {D : ℕ} {B L : ℝ}
    (hP : P.IsHomogeneous D) (hB : ∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ B)
    (g : Fin 2 → 𝓞 F) (hg : ∀ i, Real.log (max 1 (house ((g i : 𝓞 F) : F))) ≤ L) :
    Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F))) ≤
      Real.log (D + 1) + B + D * L := by
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB 0)
  have h8 : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans (hg 0)
  have arg18 : ∀ m ∈ P.support, house (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) ≤
      Real.exp B * Real.exp L ^ D := by
    intro m hm
    have h6 : m 0 + m 1 = D := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
        hP (MvPolynomial.mem_support_iff.1 hm)
    have h9 : ∀ i, house ((g i : 𝓞 F) : F) ≤ Real.exp L := fun i => le_exp (hg i)
    have hcoe : (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) =
        ((P.coeff m : 𝓞 F) : F) * (((g 0 : 𝓞 F) : F) ^ m 0 * ((g 1 : 𝓞 F) : F) ^ m 1) := by
      simp [Fin.prod_univ_two]
    rw [hcoe, ← h6, pow_add]
    refine (house_mul_le _ _).trans (mul_le_mul (le_exp (hB m))
      ((house_mul_le _ _).trans ?_) (house_nonneg _) (Real.exp_pos _).le)
    rw [house_pow, house_pow]
    exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (h9 0) _)
      (pow_le_pow_left₀ (house_nonneg _) (h9 1) _) (pow_nonneg (house_nonneg _) _) (by positivity)
  have hsum : house ((MvPolynomial.eval g P : 𝓞 F) : F) ≤
      (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    rw [MvPolynomial.eval_eq']
    refine (sum_mem_le_card _ _ arg18).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_add_one2 hP)
      (by positivity)
  have hpos : (1 : ℝ) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) :=
    one_le_mul_of_one_le_of_one_le (by simp) (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp hB0) (one_le_pow₀ (Real.one_le_exp h8)))
  calc Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F)))
      ≤ Real.log ((D + 1) * (Real.exp B * Real.exp L ^ D)) :=
        Real.log_le_log (by positivity) (max_le hpos hsum)
    _ = Real.log (D + 1) + B + D * L := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_exp]
      ring

end

theorem monicNat_map_and_eval :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (finBoolCubeAdd : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (E₃ : ℤ) (Λ L : ℝ), 0 ≤ Λ
      → 0 ≤ L → E₃ ≠ 0 →
      MonicNatDegree_eqNatDegree a N finBoolCubeAdd → (∀ i m, Real.log (max 1 (house (((finBoolCubeAdd.coeff i).coeff m : 𝓞 F) :
          F))) ≤ Λ) →
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ L → Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
        L →
      m0 ≠ 0 → z 0 ≠ 0 →
      MvPolynomial.eval ![0, 1] (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd))) ≠ 0 →
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative
        (mapAlgebraMapAbbrev finBoolCubeAdd))) ≠ 0 →
      (∀ q, MvPolynomial.eval z (eval₂RenameZeroSubMul finBoolCubeAdd m0 q) = 0) →
      ∃ E : ℤ, E ≠ 0 ∧ E₃ ∣ E ∧ Arithmetic2.logPlus E ≤ Arithmetic2.logPlus E₃ + (mulOneAdd mulAddOnePowMul) a N d * (1
          + Λ) + 2 *
        d * (a * N ^ 2 + 1) * L ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (Fbar p)), ¬ (p : ℤ) ∣ E →
          MonicNatDegree_eqNatDegree a N (finBoolCubeAdd.map (MvPolynomial.map σ)) ∧
          MvPolynomial.eval ![0, 1] (eq52 (mapFieldTheorem σ finBoolCubeAdd) (derivative (mapFieldTheorem σ finBoolCubeAdd))) ≠ 0 ∧
          MvPolynomial.eval ![field10 (σ (z 0)), field10 (σ (z 2))] (eq52 (mapFieldTheorem σ finBoolCubeAdd)
              (derivative
            (mapFieldTheorem σ finBoolCubeAdd))) ≠ 0 ∧
          field10 (σ (z 0)) ≠ 0 ∧ field10 (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval
              (fun l => σ (z l)) (eval₂RenameZeroSubMul (finBoolCubeAdd.map (MvPolynomial.map σ)) (σ m0) q) = 0
            := by
  intro a N d F _ _ hd finBoolCubeAdd m0 z E₃ Λ L hΛ hL h8 h9 x2 x3 x4 hz2 hm0 hx0 x5 hxz hrel
  set D := N * (a * (N - 1)) with hD
  set R := normMvPolynomialFinTheoremCommRing finBoolCubeAdd (derivative finBoolCubeAdd)
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have h10 : eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd)) =
      MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (map_normMv_eq_normMv _ _ _ finBoolCubeAdd _ h9.monic).symm
  have hRh : R.IsHomogeneous D := .of_map hinj
    (h10 ▸ derivative_isHomogeneous_mul_sub (covec_mapAlgebra_finBool h9))
  have hH : ∀ i m, Real.log (max 1 (house ((((derivative finBoolCubeAdd).coeff i).coeff m : 𝓞 F) : F))) ≤
      Λ + N := by
    intro i m
    rw [derivative_coeff_eq_add, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have upperEndToNNRealDefToNNGe : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      rw [show ((((i : 𝓞 F) + 1) * (finBoolCubeAdd.coeff (i + 1)).coeff m : 𝓞 F) : F) =
        (((i : 𝓞 F) + 1 : 𝓞 F) : F) * (((finBoolCubeAdd.coeff (i + 1)).coeff m : 𝓞 F) : F) by norm_cast]
      linarith [log_max_one_mul (((i : 𝓞            F) + 1 : 𝓞 F) : F)
        (((finBoolCubeAdd.coeff (i + 1)).coeff m : 𝓞 F) : F),
        log_max_one_add_one_le_add                             (F := F) i, x2 (i + 1) m]
    · have h0 : finBoolCubeAdd.coeff (i + 1) = 0 := coeff_eq_zero_of_natDegree_lt
        (by rw [h9.natDegree_eq]; omega)
      rw [h0, (by simp : (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff m = 0), mul_zero,
        log_max_one_zero]
      positivity
  have h11 : ∀ i, ((derivative finBoolCubeAdd).coeff i).totalDegree ≤ a * N := by
    intro i
    by_cases h0 : (derivative finBoolCubeAdd).coeff i = 0
    · simp [h0]
    · rw [(derivative_coeff_isHomogeneous_mul_sub_one_sub h9 i).totalDegree h0]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤
      mulAddOnePowMul a N d * (1 + (Λ + N)) :=
    log_max_one_normMv a N d F hd finBoolCubeAdd (derivative finBoolCubeAdd) (Λ + N) (by positivity) h9
      ((natDegree_derivative_le _).trans (by rw [h9.natDegree_eq]; omega)) h11
      (fun i m => (x2 i m).trans (by linarith)) hH
  set r1 := MvPolynomial.eval ![0, 1] R
  set r2 := MvPolynomial.eval ![z 0, z 2] R
  have h14 : ∀ g : Fin 2 → 𝓞 F, MvPolynomial.eval (algebraMap (𝓞 F) F ∘ g)
      (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd))) =
      algebraMap (𝓞 F) F (MvPolynomial.eval g R) := fun g => by rw [h10, MvPolynomial.map_eval]
  have h15 : r1 ≠ 0 := fun h => x5 <| by
    rw [show ![(0 : F), 1] = algebraMap (𝓞 F) F ∘ ![0, 1] by ext i; fin_cases i <;> simp, h14]
    exact (map_eq_zero_iff _ hinj).2 h
  have h16 : r2 ≠ 0 := fun h => hxz <| by
    rw [show ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] = algebraMap (𝓞 F) F ∘ ![z 0, z 2] by
      ext i; fin_cases i <;> rfl, h14]
    exact (map_eq_zero_iff _ hinj).2 h
  set E := E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 *
    (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))) with hE
  refine ⟨E, ?_, dvd_mul_right _ _, ?_, ?_⟩
  · simp only [hE, mul_ne_zero_iff, Algebra.norm_ne_zero_iff]
    exact ⟨h8, hx0, hm0, h15, h16⟩
  ·
    have hnorm : ∀ u : 𝓞 F, Arithmetic2.logPlus (Algebra.norm ℤ u) ≤ d * Real.log (max 1 (house (u : F))) :=
      fun u => hd ▸ logPlus_norm_le_finrank u
    have x6 := log_max_one_eval hRh hB ![0, 1] (L := 0) fun i => by
      fin_cases i <;> simp [zero_eq_zero3, one_eq_one]
    have x7 := log_max_one_eval hRh hB ![z 0, z 2] fun i => by fin_cases i <;> assumption
    have h17 : Real.log ((D : ℝ) + 1) ≤ D := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (D : ℝ) + 1 by positivity)]
    have h18 : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        calc D ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have h19 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hc0 : (0 : ℝ) ≤ mulAddOnePowMul a N d := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have h20 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hsplit : Arithmetic2.logPlus E ≤ Arithmetic2.logPlus E₃ + (Arithmetic2.logPlus (Algebra.norm ℤ (z 0)) + (Arithmetic2.logPlus (Algebra.norm
        ℤ m0) +
        (Arithmetic2.logPlus (Algebra.norm ℤ r1) + Arithmetic2.logPlus (Algebra.norm ℤ r2)))) := by
      linarith [logPlus_mul_le_logPlus2 E₃ (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 *
        (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))), logPlus_mul_le_logPlus2 (Algebra.norm ℤ (z 0))
        (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)),
        logPlus_mul_le_logPlus2 (Algebra.norm ℤ m0) (Algebra.norm ℤ r1 * Algebra.norm ℤ r2),
        logPlus_mul_le_logPlus2 (Algebra.norm ℤ r1) (Algebra.norm ℤ r2)]
    have h22 : ((mulOneAdd mulAddOnePowMul a N d : ℕ) : ℝ) =
        d * (1 + 4 * D + 2 * (mulAddOnePowMul a N d * (N + 1))) := by
      simp only [mulOneAdd, hD]
      push_cast
      ring
    rw [h22]
    have g1 := mul_le_mul_of_nonneg_left x4 h19
    have g2 := mul_le_mul_of_nonneg_left x3 h19
    have x8 := mul_le_mul_of_nonneg_left x6 h19
    have x9 := mul_le_mul_of_nonneg_left x7 h19
    have s1 : (d : ℝ) * (D * L) ≤ d * (a * N ^ 2 * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h18 hL) h19
    have s2 : (d : ℝ) * (mulAddOnePowMul a N d * (1 + (Λ + N))) ≤
        d * (mulAddOnePowMul a N d * ((N + 1) * (1 + Λ))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc0) h19
      nlinarith
    have t1 : 0 ≤ (d : ℝ) * D * Λ := by positivity
    have t2 : (d : ℝ) * Real.log (D + 1) ≤ d * D := mul_le_mul_of_nonneg_left h17 h19
    have h24 : 0 ≤ (d : ℝ) * L := by positivity
    have h25 : 0 ≤ (d : ℝ) * (a * N ^ 2 * L) := by positivity
    have h26 : 0 ≤ (d : ℝ) * D := by positivity
    linarith [hnorm (z 0), hnorm m0, hnorm r1, hnorm r2]
  · intro p _ σ x10
    have hnd : ∀ u : 𝓞 F, Algebra.norm ℤ u ∣ E → field10 (σ u) ≠ 0 :=
      fun u hu => field_ne_zero σ u fun h => x10 (h.trans hu)
    have h27 : ∀ g : Fin 2 → 𝓞 F, MvPolynomial.eval (field10.comp σ ∘ g)
        (eq52 (mapFieldTheorem σ finBoolCubeAdd) (derivative (mapFieldTheorem σ finBoolCubeAdd))) =
        field10.comp σ (MvPolynomial.eval g R) := by
      intro g
      rw [mapField_eq_map_comp, Polynomial.derivative_map]
      change MvPolynomial.eval _ (normMvPolynomialFinTheoremCommRing _ _) = _
      rw [← map_normMv_eq_normMv _ _ _ finBoolCubeAdd _ h9.monic, MvPolynomial.map_eval]
    have h28 : Algebra.norm ℤ r1 ∣ E := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _) _
    have h29 : Algebra.norm ℤ r2 ∣ E := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _) _
    refine ⟨monicNat_map h9 σ, ?_, ?_, hnd _ (dvd_mul_of_dvd_right (dvd_mul_right _ _) _),
      hnd _ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _), fun q => ?_⟩
    · rw [show ![(0 : Fbar p), 1] = field10.comp σ ∘ ![0, 1]
        by ext i; fin_cases i <;> simp, h27]
      exact hnd r1 h28
    · rw [show ![field10 (σ (z 0)), field10 (σ (z 2))] = field10.comp σ ∘ ![z 0, z
        2] by
        ext i; fin_cases i <;> rfl, h27]
      exact hnd r2 h29
    · have h := MvPolynomial.map_eval σ z (eval₂RenameZeroSubMul finBoolCubeAdd m0 q)
      rw [hrel q, map_zero] at h
      rw [eval₂RenameZeroSubMul_map_eq_map]
      exact h.symm

end ExplicitBounds2.Curves
