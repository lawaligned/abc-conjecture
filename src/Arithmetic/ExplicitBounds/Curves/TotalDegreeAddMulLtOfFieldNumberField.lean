import Arithmetic.ExplicitBounds.Curves.LogMaxOneNormMv
import Arithmetic.ExplicitBounds.MapAlgebraMapRankLe
import Arithmetic.ExplicitBounds.EqGtAddCases
import Arithmetic.ExplicitBounds.LogPlusMulLeLogPlus

noncomputable section

namespace ExplicitBounds2.Curves

open NumberField Polynomial Module CoreLib Arithmetic2 Arithmetic2.D CoreLib.JetTheory.Jet
open CoreLib.ModP (Fbar)

section

def mulSubOneAddMul (a N : ℕ) : ℕ := N * (a * N - 1) + N * (a * (N - 1))

def mulMulSubAdd (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (2 * mulSubOneAddMul a N + 2) * (cr a N d * (a * N + N + a + 6) + 2 * mulSubOneAddMul a N + 3)

end

section Struct23
variable {F : Type} [Field F] [NumberField F]

private theorem log_max_one_derivative {a N : ℕ} {finBoolCubeAdd : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : MonicNatDegree_eqNatDegree a N finBoolCubeAdd) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h6 : ∀ i m, Real.log (max 1 (house (((finBoolCubeAdd.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ)
    (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((derivative finBoolCubeAdd).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
  rw [derivative_coeff_eq_add, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · have hN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    have hi1 := log_max_one_le3 (F           := F) (i + 1)
    push_cast at hi1 ⊢
    linarith [log_max_one_mul ((i : F)       + 1) (((finBoolCubeAdd.coeff (i + 1)).coeff m : 𝓞 F) : F),
      h6 (i + 1) m]
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
        (show finBoolCubeAdd.natDegree < i + 1 by rw [hG.natDegree_eq]; omega), zero_eq_zero3]
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

private theorem log_max_one_mulSum {a N : ℕ}
    {finBoolCubeAdd : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MonicNatDegree_eqNatDegree a N finBoolCubeAdd) (ha : 1 ≤ a) {α β : 𝓞
             F}
    {lam : MvPolynomial (Fin 2) (𝓞 F)} (isHomogeneousSubOne2 : lam.IsHomogeneous (a - 1)) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h6 : ∀ i m, Real.log (max 1 (house (((finBoolCubeAdd.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (hα : Real.log (max 1 (house ((α : 𝓞 F) : F))) ≤ Λ)
    (hβ : Real.log (max 1 (house ((β : 𝓞 F) : F))) ≤ Λ)
    (hl : ∀ m, Real.log (max 1 (house ((lam.coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((mulSumMemZeroAddMul finBoolCubeAdd α β lam).coeff i).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + (a * N + N + a + 4 : ℕ) := by
  have h9 : 0 ≤ 2 * Λ + ((a : ℝ) * N + N + a) := by positivity
  have hT : ∀ (k : Fin 2) (γ : 𝓞 F), Real.log (max 1 (house ((γ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house (((MvPolynomial.C γ * MvPolynomial.pderiv k (finBoolCubeAdd.coeff i)).coeff m :
        𝓞 F) : F))) ≤ 2 * Λ + ((a : ℝ) * N + N + a) := by
    intro k γ hγ
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]
    by_cases hc : (finBoolCubeAdd.coeff i).coeff (m + Finsupp.single k 1) = 0
    · rw [hc, zero_mul, mul_zero, log_max_one_zero]
      exact h9
    have h10 := zero_add_one_le2 hG i (MvPolynomial.mem_support_iff.2 hc)
    have h11 : ((m k : ℕ) : ℝ) + 1 ≤ a * N := by
      norm_cast
      fin_cases k <;> simp at h10 ⊢ <;> omega
    have h8 := log_max_one_le3 (F := F) (m k + 1)
    push_cast at h8 ⊢
    linarith [log_max_one_mul (γ : F)
        ((((finBoolCubeAdd.coeff i).coeff (m + Finsupp.single k 1) : 𝓞 F) : F) * ((m k : F) + 1)),
      log_max_one_mul (((finBoolCubeAdd.coeff i).coeff (m + Finsupp.single k 1) : 𝓞 F) : F) ((m k : F) + 1),
      h6 i (m + Finsupp.single k 1)]
  have hL : Real.log (max 1 (house (((lam * (finBoolCubeAdd.coeff (i + 1) *
      ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1))).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + ((a : ℝ) * N + N + a) + 2 := by
    have hcard : (lam.support.card : ℝ) ≤ a := by
      have := card_le_add_one2 (isHomogeneousSubOne2.map (algebraMap (𝓞 F) F))
      rw [MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (𝓞 F) F)] at this
      exact_mod_cast (show lam.support.card ≤ a by omega)
    rw [show ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) by simp,
      ← MvPolynomial.support_sum_monomial_coeff lam, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hs := log_max_one_sum lam.support (fun v => (((MvPolynomial.monomial v (lam.coeff v) *
      (finBoolCubeAdd.coeff (i + 1) * MvPolynomial.C ((i : 𝓞 F) + 1))).coeff m : 𝓞 F) : F))
      (b := 2 * Λ + N) (by positivity) (fun v _ => ?_)
    · have : (0 : ℝ) ≤ a * N := by positivity
      push_cast at hs ⊢
      linarith
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with fn94
    · rw [mul_comm (finBoolCubeAdd.coeff (i + 1)), MvPolynomial.coeff_C_mul]
      by_cases hi : i + 1 ≤ N
      · have hN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        have hi1 := log_max_one_le3 (F           := F) (i + 1)
        push_cast at hi1 ⊢
        linarith [log_max_one_mul ((lam.coeff    v : 𝓞 F) : F)
            (((i : F) + 1) * (((finBoolCubeAdd.coeff (i + 1)).coeff (m - v) : 𝓞 F) : F)),
          log_max_one_mul ((i : F) + 1) (((finBoolCubeAdd.coeff (i + 1)).coeff (m - v) : 𝓞 F) : F),
          hl v, h6 (i + 1) (m - v)]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
          (show finBoolCubeAdd.natDegree < i + 1 by rw [hG.natDegree_eq]; omega), zero_eq_zero3]
        linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    · rw [log_max_one_zero]
      positivity
  have h0 := hT 0 α hα
  have h1 := hT 1 β hβ
  rw [mulSum_coeff_eq_mul]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  push_cast at h0 h1 hL ⊢
  have := log_max_one_add_le_add (by positivity) (log_max_one_add_le_add h9 h0 h1) hL
  linarith

end Struct23

private theorem map_normMv_eq_map {F K : Type} [Field F] [NumberField F] [Field K]
    (f : 𝓞 F →+* K) {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : G.Monic)
    (H : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    MvPolynomial.map f (normMvPolynomialFinTheoremCommRing G H) =
      eq52 (G.map (MvPolynomial.map f)) (H.map (MvPolynomial.map f)) :=
  map_normMv_eq_normMv _ _ f G H hG

theorem totalDegree_add_mul_lt_of_field_numberField :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (finBoolCubeAdd : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (p3 : MvPolynomial (Fin 2) (𝓞 F)) (Λ :
      ℝ), 0 ≤ Λ →
      MonicNatDegree_eqNatDegree a N finBoolCubeAdd → Data2 a N (mapAlgebraMapAbbrev finBoolCubeAdd) (α₁ : F) (β₁ : F) (p3.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((finBoolCubeAdd.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ
        →
      (∀ m, Real.log (max 1 (house ((p3.coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ Arithmetic2.logPlus E ≤ (mulMulSubAdd mulAddOnePowMul) a N d * (1 + Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (Fbar p)), ¬ (p : ℤ) ∣ E →
            mulAddOneMulDef a N d < p →
          ∀ h : mvPolynomialFinSection (Fbar p), h ∣ eq52 (mapFieldTheorem σ finBoolCubeAdd) (derivative (mapFieldTheorem σ finBoolCubeAdd)) →
            h ∣ eq52 (mapFieldTheorem σ finBoolCubeAdd) (mulVarWtZero (mapFieldTheorem σ finBoolCubeAdd) (field10 (σ α₁)) (field10 (σ
                β₁)) (p3.map
              (field10.comp σ))) →
            h.totalDegree + 2 * N < a * N * (N - 1) := by
  intro a N d F _ _ hd finBoolCubeAdd α₁ β₁ p3 Λ hΛ h9 x2 x3 h6 x4 x5 x6
  classical
  set cr := mulAddOnePowMul a N d
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  set Δ := normMvPolynomialFinTheoremCommRing finBoolCubeAdd (derivative finBoolCubeAdd)
  set Φ := normMvPolynomialFinTheoremCommRing finBoolCubeAdd (mulSumMemZeroAddMul finBoolCubeAdd α₁ β₁ p3)
  have h10 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f Δ =
      eq52 (finBoolCubeAdd.map (MvPolynomial.map f)) (derivative (finBoolCubeAdd.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [map_normMv_eq_map f h9.monic, Polynomial.derivative_map]
  have h11 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f Φ =
      eq52 (finBoolCubeAdd.map (MvPolynomial.map f))
        (mulVarWtZero (finBoolCubeAdd.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f p3)) := by
    intro K _ f
    rw [map_normMv_eq_map f h9.monic, mulSum_map_eq_mulSum]
    rfl
  have x7 := h10 F (algebraMap (𝓞 F) F)
  have x8 := h11 F (algebraMap (𝓞 F) F)
  have h14 := hD ▸ derivative_isHomogeneous_mul_sub x2.form
  have x9 := he ▸ mulVar_isHomogeneous_mul_sub x2.form x2.a1 x2.isHomogeneousSubOne2 (α₁ : F) (β₁ : F)
  have h15 : Δ.IsHomogeneous D := isHomogeneous hinj (x7 ▸ h14)
  have h16 : Φ.IsHomogeneous e := isHomogeneous hinj (x8 ▸ x9)
  have isHomogeneousSubOne2 : p3.IsHomogeneous (a - 1) := isHomogeneous hinj x2.isHomogeneousSubOne2
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ)
  have h17 : 0 ≤ L := by positivity
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  have h18 : ∀ i m, Real.log (max 1 (house (((finBoolCubeAdd.coeff i).coeff m : 𝓞 F) : F))) ≤ L :=
    fun i m => by linarith [h6 i m]
  have h19 := log_max_one_normMv a N d F hd finBoolCubeAdd (derivative finBoolCubeAdd) L h17 h9
    ((Polynomial.natDegree_derivative_le finBoolCubeAdd).trans (by rw [h9.natDegree_eq]; omega))
    (fun i => (derivative_coeff_isHomogeneous_mul_sub_one_sub h9 i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left a (Nat.sub_le N 1))))
    h18 (fun i m => by linarith [log_max_one_derivative h9 hΛ h6 i m])
  have h20 := log_max_one_normMv a N d F hd finBoolCubeAdd (mulSumMemZeroAddMul finBoolCubeAdd α₁ β₁ p3) L
    h17 h9
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi =>
      mulSum_coeff_eq_zero h9 hi.le)
    (fun i => (mulSum_coeff_isHomogeneous_mul h9 x2.a1 isHomogeneousSubOne2 α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    h18 (fun i m => log_max_one_mulSum h9 x2.a1 isHomogeneousSubOne2 hΛ h6 x4 x5 x6 i m)
  set l : ℝ := (cr : ℝ) * (1 + L)
  have h22 : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((ExplicitBounds2.aevalOne P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := aevalOne_coeff_eq_coeff hP k
    exact hm ▸ hb m
  set A := eqGtAddCases e D (ExplicitBounds2.aevalOne Δ) (ExplicitBounds2.aevalOne Φ)
  have h24 : ∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [A, eqGtAddCases, Matrix.of_apply, addCasesFinEq, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h15 h19 _
      · rw [log_max_one_zero]
        exact h22
    | right j =>
      simp only [A, eqGtAddCases, Matrix.of_apply, addCasesFinEq, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h16 h20 _
      · rw [log_max_one_zero]
        exact h22
  obtain ⟨E₁, x10, h25, x11⟩ := map_algebraMap_rank_le d F hd (e + D) (e + D) A l h22 h24
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (ExplicitBounds2.aevalOne Δ).coeff D
  obtain ⟨E₂, x12, h26, x13⟩ :=
    map_algebraMap_rank_le d F hd 1 1 A₀ l h22 (fun _ _ => hentry _ _ h15 h19 D)
  refine ⟨E₁ * E₂, mul_ne_zero x10 x12, ?_, ?_⟩
  ·
    have hS : mulSubOneAddMul a N = e + D := by rw [mulSubOneAddMul, he, hD]
    set C : ℝ := (cr : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2)
    have h27 : l ≤ C * (1 + Λ) := by
      have : (1 : ℝ) + L ≤ (((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ) := by nlinarith
      calc l ≤ (cr : ℝ) * ((((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ)) :=
          mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
        _ = C * (1 + Λ) := by ring
    have h28 : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
    have h29 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤
        (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1 by positivity)
      nlinarith
    have h30 : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤
        (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by
        positivity)
      push_cast at this ⊢
      nlinarith
    have h1 : Arithmetic2.logPlus E₁ ≤ (d : ℝ) * (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      h25.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have h2 : Arithmetic2.logPlus E₂ ≤ (d : ℝ) * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      h26.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hG : ((mulMulSubAdd mulAddOnePowMul a N d : ℕ) : ℝ) = (d : ℝ) *
        (2 * ((e + D : ℕ) : ℝ) + 2) * (C + 2 * ((e + D : ℕ) : ℝ) + 3) := by
      simp only [mulMulSubAdd, hS, C, cr]
      push_cast
      ring
    calc Arithmetic2.logPlus (E₁ * E₂) ≤ Arithmetic2.logPlus E₁ + Arithmetic2.logPlus E₂ := logPlus_mul_le_logPlus2 _ _
      _ ≤ _ := add_le_add h1 h2
      _ = ((mulMulSubAdd mulAddOnePowMul a N d : ℕ) : ℝ) * (1 + Λ) := by
        rw [hG]
        push_cast
        ring
  ·
    intro p _ σ x14 _ h h33 h34
    set φp : 𝓞 F →+* Fbar p := field10.comp σ
    have h35 : ∀ E : ℤ, E ∣ E₁ * E₂ → (E : Fbar p) ≠ 0 := fun E hE h0 =>
      x14 (((CharP.intCast_eq_zero_iff (Fbar p) p E).1 h0).trans hE)
    have h36 : MvPolynomial.map φp Δ = eq52 (mapFieldTheorem σ finBoolCubeAdd) (derivative (mapFieldTheorem σ finBoolCubeAdd)) := by
      rw [mapField_eq_map_comp]
      exact h10 (Fbar p) φp
    have h37 : MvPolynomial.map φp Φ = eq52 (mapFieldTheorem σ finBoolCubeAdd)
        (mulVarWtZero (mapFieldTheorem σ finBoolCubeAdd) (field10 (σ α₁)) (field10 (σ β₁)) (p3.map
                 (field10.comp σ))) := by
      rw [mapField_eq_map_comp]
      exact h11 (Fbar p) φp
    rw [← h36] at h33
    rw [← h37] at h34
    have h38 := h15.map φp
    have x15 := h16.map φp
    have hcF : (ExplicitBounds2.aevalOne (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd)))).coeff D ≠
        0 := by
      rwa [← eval_zero_one_eq_aevalOne_coeff h14]
    have h39 : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp Δ) ≠ 0 := by
      rw [eval_zero_one_eq_aevalOne_coeff h38, ← aevalOne_map_eq_aevalOne_map, Polynomial.coeff_map]
      intro h0
      have hr := x13 (Fbar p) φp (h35 E₂ (dvd_mul_left _ _))
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [A₀, h0]
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        refine isUnit_iff_ne_zero.2 ?_
        simpa [A₀, ← Polynomial.coeff_map, aevalOne_map_eq_aevalOne_map, x7] using hcF
      rw [hz, Matrix.rank_zero, Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have h40 : ExplicitBounds2.aevalOne (MvPolynomial.map φp Δ) ≠ 0 := by
      intro h0
      apply h39
      rw [eval_zero_one_eq_aevalOne_coeff h38, h0, Polynomial.coeff_zero]
    have h8 := totalDegree_le_aevalOne_natDegree h38 h39 h33
    have hD1 := natDegree_add_eqGt_rank (e := e)
      ((aevalOne_natDegree_le_totalDegree _).trans h38.totalDegree_le) h40
      ((aevalOne_natDegree_le_totalDegree _).trans x15.totalDegree_le) (map_dvd ExplicitBounds2.aevalOne h33)
      (map_dvd ExplicitBounds2.aevalOne h34)
    have h41 : A.map φp = eqGtAddCases e D (ExplicitBounds2.aevalOne (MvPolynomial.map φp Δ))
        (ExplicitBounds2.aevalOne (MvPolynomial.map φp Φ)) := by
      rw [eqGt_map_eq_eqGt, aevalOne_map_eq_aevalOne_map, aevalOne_map_eq_aevalOne_map]
    have hAF : A.map (algebraMap (𝓞 F) F) = eqGtAddCases e D
        (ExplicitBounds2.aevalOne (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd))))
        (ExplicitBounds2.aevalOne (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (mulVarWtZero (mapAlgebraMapAbbrev finBoolCubeAdd) (α₁ : F) (β₁ : F)
          (p3.map (algebraMap (𝓞 F) F))))) := by
      rw [eqGt_map_eq_eqGt, aevalOne_map_eq_aevalOne_map, aevalOne_map_eq_aevalOne_map, x7, x8]
    have h42 : ExplicitBounds2.aevalOne (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd))) ≠ 0 :=
      fun h0 => hcF (by rw [h0, Polynomial.coeff_zero])
    have x16 := add_le_gcd_natDegree (e := e)
      (Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        ((aevalOne_natDegree_le_totalDegree _).trans h14.totalDegree_le) hcF) h42
      ((aevalOne_natDegree_le_totalDegree _).trans x9.totalDegree_le)
    have hC := gcd_aevalOne_natDegree_add h14 x9 x2.R h42
    have hrank := x11 (Fbar p) φp (h35 E₁ (dvd_mul_right _ _))
    rw [h41, hAF] at hrank
    omega

end ExplicitBounds2.Curves
