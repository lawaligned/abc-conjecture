import Arithmetic.ExplicitBounds.Curves.TotalDegreeAddMulLtOfFieldNumberField
import Arithmetic.ExplicitBounds.Curves.LogMaxOneCoeffOne
import Arithmetic.ExplicitBounds.Curves.DerivativeNeZeroAnd
import Arithmetic.ExplicitBounds.Curves.SumMemRange

noncomputable section

namespace ExplicitBounds2.Curves

open NumberField Polynomial CoreLib Arithmetic2 Arithmetic2.D
open CoreLib.ModP (Fbar)

def mulAddOne5 (a N d : ℕ) : ℕ :=
  d * ((3 * N + 1) * (3 * a * N + 1) + subOneAddOneMul a N) *
      (mulAddOne2 a N + (3 * N + 1) * (3 * a * N + 1) + subOneAddOneMul a N + 3) +
    d * ((2 * N + 1) * (2 * a * N + 1) + subOneAdd2 a N) *
      (mulAddOne2 a N + (2 * N + 1) * (2 * a * N + 1) + subOneAdd2 a N + 3)

private theorem le_mulAdd3 {a N d : ℕ} (ha : 1 ≤ a) : N ≤ mulAddOneMulDef a N d := by
  have : N ≤ a ^ 2 * N ^ 4 :=
    (Nat.le_self_pow (by norm_num) N).trans (Nat.le_mul_of_pos_left _ (by positivity))
  unfold mulAddOneMulDef addMulPow
  nlinarith

private theorem mul_add_mul_add_log_add_log (d m n C : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1)) ≤
      ((d * (m + n) * (C + m + n + 3) : ℕ) : ℝ) * (1 + Λ) := by
  have h1 : Real.log C ≤ C := Real.log_le_self (by positivity)
  have h2 : Real.log ((m : ℝ) + n + 1) ≤ (m : ℝ) + n + 1 := Real.log_le_self (by positivity)
  have h3 : (0 : ℝ) ≤ ((C : ℝ) + m + n + 1) * Λ := by positivity
  push_cast
  rw [mul_assoc ((d : ℝ) * _)]
  gcongr
  nlinarith

theorem irreducible_mapField_finBool :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (finBoolCubeAdd : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (p3 : MvPolynomial (Fin 2) (𝓞 F))
      (Λ : ℝ), 0 ≤ Λ →
      MonicNatDegree_eqNatDegree a N finBoolCubeAdd → Data2 a N (mapAlgebraMapAbbrev finBoolCubeAdd) (α₁ : F) (β₁ : F) (p3.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((finBoolCubeAdd.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ Arithmetic2.logPlus E ≤ mulAddOne5 a N d * (1 + Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (Fbar p)), ¬ (p : ℤ) ∣ E →
            mulAddOneMulDef a N d < p →
          Irreducible (mapFieldTheorem σ finBoolCubeAdd) := by
  intro a N d F _ _ hd finBoolCubeAdd α₁ β₁ p3 Λ hΛ h6 x2 _ x3
  have hN1 : 1 ≤ N := by have := x2.N2; omega
  have hC : 1 ≤ mulAddOne2 a N := Nat.succ_le_of_lt (by unfold mulAddOne2; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (mulAddOne2 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ mulAddOne2 a N); linarith
  obtain ⟨x5, x6⟩ := log_max_one_coeffOne a N F finBoolCubeAdd Λ hΛ h6 x3
  obtain ⟨x7, x8, h8, x9⟩ := map_algebraMap_rank_le d F hd _ _
    (coeffOneAddCasesMotiveEqGt a N (mapAevalOne finBoolCubeAdd)) _ hl x5
  obtain ⟨x10, x11, h9, x12⟩ := map_algebraMap_rank_le d F hd _ _
    (coeffOneAddCasesMotive a N (mapAevalOne finBoolCubeAdd)) _ hl x6
  have c3 : Covec a N (mapAlgebraMapAbbrev finBoolCubeAdd) := covec_map h6 (algebraMap (𝓞 F) F)
  have h10 : (mapAevalOne finBoolCubeAdd).map (mapRingHom (algebraMap (𝓞 F) F)) =
      Curves.aevalOne (mapAlgebraMapAbbrev finBoolCubeAdd) := (mapAeval_map_eq_mapAeval _ finBoolCubeAdd).symm
  obtain ⟨x13, x14, hbF, -⟩ := aevalOne_monic_and_aevalOne c3
  have hirr := irreducible_aevalOne (covec_map2 (algebraMap F (AlgebraicClosure F)) c3)
      x2.irreducibleMapAlgebraMapAlgebraicClosure
  rw [show Curves.aevalOne _ = _ from mapAeval_map_eq_mapAeval _ _] at hirr
  obtain ⟨x15, x16⟩ := natDegree_le_sub_one F N _ x13 x14 hN1 hirr
  obtain ⟨h11, -, h14, -⟩ := natDegree_sub_one_mul a N (𝓞 F) (mapAevalOne finBoolCubeAdd) F
    (algebraMap (𝓞 F) F) hN1 (by rw [h10]; exact hbF)
  rw [h10] at h11 h14
  have x17 := h11 fun u w hu _ hR => x15 u w hu.1 hR
  have x18 := h14 fun x y _ hy hxy => x16 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨x7 * x10, mul_ne_zero x8 x11, ?_, fun p _ σ x4 hkp => ?_⟩
  · calc Arithmetic2.logPlus (x7 * x10) ≤ Arithmetic2.logPlus x7 + Arithmetic2.logPlus x10 := logPlus_mul_le_logPlus2 _ _
      _ ≤ _ := add_le_add (h8.trans (mul_add_mul_add_log_add_log _ _ _ _ Λ hΛ))
          (h9.trans (mul_add_mul_add_log_add_log _ _ _ _ Λ hΛ))
      _ = (mulAddOne5 a N d : ℝ) * (1 + Λ) := by unfold mulAddOne5; push_cast; ring
  have x19 (E : ℤ) (hE : ¬ (p : ℤ) ∣ E) : (E : Fbar p) ≠ 0 := fun h =>
    hE ((CharP.intCast_eq_zero_iff (Fbar p) p E).mp h)
  have rR := x9 (Fbar p) (field10.comp σ) (x19 x7 fun h => x4 (dvd_mul_of_dvd_left h x10))
  have eqCompToLinearMap := x12 (Fbar p) (field10.comp σ) (x19 x10 fun h => x4 (dvd_mul_of_dvd_right h x7))
  have c4 : Covec a N (mapFieldTheorem σ finBoolCubeAdd) := by rw [mapField_eq_map_comp]; exact covec_map h6 _
  have h15 : (mapAevalOne finBoolCubeAdd).map (mapRingHom (field10.comp σ)) = Curves.aevalOne
      (mapFieldTheorem σ finBoolCubeAdd) := by
    rw [mapField_eq_map_comp]; exact (mapAeval_map_eq_mapAeval _ finBoolCubeAdd).symm
  obtain ⟨-, hnp, h16, hwp⟩ := aevalOne_monic_and_aevalOne c4
  obtain ⟨-, h17, -, h18⟩ := natDegree_sub_one_mul a N (𝓞 F) (mapAevalOne finBoolCubeAdd) (Fbar p)
    (field10.comp σ) hN1 (by rw [h15]; exact h16)
  rw [h15] at h17 h18
  have h19 : N < p := (le_mulAdd3 x2.a1).trans_lt hkp
  by_contra hni
  rw [c4.monic.irreducible_iff_natDegree] at hni
  push Not at hni
  obtain ⟨f, g, hf, hg, hfg, x20, hg0⟩ := hni fun h1 => by
    have := c4.deg; rw [h1, natDegree_one] at this; omega
  obtain ⟨x21, x22⟩ := derivative_ne_zero_and (Fbar p) p a N _ (Curves.aevalOne f)
      (Curves.aevalOne g)
    (by rw [← hfg]; exact Polynomial.map_mul _) (hf.map _) (hg.map _)
    (by unfold Curves.aevalOne; rw [hf.natDegree_map]; omega)
    (by unfold Curves.aevalOne; rw [hg.natDegree_map]; omega)
    hnp h19 hwp
  rcases x22 with ⟨u, w, hu, hw, hR, x23⟩ | ⟨x, y, hx, hy, hxy, x23⟩
  · have := h17 x21 u w hu hw hR x23; omega
  · have := h18 x y hx hy hxy x23; omega

def addTheoremField (cg ci : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cg a N d + ci a N d

theorem struct_mapField_finBool_field :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (finBoolCubeAdd : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (p3 : MvPolynomial (Fin 2) (𝓞 F))
      (Λ : ℝ), 0 ≤ Λ →
      MonicNatDegree_eqNatDegree a N finBoolCubeAdd → Data2 a N (mapAlgebraMapAbbrev finBoolCubeAdd) (α₁ : F) (β₁ : F) (p3.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((finBoolCubeAdd.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
      (∀ m, Real.log (max 1 (house ((p3.coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ Arithmetic2.logPlus E ≤ (addTheoremField (mulMulSubAdd mulAddOnePowMul) mulAddOne5) a N d * (1 +
          Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (Fbar p)), ¬ (p : ℤ) ∣ E →
            mulAddOneMulDef a N d < p →
          Struct31 a N (mapFieldTheorem σ finBoolCubeAdd) (field10 (σ α₁)) (field10 (σ β₁)) (p3.map
              (field10.comp σ)) := by
  intro a N d F _ _ hd finBoolCubeAdd α₁ β₁ p3 Λ hΛ h6 x2 x5 x3 x6 x7 x8
  obtain ⟨x9, x10, x11, x12⟩ :=
    totalDegree_add_mul_lt_of_field_numberField a N d F hd finBoolCubeAdd α₁ β₁ p3 Λ hΛ h6 x2 x5 x3 x6 x7 x8
  obtain ⟨Ei, x13, x14, x15⟩ :=
    irreducible_mapField_finBool a N d F hd finBoolCubeAdd α₁ β₁ p3 Λ hΛ h6 x2 x5 x3
  refine ⟨x9 * Ei, mul_ne_zero x10 x13, ?_, fun p _ σ x4 hkp => ?_⟩
  · calc Arithmetic2.logPlus (x9 * Ei) ≤ Arithmetic2.logPlus x9 + Arithmetic2.logPlus Ei := logPlus_mul_le_logPlus2 _ _
      _ ≤ _ := add_le_add x11 x14
      _ = _ := by simp only [addTheoremField, Nat.cast_add]; ring
  have isHomogeneousSubOne2 : p3.IsHomogeneous (a - 1) :=
    isHomogeneous (IsFractionRing.injective (𝓞 F) F) x2.isHomogeneousSubOne2
  refine ⟨x2.a1, x2.N2, ?_, isHomogeneousSubOne2.map _, x15 p σ (fun h => x4 (dvd_mul_of_dvd_right h x9)) hkp,
    x12 p σ (fun h => x4 (dvd_mul_of_dvd_left h Ei)) hkp⟩
  rw [mapField_eq_map_comp]
  exact covec_map h6 _

end ExplicitBounds2.Curves
