import Arithmetic.ExplicitBounds.CurveHeights.MulAddCurveHeights2Section

noncomputable section
namespace ExplicitBounds2.CurveHeights2
open Arithmetic2
open NumberField Polynomial _root_.ExplicitBounds2.Curves

theorem fieldNumber_mulAdd2 : FieldNumberFieldFinrank23 mulAddDefMulAdd := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst h6 hJt
  rw [← zero_add Q] at h6
  obtain ⟨x2, hX1, hXD, x3⟩ := one_le_and_one_of_field_numberField a N d F hd G α β lam hD s t hst
  have hc1 := (add_one_le_addOne (Curves.addMulAddOneTheorem
      (Curves.mulOneAddOneAdd Curves.mulAddOnePowMul)
    Curves.mulAddPowTheoremOne) (Curves.addTheoremField
        (Curves.mulMulSubAdd Curves.mulAddOnePowMul) Curves.mulAddOne5)
    (Curves.mulOneAdd Curves.mulAddOnePowMul) a N d 0 Q).2.2.2.1
  have hcR : (Curves.addMulAddOneTheorem (Curves.mulOneAddOneAdd Curves.mulAddOnePowMul)
      Curves.mulAddPowTheoremOne a N d : ℝ) *
      oneAddSumMem G α β lam < AbcStatement2.ht t :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hc1) (by linarith)).trans h6
  rcases x3 with x4 | ⟨finBoolCubeAdd, α₁, β₁, x5, m0, z, x6, x7, x8, x9, x10, x11, x12, x13, hz,
    hlo, x14, hm0, x15, x16, hxz⟩
  · linarith
  obtain ⟨E₃, x17, x18, h8⟩ := struct_mapField_finBool_field a N d F hd finBoolCubeAdd α₁ β₁ x5 _
    (by positivity) x6 x7 x16 x8 x9 x10 x11
  set c1 := Curves.addMulAddOneTheorem (Curves.mulOneAddOneAdd Curves.mulAddOnePowMul)
      Curves.mulAddPowTheoremOne
  have hΛ : 0 ≤ (c1 a N d : ℝ) * oneAddSumMem G α β lam := by positivity
  have h9 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤
      AbcStatement2.ht t + c1 a N d * oneAddSumMem G α β lam := by simpa [Curves.oneAbbrevFin] using hz 0
  have h10 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
      AbcStatement2.ht t + c1 a N d * oneAddSumMem G α β lam := by simpa [Curves.oneAbbrevFin] using hz 2
  obtain ⟨E, x19, x20, x21, x22⟩ := monicNat_map_and_eval a N d F hd finBoolCubeAdd m0 z E₃ _ _ hΛ
    (by linarith) x17 x6 x8 x12 h9 h10 hm0 x15 x16 hxz fun q => (x13 q).2.2
  obtain ⟨x23, -, x24, x25, x26, x27, x28, x29, x30, x31, x32⟩ :=
    zero_lt_mul_max c1 (Curves.addTheoremField (Curves.mulMulSubAdd Curves.mulAddOnePowMul) Curves.mulAddOne5)
      (Curves.mulOneAdd Curves.mulAddOnePowMul) a N d 0 Q hD.a1 hD.N2 x2 _ _ _
          (logPlus E) hX1 h6 hlo x14
      (by linarith)
  have h11 : (J₀ : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) * AbcStatement2.ht t :=
    hJt.trans (le_mul_of_one_le_left ((Nat.cast_nonneg J₀).trans hJt)
      (by exact_mod_cast (by omega : 1 ≤ 10 * max a d)))
  generalize ((10 * max a d : ℕ) : ℝ) * AbcStatement2.ht t = J at *
  generalize (AbcStatement2.ht t + c1 a N d * oneAddSumMem G α β lam) / J = τ at *
  refine ⟨J, finBoolCubeAdd, m0, z, τ, E, h11, (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)).trans x24,
    x26, fun l => ⟨?_, ?_⟩, fun i => ⟨(x13 i).1, fun m => ?_, (x13 i).2.2⟩, x30, x31, x19, x32,
    fun p _ σ x33 hkp => ?_⟩
  · exact (hz l).trans_eq (by linear_combination (-(Curves.oneAbbrevFin a l)) * x27)
  · fin_cases l <;> simp [Curves.oneAbbrevFin] <;> linarith
  · exact (mul_le_mul_of_nonneg_left ((x13 i).2.1 m) (Nat.cast_nonneg Q)).trans x25
  · obtain ⟨h14, x34, x35, hx', hm', x36⟩ := x22 p σ x33
    exact ⟨_, _, _, h14, h8 p σ (fun h => x33 (h.trans x20)) hkp, x34, x35, hx', hm', x36⟩

end ExplicitBounds2.CurveHeights2
