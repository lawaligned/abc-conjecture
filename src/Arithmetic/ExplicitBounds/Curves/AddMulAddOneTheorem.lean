import Arithmetic.ExplicitBounds.Curves.AddTheoremField
import Arithmetic.ExplicitBounds.Curves.MonicNatMapAndEval
import Arithmetic.ExplicitBounds.Curves.LogMaxOneDerivativeFinBoolCoeffLe
import Arithmetic.ExplicitBounds.Curves.MulAddPowTheoremOne

noncomputable section

namespace ExplicitBounds2.Curves

open NumberField Polynomial Module CoreLib Arithmetic2 Arithmetic2.D CoreLib.JetTheory.Jet
open CoreLib.ModP (Fbar)

def addMulAddOneTheorem (cm f3 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cm a N d + f3 a N d * (cm a N d + 1)

private theorem one_add_log_abs {F : Type} [Field F] [NumberField F]
    (G : (mvPolynomialFinSection F)[X]) (α β : F) (lam : mvPolynomialFinSection F) :
    1 + Real.log |(discr F : ℝ)| ≤ oneAddSumMem G α β lam := by
  unfold oneAddSumMem
  linarith [zero_le_sumMem6 G, zero_le12 α, zero_le12 β, zero_le53 lam]

theorem one_le_and_one_of_field_numberField :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (mvPolynomialFinSection F)[X]) (α β : F) (lam : mvPolynomialFinSection F), Data2 a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
      1 ≤ d ∧ 1 ≤ oneAddSumMem G α β lam ∧ 1 + Real.log |(discr F : ℝ)| ≤ oneAddSumMem G α β lam ∧
      (AbcStatement2.ht t ≤ (addMulAddOneTheorem (mulOneAddOneAdd mulAddOnePowMul) mulAddPowTheoremOne) a N d *
        oneAddSumMem G α β lam ∨
       ∃ (finBoolCubeAdd : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (p3 : MvPolynomial (Fin 2) (𝓞 F))
         (m0 : 𝓞 F)
         (z : Fin 5 → 𝓞 F),
        MonicNatDegree_eqNatDegree a N finBoolCubeAdd ∧
        Data2 a N (mapAlgebraMapAbbrev finBoolCubeAdd) (α₁ : F) (β₁ : F) (p3.map (algebraMap (𝓞 F) F)) ∧
        (∀ i m, Real.log (max 1 (house (((finBoolCubeAdd.coeff i).coeff m : 𝓞 F) : F))) ≤ (addMulAddOneTheorem
          (mulOneAddOneAdd mulAddOnePowMul) mulAddPowTheoremOne) a N d * oneAddSumMem G α β lam) ∧
        Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ (addMulAddOneTheorem (mulOneAddOneAdd
          mulAddOnePowMul) mulAddPowTheoremOne) a N d * oneAddSumMem G α β lam ∧
        Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ (addMulAddOneTheorem (mulOneAddOneAdd
          mulAddOnePowMul) mulAddPowTheoremOne) a N d * oneAddSumMem G α β lam ∧
        (∀ m, Real.log (max 1 (house ((p3.coeff m : 𝓞 F) : F))) ≤ (addMulAddOneTheorem (mulOneAddOneAdd
          mulAddOnePowMul) mulAddPowTheoremOne) a N d * oneAddSumMem G α β lam) ∧
        Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ (addMulAddOneTheorem (mulOneAddOneAdd
          mulAddOnePowMul) mulAddPowTheoremOne) a N d * oneAddSumMem G α β lam ∧
        (∀ i, (eval₂RenameZeroSubMul finBoolCubeAdd m0 i).totalDegree ≤ mulAddOneMulDef a N d ∧
          (∀ m, Real.log (max 1 (house (((eval₂RenameZeroSubMul finBoolCubeAdd m0 i).coeff m : 𝓞 F) : F))) ≤
            (addMulAddOneTheorem (mulOneAddOneAdd mulAddOnePowMul) mulAddPowTheoremOne) a N d *
              oneAddSumMem G α β lam) ∧
          MvPolynomial.eval z (eval₂RenameZeroSubMul finBoolCubeAdd m0 i) = 0) ∧
        (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ oneAbbrevFin a l * (AbcStatement2.ht t +
          (addMulAddOneTheorem (mulOneAddOneAdd mulAddOnePowMul) mulAddPowTheoremOne) a N d * oneAddSumMem
            G α β lam)) ∧
        (d : ℝ) * (AbcStatement2.ht t - (addMulAddOneTheorem (mulOneAddOneAdd mulAddOnePowMul)
          mulAddPowTheoremOne) a N d * oneAddSumMem G α β lam) ≤ logPlus (Algebra.norm ℤ (z 0)) ∧
        logPlus (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (AbcStatement2.ht t + (addMulAddOneTheorem (mulOneAddOneAdd
          mulAddOnePowMul) mulAddPowTheoremOne) a N d * oneAddSumMem G α β lam) ∧
        m0 ≠ 0 ∧ z 0 ≠ 0 ∧
        MvPolynomial.eval ![0, 1] (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd))) ≠ 0 ∧
        MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative
          (mapAlgebraMapAbbrev finBoolCubeAdd))) ≠ 0) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have hX := one_add_log_abs G α β lam
  have hL := zero_le_log_abs_discr_abs F
  refine ⟨hd ▸ Module.finrank_pos, by linarith, hX, ?_⟩
  have h6 : (0 : ℝ) ≤ mulOneAddOneAdd mulAddOnePowMul a N d := Nat.cast_nonneg _
  have h14 : (0 : ℝ) ≤ mulAddPowTheoremOne a N d := Nat.cast_nonneg _
  have hc : (addMulAddOneTheorem (mulOneAddOneAdd mulAddOnePowMul) mulAddPowTheoremOne a N d : ℝ) =
      mulOneAddOneAdd mulAddOnePowMul a N d +
        mulAddPowTheoremOne a N d * (mulOneAddOneAdd mulAddOnePowMul a N d + 1) := by
    push_cast [addMulAddOneTheorem]
    ring
  rw [hc]
  rcases le_mulOne_mulAdd_mul a N d F hd G α β lam hD s t hst with x2 |
    ⟨finBoolCubeAdd, α₁, β₁, p3, s', t', x3, x4, x5, h8, h9, x6, x7, h1t, x12, hlo, x8, hw⟩
  · left
    have h1 : (0 : ℝ) ≤ mulOneAddOneAdd mulAddOnePowMul a N d + 1 := by linarith
    nlinarith [mul_nonneg (mul_nonneg h14 h1) (by linarith : (0 : ℝ) ≤ oneAddSumMem G α β lam)]
  right
  obtain ⟨m0, z, x9, hm0, hz, x13, h15, x14, x10, hxz⟩ :=
    eval₂RenameZeroSubMul_finBool_totalDegree_le a N d F hd finBoolCubeAdd s' t' _ (mul_nonneg h6 (by linarith)) hD.a1 hD.N2
      x3 x5 x7 h1t x12 hw
  generalize oneAddSumMem G α β lam = X at *
  generalize (mulOneAddOneAdd mulAddOnePowMul a N d : ℝ) = cm at *
  generalize (mulAddPowTheoremOne a N d : ℝ) = f3 at *
  have h10 : 0 ≤ X := by linarith
  have h16 : cm * X ≤ (cm + f3 * (cm + 1)) * X := by
    nlinarith [mul_nonneg (mul_nonneg h14 (by linarith : 0 ≤ cm + 1)) h10]
  have h17 : f3 * (1 + cm * X + Real.log |(discr F : ℝ)|) ≤ (cm + f3 * (cm + 1)) * X := by
    nlinarith [mul_nonneg h14 (sub_nonneg.2 hX), mul_nonneg h6 h10]
  have hqm : f3 * (1 + cm * X + Real.log |(discr F : ℝ)|) + cm * X ≤ (cm + f3 * (cm + 1)) * X := by
    nlinarith [mul_nonneg h14 (sub_nonneg.2 hX)]
  have h18 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨finBoolCubeAdd, α₁, β₁, p3, m0, z, x3, x4, fun i m => (x5 i m).trans h16, h8.trans h16,
    h9.trans h16, fun m => (x6 m).trans h16, hm0.trans h17,
    fun i => ⟨(x9 i).1, fun m => ((x9 i).2.1 m).trans h17, (x9 i).2.2⟩, fun l => ?_, ?_, ?_,
    x14, x10, x7, hxz⟩
  · have hwt : 0 ≤ oneAbbrevFin a l := by fin_cases l <;> simp [oneAbbrevFin]
    exact (hz l).trans (mul_le_mul_of_nonneg_left (by linarith) hwt)
  · exact (mul_le_mul_of_nonneg_left (by linarith) h18).trans x13
  · exact h15.trans (mul_le_mul_of_nonneg_left (by linarith) h18)

def addOneMulAdd (c1 f4 addMul2 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  (c1 a N d + 1) * (f4 a N d + addMul2 a N d + 1) * (4 * mulPowMulAdd a N + 4)

theorem add_one_le_addOne (c1 f4 addMul2 : ℕ → ℕ → ℕ → ℕ) (a N d J₀ Q : ℕ) :
    J₀ + 1 ≤ addOneMulAdd c1 f4 addMul2 a N d * (J₀ + Q + 1) ∧
    Q ≤ addOneMulAdd c1 f4 addMul2 a N d * (J₀ + Q + 1) ∧
    c1 a N d * Q ≤ addOneMulAdd c1 f4 addMul2 a N d * (J₀ + Q + 1) ∧
    c1 a N d + 1 ≤ addOneMulAdd c1 f4 addMul2 a N d * (J₀ + Q + 1) ∧
    (f4 a N d + addMul2 a N d) * (c1 a N d + 1) ≤ addOneMulAdd c1 f4 addMul2 a N d * (J₀ + Q + 1) ∧
    2 * (2 * mulPowMulAdd a N + 1) * c1 a N d ≤ addOneMulAdd c1 f4 addMul2 a N d * (J₀ + Q + 1) := by
  unfold addOneMulAdd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc J₀ + 1 ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc Q ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d * Q ≤ (c1 a N d + 1) * 1 * 1 * (J₀ + Q + 1) := by
          rw [mul_one, mul_one]
          exact Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d + 1 = (c1 a N d + 1) * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc (f4 a N d + addMul2 a N d) * (c1 a N d + 1)
        ≤ (c1 a N d + 1) * (f4 a N d + addMul2 a N d + 1) * 1 * 1 := by
          rw [mul_one, mul_one, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by gcongr <;> omega
  · calc 2 * (2 * mulPowMulAdd a N + 1) * c1 a N d ≤
          (c1 a N d + 1) * 1 * (4 * mulPowMulAdd a N + 4) * 1 := by
          nlinarith
      _ ≤ _ := by gcongr <;> omega

private theorem mul_max_le_mul {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    2 * (10 * max a d) ≤ d * mulAddOneMulDef a N d ∧
      1 + 4 * d * (a * N ^ 2 + 1) ≤ 10 * max a d * mulAddOneMulDef a N d := by
  unfold mulAddOneMulDef addMulPow
  have hu : a * N ^ 2 ≤ a ^ 2 * N ^ 4 :=
    Nat.mul_le_mul (Nat.le_self_pow two_ne_zero a) (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hau : a ≤ a * N ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hmax : max a d ≤ a + d := max_le (by omega) (by omega)
  have h14 : 1 ≤ max a d := le_trans ha (le_max_left a d)
  have hda : d ≤ a * d := Nat.le_mul_of_pos_left d ha
  constructor
  · calc 2 * (10 * max a d) ≤ 2 * (d + 1) * (100 * a + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (mulPowMulAdd a N + 100 * a ^ 2 * N ^         4 + 5) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ d * (2 * (d + 1) * (mulPowMulAdd a N + 100 * a ^ 2 *        N ^ 4 + 5)) :=
        Nat.le_mul_of_pos_left _ hd
  · calc 1 + 4 * d * (a * N ^ 2 + 1) ≤ 2 * (d + 1) * (100 * (a * N ^ 2) + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (mulPowMulAdd a N + 100 * a ^ 2 * N ^ 4 + 5) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ 10 * max a d * (2 * (d + 1) * (mulPowMulAdd a N + 100 * a ^ 2 * N ^ 4 +        5)) :=
          Nat.le_mul_of_pos_left _ (by omega)

theorem zero_lt_mul_max (c1 f4 addMul2 : ℕ → ℕ → ℕ → ℕ) :
    ∀ (a N d J₀ Q : ℕ), 1 ≤ a → 2 ≤ N → 1 ≤ d → ∀ (X h lx lE : ℝ), 1 ≤ X →
      ((addOneMulAdd c1 f4 addMul2 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * X < h →
      (d : ℝ) * (h - c1 a N d * X) ≤ lx → lx ≤ (d : ℝ) * (h + c1 a N d * X) →
      lE ≤ (f4 a N d : ℝ) * (1 + c1 a N d * X) + addMul2 a N d * (1 + c1 a N d * X) +
        2 * d * (a * N ^ 2 + 1) * (h + c1 a N d * X) →
      0 < (10 * max a d : ℕ) * h ∧ (J₀ : ℝ) ≤ (10 * max a d : ℕ) * h ∧ (Q : ℝ) * X ≤ (10 * max a d :
        ℕ) * h ∧
      (Q : ℝ) * (c1 a N d * X) ≤ (10 * max a d : ℕ) * h ∧
      0 ≤ (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * ((10 * max a d : ℕ) * h) = h + c1 a N d * X ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ≤ 1 / 5 ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * a ≤ 1 / 5 ∧
      lx ≤ (10 * max a d : ℕ) * h / 5 ∧
      (d * mulPowMulAdd a N * ((h + c1 a N d * X) / ((10 * max a d : ℕ) * h)) : ℝ) +
          1 / mulAddOneMulDef a N d ≤
        (mulPowMulAdd a N + 1 : ℕ) * (lx / ((10 * max a d : ℕ) * h)) ∧
      lE ≤ mulAddOneMulDef a N d * ((10 * max a d : ℕ) * h) := by
  intro a N d J₀ Q ha hN hd X h lx lE hX h11 hlo x8 x11
  obtain ⟨x12, x13, x14, field103, x15, x16⟩ := add_one_le_addOne c1 f4 addMul2 a N d J₀ Q
  obtain ⟨s1, s2⟩ := mul_max_le_mul ha hN hd
  have h10 : (0 : ℝ) ≤ X := by linarith
  have below : ∀ u : ℕ, u ≤ addOneMulAdd c1 f4 addMul2 a N d * (J₀ + Q + 1) → (u : ℝ) * X < h :=
    fun u hu => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) h10) h11
  have e1 := below _ x12
  have e2 := below _ x13
  have h14 := below _ x14
  have h15 := below _ field103
  have h16 := below _ x15
  have h17 := below _ x16
  push_cast at e1 e2 h14 h15 h16 h17
  have r1 : (2 : ℝ) * ((10 * max a d : ℕ) : ℝ) ≤ d * mulAddOneMulDef a N d := by
    exact_mod_cast s1
  have r2 : (1 : ℝ) + 4 * d * (a * N ^ 2 + 1) ≤
      ((10 * max a d : ℕ) : ℝ) * mulAddOneMulDef a N d := by
    exact_mod_cast s2
  have h18 : (10 : ℝ) * a ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_left a d
    exact_mod_cast (by omega : 10 * a ≤ 10 * max a d)
  have h19 : (10 : ℝ) * d ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_right a d
    exact_mod_cast (by omega : 10 * d ≤ 10 * max a d)
  have h20 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have oneVarsVariable : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h22 : (0 : ℝ) < mulAddOneMulDef a N d := by
    have : 0 < mulAddOneMulDef a N d := by
      unfold mulAddOneMulDef addMulPow; positivity
    exact_mod_cast this
  rw [Nat.cast_add_one]
  set m : ℝ := ((10 * max a d : ℕ) : ℝ)
  set c : ℝ := (c1 a N d : ℝ)
  set k : ℝ := (mulAddOneMulDef a N d : ℝ)
  set n : ℝ := (mulPowMulAdd a N : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have h24 : 0 ≤ n := Nat.cast_nonneg _
  have h25 : 0 ≤ c * X := mul_nonneg hc0 h10
  have oneAddListHeight2_2 : 0 < h := by linarith
  have tendstoAtTop : 0 < m * h := mul_pos (by linarith) oneAddListHeight2_2
  have h26 : 10 * h ≤ m * h := mul_le_mul_of_nonneg_right (by linarith) oneAddListHeight2_2.le
  have h2h : h + c * X ≤ 2 * h := by linarith
  refine ⟨tendstoAtTop, ?_, by linarith, by linarith, div_nonneg (by linarith) tendstoAtTop.le,
    div_mul_cancel₀ _ tendstoAtTop.ne', ?_, ?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
  · rw [div_le_iff₀ tendstoAtTop]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ tendstoAtTop]
    linarith [mul_le_mul_of_nonneg_right h2h (by linarith : (0 : ℝ) ≤ a),
      mul_le_mul_of_nonneg_right h18 oneAddListHeight2_2.le]
  · linarith [mul_le_mul_of_nonneg_left h2h (by linarith : (0 : ℝ) ≤ d),
      mul_le_mul_of_nonneg_right h19 oneAddListHeight2_2.le]
  · have g1 : (n + 1) * (d * (h - c * X)) ≤ (n + 1) * lx :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    have g2 : (d : ℝ) * (2 * (2 * n + 1) * c * X) ≤ d * h :=
      mul_le_mul_of_nonneg_left h17.le (by linarith)
    have key : d * h / 2 ≤ (n + 1) * lx - d * n * (h + c * X) := by linarith
    have h27 : 1 / k ≤ ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
      rw [div_le_div_iff₀ h22 tendstoAtTop]
      linarith [mul_le_mul_of_nonneg_right key h22.le, mul_le_mul_of_nonneg_right r1 oneAddListHeight2_2.le]
    calc (d : ℝ) * n * ((h + c * X) / (m * h)) + 1 / k
        ≤ d * n * ((h + c * X) / (m * h)) + ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
          linarith
      _ = (n + 1) * (lx / (m * h)) := by ring
  · have f1 : ((f4 a N d : ℝ) + addMul2 a N d) * (1 + c * X) ≤
        ((f4 a N d : ℝ) + addMul2 a N d) * ((c + 1) * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f2 : (2 * d * (a * N ^ 2 + 1) : ℝ) * (h + c * X) ≤
        (2 * d * (a * N ^ 2 + 1) : ℝ) * (2 * h) :=
      mul_le_mul_of_nonneg_left h2h (by positivity)
    linarith [mul_le_mul_of_nonneg_right r2 oneAddListHeight2_2.le]

def addOneAddMulMulOne (f3 : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  addOneMulAdd (addMulAddOneTheorem (mulOneAddOneAdd mulAddOnePowMul) f3)
    (addTheoremField (mulMulSubAdd mulAddOnePowMul) mulAddOne5) (mulOneAdd mulAddOnePowMul)

theorem fieldNumber_addOne_mulAdd : FieldNumberFieldFinrank22 (addOneAddMulMulOne mulAddPowTheoremOne) := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst h11
  obtain ⟨x12, hX1, hXD, x13⟩ := one_le_and_one_of_field_numberField a N d F hd G α β lam hD s t hst
  have hc1 := (add_one_le_addOne (addMulAddOneTheorem (mulOneAddOneAdd mulAddOnePowMul)
    mulAddPowTheoremOne) (addTheoremField (mulMulSubAdd mulAddOnePowMul) mulAddOne5)
    (mulOneAdd mulAddOnePowMul) a N d J₀ Q).2.2.2.1
  have hcR : (addMulAddOneTheorem (mulOneAddOneAdd mulAddOnePowMul) mulAddPowTheoremOne a N d : ℝ) *
      oneAddSumMem G α β lam < AbcStatement2.ht t :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hc1) (by linarith)).trans h11
  rcases x13 with x2 | ⟨finBoolCubeAdd, α₁, β₁, p3, m0, z, x3, x4, x5, h8, h9, x6, h6, x9, hz,
    hlo, x8, hm0, x10, x7, hxz⟩
  · linarith
  obtain ⟨E₃, x14, x15, h14⟩ := struct_mapField_finBool_field a N d F hd finBoolCubeAdd α₁ β₁ p3 _
    (by positivity) x3 x4 x7 x5 h8 h9 x6
  set c1 := addMulAddOneTheorem (mulOneAddOneAdd mulAddOnePowMul) mulAddPowTheoremOne
  have hΛ : 0 ≤ (c1 a N d : ℝ) * oneAddSumMem G α β lam := by positivity
  have h15 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤
      AbcStatement2.ht t + c1 a N d * oneAddSumMem G α β lam := by simpa [oneAbbrevFin] using hz 0
  have h16 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
      AbcStatement2.ht t + c1 a N d * oneAddSumMem G α β lam := by simpa [oneAbbrevFin] using hz 2
  obtain ⟨E, x16, x17, x11, x18⟩ := monicNat_map_and_eval a N d F hd finBoolCubeAdd m0 z E₃ _ _ hΛ
    (by linarith) x14 x3 x5 h6 h15 h16 hm0 x10 x7 hxz fun q => (x9 q).2.2
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ :=
    zero_lt_mul_max c1 (addTheoremField (mulMulSubAdd mulAddOnePowMul) mulAddOne5)
      (mulOneAdd mulAddOnePowMul) a N d J₀ Q hD.a1 hD.N2 x12 _ _ _ (logPlus E) hX1 h11 hlo x8
      (by linarith)
  generalize ((10 * max a d : ℕ) : ℝ) * AbcStatement2.ht t = J at *
  generalize (AbcStatement2.ht t + c1 a N d * oneAddSumMem G α β lam) / J = τ at *
  refine ⟨J, finBoolCubeAdd, m0, z, τ, E, x20, (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)).trans x21,
    x23, fun l => ⟨?_, ?_⟩, fun i => ⟨(x9 i).1, fun m => ?_, (x9 i).2.2⟩, x27, x28, x16, x29,
    fun p _ σ x30 hkp => ?_⟩
  · exact (hz l).trans_eq (by linear_combination (-(oneAbbrevFin a l)) * x24)
  · fin_cases l <;> simp [oneAbbrevFin] <;> linarith
  · exact (mul_le_mul_of_nonneg_left ((x9 i).2.1 m) (Nat.cast_nonneg Q)).trans x22
  · obtain ⟨h17, x31, x32, hx', hm', x33⟩ := x18 p σ x30
    exact ⟨_, _, _, h17, h14 p σ (fun h => x30 (h.trans x17)) hkp, x31, x32, hx', hm', x33⟩

end ExplicitBounds2.Curves
