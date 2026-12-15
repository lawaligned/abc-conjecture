import Arithmetic.ExplicitBounds.FinsetPrimesMem.FinsetPrimesMem
import Arithmetic.ExplicitBounds.PowLeImpPowLeTheoremIccPow
import Arithmetic.ExplicitBounds.GlobalSystemDegreeFnScaleStruct2
import Arithmetic.ExplicitBounds.GlobalSystemDegreeFnScaleStruct
import Arithmetic.ExplicitBounds.GlobalSystemDegreeFnScaleStructScalePow
import Arithmetic.ExplicitBounds.GlobalSystemDegreeFnScaleStructMemIccPow

noncomputable section
namespace ExplicitBounds2
open CoreLib CoreLib.NSAbsFinEq CoreLib.NSAbsFinEq.NSEq21 MetricCone

def GlobalSystemDegreeFnScaleStructFinsetMem : Prop := ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (W : ScaleStructLogLe d n)
  (𝔖 : Finset ℝ), (∀ z ∈ 𝔖, W.logScaleDef ^ 2 ≤ z ∧ z ≤ 2 * W.scale) →
  100 * (n : ℝ) * 𝔖.card ≤ W.logScaleDef ^ 3 →
  ∃ S : FinsetPrimesMem d n, PowDivLe S W.field56 W.scale W.logScaleDef ∧ S.sizes = 𝔖 ∧
    S.field105 = W.field105 ∧ S.eq32 = W.eq32 ∧ S.field128 = W.field128

def PowLeImpGlobalSystem : Prop := PowLeImp → GlobalSystemDegreeFnScaleStruct2 → GlobalSystemDegreeFnScaleStruct →
  GlobalSystemDegreeFnScaleStructMemIccPow → GlobalSystemDegreeFnScaleStructScalePow → GlobalSystemDegreeFnScaleStructFinsetMem

private theorem mul_pow_mul_add_mul_pow_mul {t X Y J c L : ℝ} (ht : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (h8 : 0 ≤ Y)
    (hY : Y ≤ J) (tendstoAtTop : 8 * t ^ 31 ≤ J) (hc : c ≤ t ^ 2) (hL : X ≤ L) :
    2 * t ^ 2 * (X * Y + 2 * c * (X ^ 2 * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have h9 : 0 ≤ X := le_trans (by positivity) hX
  have h6 : 0 ≤ J := le_trans (by positivity) tendstoAtTop
  rw [le_div_iff₀ (by positivity)]
  have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY h8 (by linarith)
  have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
    have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
    linarith [show t ^ 2 * t ^ 29 = t ^ 31 by ring]
  have h3 : X ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ h9 hL 2
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X ^ 2 * t ^ 10)) * t ^ 17
        = X * (2 * t ^ 19 * Y) + X ^ 2 * (4 * c * t ^ 29) := by ring
    _ ≤ X * (X / 2 * J) + X ^ 2 * (J / 2) := by gcongr
    _ = X ^ 2 * J := by ring
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right h3 h6

private theorem mul_pow_mul_add2 {t L : ℝ} {k : ℕ} (ht : 20 ≤ t) (hk : 15 ≤ k)
    (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have h8 : 0 < t := by linarith
  have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
  have h9 : 6 * t ^ 2 ≤ t ^ k := by nlinarith [show t ^ 3 = t * t ^ 2 by ring, sq_nonneg t]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ 4 * t ^ 2 * t ^ k + t ^ k := by nlinarith
    _ = t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by field_simp
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by gcongr

theorem powLe6 : PowLeImpGlobalSystem := by
  intro x2 x3 h8 x4 x5 A d n W 𝔖 h𝔖 hcard
  have hL : LogLeAnd n W.field56 W.field55 W.field105 W.scale W.logScaleDef :=
    W.field167
  have ht : (20 : ℝ) ≤ W.logScaleDef := by linarith [hL.leAndMul.2.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have h9 : 1 ≤ W.logScaleDef := by linarith
  have htJ : ∀ i ≤ 500, W.logScaleDef ^ i ≤ W.scale := fun i hi =>
    (pow_le_pow_right₀ h9 (by have := hL.le16; omega)).trans hL.powMulAddLe
  have tendstoAtTop : (361 : ℝ) ^ 2 ≤ W.scale := by
    nlinarith [pow_le_pow_left₀ (by norm_num) ht 4, htJ 4 (by norm_num)]
  have h6 : 0 < W.scale := by linarith
  choose! y B hy using fun z (hz : z ∈ 𝔖) (j : Fin n) => x3 W j z (h𝔖 z hz).1 (h𝔖 z hz).2
  set fn136 := 𝔖.biUnion fun z => Finset.univ.biUnion fun j => B z j
  have h10 : (fn136.card : ℝ) ≤ (fn268 W.scale : ℝ) / 50 + W.scale ^ 5 := by
    set X := 2 * W.logScaleDef⁻¹ ^ 3 * fn268 W.scale + 2 * W.scale ^ 4
    have h1 : (fn136.card : ℝ) ≤ 𝔖.card * n * X := by
      calc (fn136.card : ℝ) ≤ ∑ z ∈ 𝔖, ∑ j, ((B z j).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
        _ ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, X :=
            Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (hy z hz j).2.2.2.1
        _ = 𝔖.card * n * X := by simp [mul_assoc]
    have hm : (n : ℝ) * 𝔖.card * W.logScaleDef⁻¹ ^ 3 ≤ 1 / 100 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have h11 : (n : ℝ) * 𝔖.card ≤ W.scale / 100 := by linarith [htJ 3 (by norm_num)]
    have hP : (0 : ℝ) ≤ fn268 W.scale := Nat.cast_nonneg _
    calc (fn136.card : ℝ) ≤ 𝔖.card * n * X := h1
      _ = 2 * ((n * 𝔖.card * W.logScaleDef⁻¹ ^ 3) * fn268 W.scale) +
          2 * ((n * 𝔖.card) * W.scale ^ 4) := by ring
      _ ≤ 2 * (1 / 100 * fn268 W.scale) + 2 * (W.scale / 100 * W.scale ^ 4) := by gcongr
      _ ≤ (fn268 W.scale : ℝ) / 50 + W.scale ^ 5 := by nlinarith [pow_pos h6 5]
  obtain ⟨x6, x7⟩ := x2 W.scale tendstoAtTop fn136 h10
  have mem : ∀ P ∈ iccPowMul W.scale \ fn136, P ∈ iccPowMul W.scale :=
    fun P hP => (Finset.mem_sdiff.1 hP).1
  have hK := x5 W
  have isHomogeneousSubOne2 : W.logScaleDef ^ W.field56 ≤ (fn289 W.field56 W.scale : ℝ) := Nat.le_ceil _
  refine ⟨{
    field105 := W.field105
    structField := W.structField
    fn268 := iccPowMul W.scale \ fn136
    field75 := ⌈W.scale ^ 10⌉₊
    field93 := 11 * W.logScaleDef
    memFieldLe := fun P hP => ⟨(x7 P (mem P hP)).2.2.1, (x7 P (mem P hP)).2.2.2⟩
    lam := fn289 W.field56 W.scale
    κ := pow2 W.scale W.fieldOneDiv
    κ₁ := sumMemInvPowMulLogRatio W.scale W.fieldOneDiv
    κ' := JetTheory.sumMemUpperEndPowSub (invPow W.scale) W.fieldOneDiv
    zeroLe5 := le_trans (by positivity) hK.1
    field21 := W.field21
    eq32 := W.eq32
    field128 := W.field128
    memAddFintypeLam := fun P hP => (x4 W P (mem P hP)).1
    memFintypeDecidableEq2 := fun P hP => (x4 W P (mem P hP)).2.2.2
    isExact := fun P hP => (x4 W P (mem P hP)).2.1
    memFintypeDecidableEq := fun P hP => (x4 W P (mem P hP)).2.2.1
    field22 := W.field22
    field123 := fun P hP => (h8 W).1 P (mem P hP)
    sizes := 𝔖
    memSizesZero := fun z hz => (sq_nonneg _).trans (h𝔖 z hz).1
    field43 := W.field43
    field37 := W.field37
    field36 := W.field36
    field26 := W.field26
    field111 := W.scale⁻¹ ^ 4
    lift := y
    lift_spec := fun z hz j => by
      obtain ⟨h1, h2, h3, -, h5⟩ := hy z hz j
      refine ⟨h1, h2, h3, fun P hP => h5 P (mem P hP) fun x8 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, x8⟩⟩
    field9 := ⌊W.scale ^ (1 / 4 : ℝ)⌋₊
    threshold := W.scale ^ 3
    η := W.scale⁻¹ ^ 2
    oneLeField := Nat.le_floor <| by
      rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by norm_num)
    zeroLt9 := by positivity }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { powDivLe := x6
      memPowLe := fun P hP => ⟨(x7 P (mem P hP)).1, (x7 P (mem P hP)).2.1⟩
      field75 := Nat.le_ceil _
      field93 := rfl
      field105 := hL.leAndMul.2.2
      lam := NNReal.coe_natCast _
      powDivLeAnd := by dsimp only; exact_mod_cast hK
      field21 := ?_
      field22 := fun k s hk hs0 hs => by dsimp only; exact_mod_cast (h8 W).2 k s hk hs0 hs
      field43 := Nat.floor_le (by positivity)
      field37 := rfl
      field36 := ?_
      field26 := ?_
      field111 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      field9 := rfl
      threshold := rfl
      η := rfl }
  · simp only [ScaleStructLogLe.field21, invPow, NNReal.coe_natCast, ScaleStructLogLe.logScaleDef]
    exact ⟨by positivity, le_of_eq (by ring)⟩
  · simp only [ScaleStructLogLe.field36, NNReal.coe_natCast]
    have h0 := W.structField.nonneg
    refine ⟨by positivity, ?_⟩
    have hX : 4 * W.logScaleDef ^ 19 ≤ W.logScaleDef ^ W.field56 := by
      calc 4 * W.logScaleDef ^ 19 ≤ W.logScaleDef * W.logScaleDef ^ 19 := by gcongr; linarith
        _ = W.logScaleDef ^ 20 := by ring
        _ ≤ W.logScaleDef ^ W.field56 := pow_le_pow_right₀ h9 hL.le16
    have h14 : 8 * W.logScaleDef ^ 31 ≤ W.scale := by
      calc 8 * W.logScaleDef ^ 31 ≤ W.logScaleDef * W.logScaleDef ^ 31 := by gcongr; linarith
        _ = W.logScaleDef ^ 32 := by ring
        _ ≤ W.scale := htJ 32 (by norm_num)
    convert mul_pow_mul_add_mul_pow_mul h9 hX (by positivity) hL.powLe2 h14 hL.leAndMul.2.2 isHomogeneousSubOne2
      using 2
    ring
  · simp only [ScaleStructLogLe.field26, NNReal.coe_natCast]
    have hb := hL.le16
    refine mul_pow_mul_add2 ht (by omega) ?_
    rwa [← pow_add, Nat.sub_add_cancel (by omega)]

theorem globalSystem102 : GlobalSystemDegreeFnScaleStructFinsetMem :=
  powLe6 (powLe4 powLe3)
    (globalSystem98 globalSystem40) (fintypeDecidable51 fintypeDecidable42)
    globalSystem6 globalSystem45

end ExplicitBounds2
