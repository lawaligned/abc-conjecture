import Arithmetic.E.NSEq.PowLeImpGlobalSystemImpGlobalSystem
import Arithmetic.ExplicitBounds.FinsetImpOne

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSEq14.Struct35
open CoreLib CoreLib.NSAbsFinEq CoreLib.NSAbsFinEq.NSEq21 MetricCone

theorem mul_pow_mul_add4 (t X Y J c L : ℝ) (t1 : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (h10 : 0 ≤ Y) (hY : Y ≤ J)
    (tendstoAtTop : 8 * t ^ 31 ≤ J) (hc0 : 0 ≤ c) (hc : c ≤ t ^ 2) (hL : X ≤ L) :
    2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have h6 : 0 < t := by linarith
  have h11 : 0 < t ^ 17 := pow_pos h6 17
  have h14 : 0 ≤ X := le_trans (by positivity) hX
  have h15 : 0 ≤ J := le_trans (by positivity) tendstoAtTop
  rw [le_div_iff₀ h11]
  have a1 : 2 * t ^ 19 * X * Y ≤ X * X * J / 2 := by
    have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY h10 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 h14]
  have a2 : 4 * c * t ^ 29 * X * X ≤ X * X * J / 2 := by
    have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
      have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
      have e : t ^ 2 * t ^ 29 = t ^ 31 := by ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg h14 h14)]
  have a3 : X * X ≤ L ^ 2 := by rw [sq]; exact mul_le_mul hL hL h14 (h14.trans hL)
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) * t ^ 17
        = 2 * t ^ 19 * X * Y + 4 * c * t ^ 29 * X * X := by ring
    _ ≤ X * X * J := by linarith
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right a3 h15

theorem mul_pow_mul_add_mul_pow_le (t L : ℝ) (k : ℕ) (h8 : 20 ≤ t) (hk : 15 ≤ k) (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have h6 : 0 < t := by linarith
  have q : 0 ≤ 4 / t ^ 3 + 1 / t ^ 5 := by positivity
  have e : t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) = 4 * t ^ 2 * t ^ k + t ^ k := by
    field_simp
  have h10 : 6 * t ^ 2 ≤ t ^ k := by
    have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
    have h9 : t ^ 3 = t * t ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_right h8 (sq_nonneg t)]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by rw [e]; nlinarith
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := mul_le_mul_of_nonneg_right hL q

theorem powLe5 : PowLeImpGlobalSystemImpGlobalSystem := by
  intro x2 x3 h10 eqGt5 hK A d n W 𝔖 h𝔖 hc
  have hB := W.logLe
  have h8 : (20 : ℝ) ≤ W.t := by
    have h := hB.leAndMul.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    show (20 : ℝ) ≤ W.t
    linarith
  have t0 : 0 ≤ W.t := by linarith
  have t1 : 1 ≤ W.t := by linarith
  have tpos : 0 < W.t := by linarith
  have tb : W.t ^ (10 * (W.b + 30)) ≤ W.J := hB.powMulAddLe
  have h11 : ∀ i : ℕ, i ≤ 500 → W.t ^ i ≤ W.J := fun i hi =>
    (pow_le_pow_right₀ t1 (by have := hB.le16; omega)).trans tb
  have h14 : 0 < W.J := by have := hB.le12; linarith
  have hJ1 : 1 ≤ W.J := by have := hB.le12; linarith
  have h15 : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) h8 4
    have := h11 4 (by norm_num)
    norm_num at h4 ⊢
    linarith
  have h16 : W.t ^ 2 ≤ 2 * W.J := by have := h11 2 (by norm_num); linarith
  have h17 : W.t ^ 3 ≤ W.J := h11 3 (by norm_num)
  have F : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes), W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      (A.RangeStepFinite y ∧ ProjLine.IntegralIn y W.powAddDef ∧ d.D y ≤ (1 + W.divSqrtDef) * ((j : ℕ) + 1) * pow2 W.t W.Λ * z + W.mulPowMulPowAdd ∧
      (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * fn268 W.J + 2 * W.J ^ 4 ∧
      ∀ P ∈ ExplicitBounds2.iccPowMul W.J, P ∉ B → ∃ E, ExplicitBounds2.IsUniformEqGt ((P : ℕ) ^ n) (fun _ : Unit => ModP.toIntCoordOfMul z 0) E (W.J⁻¹ ^ 4) ∧
        dist (A.pushforwardEqRes P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.mulPowMulAddMul) := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := x3 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := x3 W j (W.t ^ 2) le_rfl h16
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B x4 using F
  set Ball : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j with h18
  have h19 : (Ball.card : ℝ) ≤ (fn268 W.J : ℝ) / 50 + W.J ^ 5 := by
    set X : ℝ := 2 * W.t⁻¹ ^ 3 * fn268 W.J + 2 * W.J ^ 4 with hX
    have h1 : Ball.card ≤ ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
    have h2 : (((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ)) : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, X := by
      push_cast
      exact Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (x4 z j (h𝔖 z hz)).2.2.2.1
    have h3 : (∑ z ∈ 𝔖, ∑ _j : Fin n, X) = (𝔖.card : ℝ) * n * X := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have maxAbsZero : W.t ^ 3 * W.t⁻¹ ^ 3 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ tpos.ne', one_pow]
    have h20 : 0 ≤ W.t⁻¹ ^ 3 := pow_nonneg (inv_nonneg.2 t0) 3
    have e1 : (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ 1 / 100 := by
      calc (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ (W.t ^ 3 / 100) * W.t⁻¹ ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) h20
        _ = (W.t ^ 3 * W.t⁻¹ ^ 3) / 100 := by ring
        _ = 1 / 100 := by rw [maxAbsZero]
    have h22 : (n : ℝ) * 𝔖.card ≤ W.J / 100 := by linarith
    have e2 : (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) ≤ W.J / 100 * (2 * W.J ^ 4) :=
      mul_le_mul_of_nonneg_right h22 (by positivity)
    have hP0 : (0 : ℝ) ≤ fn268 W.J := Nat.cast_nonneg _
    have h9 := mul_le_mul_of_nonneg_right e1 hP0
    have h24 : 0 ≤ W.J ^ 5 := by positivity
    calc (Ball.card : ℝ) ≤ (𝔖.card : ℝ) * n * X := by
          rw [← h3]; exact le_trans (by exact_mod_cast h1) h2
      _ = 2 * ((n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 * fn268 W.J) + (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) := by
          rw [hX]; ring
      _ ≤ (fn268 W.J : ℝ) / 50 + W.J ^ 5 := by nlinarith
  obtain ⟨hcard, x5⟩ := x2 W.J h15 Ball h19
  have hsub : ∀ P ∈ ExplicitBounds2.iccPowMul W.J \ Ball, P ∈ ExplicitBounds2.iccPowMul W.J := fun P hP => (Finset.mem_sdiff.1 hP).1
  have hl : ((fn289 W.b W.t : ℝ≥0) : ℝ) = ((fn289 W.b W.t : ℕ) : ℝ) := NNReal.coe_natCast _
  have isHomogeneousSubOne2 : W.t ^ W.b ≤ ((fn289 W.b W.t : ℕ) : ℝ) := Nat.le_ceil _
  have hKW := hK W
  have c0 : 0 ≤ W.c₀ := W.hA.nonneg
  refine ⟨{
    field105 := W.c₀
    structField := W.hA
    fn268 := ExplicitBounds2.iccPowMul W.J \ Ball
    field75 := ⌈W.J ^ 10⌉₊
    field93 := 11 * W.t
    memFieldLe := fun P hP => ⟨(x5 P (hsub P hP)).2.2.1, (x5 P (hsub P hP)).2.2.2.trans (by linarith [hB.log_le])⟩
    lam := (fn289 W.b W.t : ℝ≥0)
    κ := pow2 W.t W.Λ
    κ₁ := sumMemInvPowMulLogRatio W.t W.Λ
    κ' := JetTheory.sumMemUpperEndPowSub (invPow W.t) W.Λ
    zeroLe5 := le_trans (by positivity) hKW.1
    field21 := W.sqrtMulDef
    eq32 := W.ζ
    field128 := W.ζ'
    memAddFintypeLam := fun P hP => (eqGt5 W P (hsub P hP)).1
    memFintypeDecidableEq2 := by
      intro P hP
      exact (eqGt5 W P (hsub P hP)).2.2.2
    isExact := fun P hP => (eqGt5 W P (hsub P hP)).2.1
    memFintypeDecidableEq := by
      intro P hP
      exact (eqGt5 W P (hsub P hP)).2.2.1
    field22 := W.mulPowAddMulAdd
    field123 := by
      intro P hP
      exact (h10 W).1 P (hsub P hP)
    sizes := 𝔖
    memSizesZero := fun z hz => le_trans (pow_nonneg t0 2) (h𝔖 z hz).1
    field43 := W.powAddDef
    field37 := W.divSqrtDef
    field36 := W.mulPowMulPowAdd
    field26 := W.mulPowMulAddMul
    field111 := W.J⁻¹ ^ 4
    lift := y
    lift_spec := by
      intro z hz j
      obtain ⟨h1, h2, h3, -, h5⟩ := x4 z j (h𝔖 z hz)
      refine ⟨h1, h2, h3, fun P hP => h5 P (hsub P hP) fun x6 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, x6⟩⟩
    field9 := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    threshold := W.J ^ 3
    η := W.J⁻¹ ^ 2
    oneLeField := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    zeroLt9 := pow_pos (inv_pos.2 h14) 2 }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { powDivLe := hcard
      memPowLe := fun P hP => ⟨(x5 P (hsub P hP)).1, (x5 P (hsub P hP)).2.1⟩
      field75 := Nat.le_ceil _
      field93 := rfl
      field105 := hB.leAndMul.2.2
      lam := ?_
      powDivLeAnd := ?_
      field21 := ?_
      field22 := ?_
      field43 := Nat.floor_le (pow_nonneg t0 _)
      field37 := rfl
      field36 := ?_
      field26 := ?_
      field111 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      field9 := rfl
      threshold := rfl
      η := rfl }
  · show ((fn289 W.b W.t : ℝ≥0) : ℝ) = ((⌈W.t ^ W.b⌉₊ : ℕ) : ℝ)
    rw [hl]
  · show ((fn289 W.b W.t : ℝ≥0) : ℝ) ^ 2 / 3 ≤ pow2 W.t W.Λ ∧ pow2 W.t W.Λ ≤ JetTheory.sumMemUpperEndPowSub (invPow W.t) W.Λ ∧
      JetTheory.sumMemUpperEndPowSub (invPow W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * pow2 W.t W.Λ ∧
      JetTheory.sumMemUpperEndPowSub (invPow W.t) W.Λ ≤ 2 / 5 * ((fn289 W.b W.t : ℝ≥0) : ℝ) ^ 2
    rw [hl]
    exact hKW
  · show 0 ≤ W.sqrtMulDef ∧ W.sqrtMulDef ≤ √(2 * n) * ((fn289 W.b W.t : ℝ≥0) : ℝ) / W.t ^ 2
    rw [hl]
    unfold Struct35.sqrtMulDef invPow
    refine ⟨by positivity, le_of_eq ?_⟩
    show √(2 * n) * W.t⁻¹ ^ 2 * ((fn289 W.b W.t : ℕ) : ℝ) =
      √(2 * n) * ((fn289 W.b W.t : ℕ) : ℝ) / W.t ^ 2
    ring
  · intro k s hk hs0 hs
    show 0 ≤ W.mulPowAddMulAdd k s ∧ W.mulPowAddMulAdd k s ≤ n * ((fn289 W.b W.t : ℝ≥0) : ℝ) ^ 2 / (2 * W.t ^ 2)
    rw [hl]
    exact (h10 W).2 k s hk hs0 hs
  · show 0 ≤ W.mulPowMulPowAdd ∧ W.mulPowMulPowAdd ≤ ((fn289 W.b W.t : ℝ≥0) : ℝ) ^ 2 * W.J / W.t ^ 17
    rw [hl]
    have eA : W.mulPowMulPowAdd = 2 * W.t ^ 2 * (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
      unfold Struct35.mulPowMulPowAdd
      ring
    rw [eA]
    refine ⟨by positivity, ?_⟩
    have hX : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
      have h25 : W.t ^ 20 ≤ W.t ^ W.b := pow_le_pow_right₀ t1 (by have := hB.le16; omega)
      have x7 := pow_nonneg t0 19
      calc 4 * W.t ^ 19 ≤ 20 * W.t ^ 19 := by linarith
        _ ≤ W.t * W.t ^ 19 := mul_le_mul_of_nonneg_right h8 x7
        _ = W.t ^ 20 := by ring
        _ ≤ W.t ^ W.b := h25
    have h26 : 8 * W.t ^ 31 ≤ W.J := by
      have h32 := h11 32 (by norm_num)
      have h31 := pow_nonneg t0 31
      calc 8 * W.t ^ 31 ≤ 20 * W.t ^ 31 := by linarith
        _ ≤ W.t * W.t ^ 31 := mul_le_mul_of_nonneg_right h8 h31
        _ = W.t ^ 32 := by ring
        _ ≤ W.J := h32
    exact mul_pow_mul_add4 W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ t1 hX (pow_nonneg t0 _) hB.powLe2 h26 c0 hB.leAndMul.2.2 isHomogeneousSubOne2
  · show W.mulPowMulAddMul ≤ ((fn289 W.b W.t : ℝ≥0) : ℝ) * (4 / W.t ^ 3 + 1 / W.t ^ 5)
    rw [hl]
    unfold Struct35.mulPowMulAddMul
    have h27 : 5 ≤ W.b := by have := hB.le16; omega
    refine mul_pow_mul_add_mul_pow_le W.t _ (W.b - 5) h8 (by have := hB.le16; omega) ?_
    rw [← pow_add, Nat.sub_add_cancel h27]
    exact isHomogeneousSubOne2

end Arithmetic2.E.NSEq14.Struct35
