import Arithmetic.ExplicitBounds.NSLeExpSub.EqSumExistsDerivationDivEq

section

noncomputable section

open NS287.V IntermediateField
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

omit [IsAlgClosed k] [Struct69 k F] in
private theorem gen_eq_top2 (x : F) : k⟮AdjoinSimple.gen k x⟯ = ⊤ :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

private theorem letI4 {x : F} (hx : TranscendentalAndIsSeparable k x) (c : k) (b : fn3 k k⟮x⟯) :
    letI := struct9 (k := k) hx;
    -1 ≤ b.fn66 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ∧
      b.fn66 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ≤ 1 := by
  classical
  let := struct9 (k := k) hx
  obtain ⟨e, -, he⟩ := none_eq_sub_one (gen_eq_top2 (k := k) x)
  rw [← varWt_eq, he c, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> omega

variable {x : F} (hx : TranscendentalAndIsSeparable k x)
include hx

theorem letI7 (h : F) :
    letI := struct9 (k := k) hx
    haveI : Nonempty (fn3 k k⟮x⟯) := inferInstance
    ∀ b : fn3 k k⟮x⟯, ∑ᶠ (Q : fn3 k F) (_ : (variableTranscendentalAndInclude x).eq52 Q = b), mul3 k x Q h =
      mul3 k (IntermediateField.AdjoinSimple.gen k x) b (Algebra.trace k⟮x⟯ F h) := by
  let := struct9 (k := k) hx
  intro b
  have hg := transcendentalAnd_gen hx
  set ξ := AdjoinSimple.gen k x with h6
  have h8 : (ξ : F) = x := AdjoinSimple.coe_gen k x
  have h9 : ξ ≠ 0 := fun e => hx.1 (by
    rw [← h8, e, ZeroMemClass.coe_zero]
    exact isAlgebraic_zero)
  rcases le_or_gt (b.1 ξ) 1 with hle | hlt
  ·
    set w := ξ - algebraMap k k⟮x⟯ (b.ev ξ) with hw
    have h10 : w ≠ 0 := fun e => hg.1 (by
      rw [sub_eq_zero.1 e]
      exact isAlgebraic_algebraMap _)
    have hb1 : b.fn66 w = 1 :=
      le_antisymm (letI4 hx _ b).2 ((b.zero_lt_lt h10).2 (b.one_sub_algebraMap_lt_one hle))
    have hwK : TranscendentalAndIsSeparable k w := (transcendentalAnd_iff_existsDerivation_ne hg).2 (by
      rw [hw, map_sub, existsDerivation_eq_one hg, Derivation.map_algebraMap, sub_zero]
      exact one_ne_zero)
    have h11 : (w : F) = x - algebraMap k F (b.ev ξ) := by
      rw [hw, AddSubgroupClass.coe_sub, h8]
      rfl
    have t3 : TranscendentalAndIsSeparable k (w : F) := (transcendentalAnd_iff_existsDerivation_ne hx).2 (by
      rw [h11, map_sub, existsDerivation_eq_one hx, Derivation.map_algebraMap, sub_zero]
      exact one_ne_zero)
    have h14 : existsDerivationEq k w ξ = 1 := by
      rw [← existsDerivation_eq_one hwK, hw, map_sub (existsDerivationEq k (ξ - _)) ξ, Derivation.map_algebraMap, sub_zero]
    have h15 : existsDerivationEq k (w : F) x = 1 := by
      rw [← existsDerivation_eq_one t3, h11, map_sub (existsDerivationEq k (x - _)) x, Derivation.map_algebraMap,
        sub_zero]
    rw [mul_eq_mul_existsDerivation2 hwK hg, h14, mul_one,
      ← sum_mulSum_eq_mul hx w hwK t3 b hb1 h]
    refine finsum_congr fun Q => finsum_congr fun _ => ?_
    rw [mul_eq_mul_existsDerivation2 t3 hx, h15, mul_one]
  ·
    have hi : TranscendentalAndIsSeparable k ξ⁻¹ := (transcendentalAnd_iff_existsDerivation_ne hg).2 (by
      rw [Derivation.leibniz_inv, existsDerivation_eq_one hg, smul_eq_mul, mul_one, neg_ne_zero]
      exact pow_ne_zero _ (inv_ne_zero h9))
    have hx0 : x ≠ 0 := fun e => h9 (Subtype.ext (h8.trans e))
    have t4 : TranscendentalAndIsSeparable k (ξ⁻¹ : k⟮x⟯).1 := by
      rw [IntermediateField.coe_inv, h8]
      exact (transcendentalAnd_iff_existsDerivation_ne hx).2 (by
        rw [Derivation.leibniz_inv, existsDerivation_eq_one hx, smul_eq_mul, mul_one, neg_ne_zero]
        exact pow_ne_zero _ (inv_ne_zero hx0))
    have h14 : existsDerivationEq k ξ⁻¹ ξ = -ξ ^ 2 := by
      have e := (existsDerivationEq k ξ⁻¹).leibniz_inv ξ
      rw [existsDerivation_eq_one hi, smul_eq_mul] at e
      have e' : ξ⁻¹ ^ 2 * existsDerivationEq k ξ⁻¹ ξ = -1 := by linear_combination e
      rw [← one_mul (existsDerivationEq k ξ⁻¹ ξ), ← one_pow 2, ← mul_inv_cancel₀ h9, mul_pow, mul_assoc, e',
        mul_neg_one]
    have h15 : existsDerivationEq k (ξ⁻¹ : k⟮x⟯).1 x = -x ^ 2 := by
      have e := (existsDerivationEq k (ξ⁻¹ : k⟮x⟯).1).leibniz_inv x
      rw [show x⁻¹ = (ξ⁻¹ : k⟮x⟯).1 by rw [IntermediateField.coe_inv, h8], existsDerivation_eq_one t4,
        smul_eq_mul] at e
      have e' : (ξ⁻¹ : k⟮x⟯).1 ^ 2 * existsDerivationEq k (ξ⁻¹ : k⟮x⟯).1 x = -1 := by linear_combination e
      rw [IntermediateField.coe_inv, h8] at e'
      rw [← one_mul (existsDerivationEq k (ξ⁻¹ : k⟮x⟯).1 x), ← one_pow 2, ← mul_inv_cancel₀ hx0, mul_pow,
        mul_assoc, IntermediateField.coe_inv, h8, e', mul_neg_one]
    have h16 : b.fn66 ξ < 0 := lt_of_not_ge fun h0 => (not_le.2 hlt) ((b.zero_le_le ξ).1 h0)
    have h17 : b.fn66 ξ = -1 := by
      have := (letI4 hx 0 b).1
      rw [map_zero, sub_zero, ← h6] at this
      omega
    have hb1 : b.fn66 ξ⁻¹ = 1 := by
      rw [← zpow_neg_one, fn3.pow_eq_mul2, h17]
      norm_num
    have key := sum_mulSum_eq_mul hx ξ⁻¹ hi t4 b hb1 (h * -x ^ 2)
    rw [mul_eq_mul_existsDerivation2 hi hg, h14]
    have h18 : Algebra.trace k⟮x⟯ F (h * -x ^ 2) = Algebra.trace k⟮x⟯ F h * -ξ ^ 2 := by
      rw [show h * -x ^ 2 = (-ξ ^ 2) • h by
          rw [Algebra.smul_def, map_neg, map_pow, AdjoinSimple.algebraMap_gen, mul_comm],
        map_smul, smul_eq_mul, mul_comm]
    rw [← h18, ← key]
    refine finsum_congr fun Q => finsum_congr fun _ => ?_
    rw [mul_eq_mul_existsDerivation2 t4 hx, h15]

end ExplicitBounds2.NSLeExpSub
