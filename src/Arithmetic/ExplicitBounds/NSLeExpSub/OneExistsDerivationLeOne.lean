import Arithmetic.ExplicitBounds.NSLeExpSub.ExistsDerivationEqOne

section

noncomputable section

open NS287.V IntermediateField
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

omit [IsAlgClosed k] [Struct69 k F] in
private theorem one_pow_eq_exp_sub (P : fn3 k F) (m : ℤ) :
    P.1 (P.u ^ m) = WithZero.exp (-m) := by
  rw [map_zpow₀, P.one_eq_exp_sub_one_and_eq.1, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one]

private theorem existsDerivation_mul_existsDerivation_eq {x : F} (hx : TranscendentalAndIsSeparable k x) (P : fn3 k F) :
    existsDerivationEq k P.u x * existsDerivationEq k x P.u = 1 := by
  rw [← existsDerivation_eq_existsDerivation_mul (transcendentalAnd2 P) hx, existsDerivation_eq_one (transcendentalAnd2 P)]

private theorem existsDerivation_eq_sub_existsDerivation {x : F} (hx : TranscendentalAndIsSeparable k x) (P : fn3 k F) :
    existsDerivationVariableDef k x P = -P.fn66 (existsDerivationEq k x P.u) := by
  have h := existsDerivation_mul_existsDerivation_eq hx P
  have h1 : existsDerivationEq k P.u x ≠ 0 := left_ne_zero_of_mul_eq_one h
  have h2 : existsDerivationEq k x P.u ≠ 0 := right_ne_zero_of_mul_eq_one h
  have := P.mul_eq_add3 h1 h2
  rw [h, ← algebraMap.coe_one (R := k) (A := F), P.algebraMap_eq_zero] at this
  rw [existsDerivationVariableDef]
  omega

theorem supportEq_eq_existsDerivation {x : F} (hx : TranscendentalAndIsSeparable k x) (P : fn3 k F) : supportEqGt k x P = existsDerivationVariableDef k x P := by
  have hd : existsDerivationEq k x ≠ 0 := fun e => by
    simpa [e] using existsDerivation_eq_one hx
  obtain ⟨W, hW⟩ := eqSub hd
  have hfin : (Function.support fun P : fn3 k F => existsDerivationVariableDef k x P).Finite :=
    W.hasFiniteSupport.subset fun Q hQ => by
      simpa [Function.mem_support, hW Q, existsDerivation_eq_sub_existsDerivation hx Q] using hQ
  simp only [supportEqGt, hfin, ↓reduceDIte, Finsupp.ofSupportFinite_coe]

theorem supportEq_eq_supportEq_add {x t : F} (hx : TranscendentalAndIsSeparable k x) (ht : TranscendentalAndIsSeparable k t) :
    supportEqGt k t = supportEqGt k x + varWt k (existsDerivationEq k x t) := by
  ext P
  have h1 : existsDerivationEq k P.u x ≠ 0 := left_ne_zero_of_mul_eq_one (existsDerivation_mul_existsDerivation_eq hx P)
  have h2 : existsDerivationEq k x t ≠ 0 := (transcendentalAnd_iff_existsDerivation_ne hx).1 ht
  rw [Finsupp.add_apply, supportEq_eq_existsDerivation hx, supportEq_eq_existsDerivation ht, varWt_eq, existsDerivationVariableDef, existsDerivationVariableDef,
    existsDerivation_eq_existsDerivation_mul (transcendentalAnd2 P) hx, P.mul_eq_add3 h1 h2]

omit [IsAlgClosed k] [Struct69 k F] in
private theorem one_eq_one_and_eq_mul_pow (P : fn3 k F) {f : F} (hf : f ≠ 0) :
    ∃ w : F, P.1 w = 1 ∧ f = w * P.u ^ P.fn66 f := by
  refine ⟨f * P.u ^ (-P.fn66 f), ?_, ?_⟩
  · rw [map_mul, one_pow_eq_exp_sub, P.one_eq10 hf, neg_neg, ← WithZero.exp_add, neg_add_cancel,
      WithZero.exp_zero]
  · rw [mul_assoc, ← zpow_add₀ P.one_eq_exp_sub_one_and_eq.2.2, neg_add_cancel, zpow_zero, mul_one]

theorem one_existsDerivation_le_one (P : fn3 k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (existsDerivationEq k P.u f) ≤ 1 := by
  have := one_le_one9 (existsDerivationEq k P.u) P hf
  rwa [existsDerivation_eq_one (transcendentalAnd2 P), map_one] at this

private theorem existsDerivation_mul_pow_eq (P : fn3 k F) (w : F) (n : ℤ) :
    existsDerivationEq k P.u (w * P.u ^ n) =
      algebraMap k F (n : k) * w * P.u ^ (n - 1) + P.u ^ n * existsDerivationEq k P.u w := by
  rw [Derivation.leibniz, Derivation.leibniz_zpow, existsDerivation_eq_one (transcendentalAnd2 P)]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_one, map_intCast]
  ring

theorem one_existsDerivation_le_exp (P : fn3 k F) {f : F} (hf : f ≠ 0) :
    P.1 (existsDerivationEq k P.u f) ≤ WithZero.exp (1 - P.fn66 f) := by
  obtain ⟨w, hw, hfw⟩ := one_eq_one_and_eq_mul_pow P hf
  conv_lhs => rw [hfw]
  rw [existsDerivation_mul_pow_eq]
  refine P.1.map_add_le ?_ ?_
  · rw [map_mul, map_mul, hw, mul_one, one_pow_eq_exp_sub, neg_sub]
    exact mul_le_of_le_one_left' (one_algebraMap_le_one2 P _)
  · rw [map_mul, one_pow_eq_exp_sub]
    exact (mul_le_of_le_one_right' (one_existsDerivation_le_one P hw.le)).trans
      (WithZero.exp_le_exp.2 (by omega))

theorem existsDerivation_ne_zero_and (P : fn3 k F) {f : F} (hf : f ≠ 0) (hn : (P.fn66 f : k) ≠ 0) :
    existsDerivationEq k P.u f ≠ 0 ∧ P.fn66 (existsDerivationEq k P.u f) = P.fn66 f - 1 := by
  obtain ⟨w, hw, hfw⟩ := one_eq_one_and_eq_mul_pow P hf
  have h1 : P.1 (algebraMap k F (P.fn66 f : k) * w * P.u ^ (P.fn66 f - 1)) =
      WithZero.exp (1 - P.fn66 f) := by
    rw [map_mul, map_mul, hw, mul_one, one_pow_eq_exp_sub, neg_sub, P.2.2 _ hn, one_mul]
  have h2 : P.1 (P.u ^ P.fn66 f * existsDerivationEq k P.u w) < WithZero.exp (1 - P.fn66 f) := by
    rw [map_mul, one_pow_eq_exp_sub]
    exact (mul_le_of_le_one_right' (one_existsDerivation_le_one P hw.le)).trans_lt
      (WithZero.exp_lt_exp.2 (by omega))
  have fn94 : P.1 (existsDerivationEq k P.u f) = WithZero.exp (1 - P.fn66 f) := by
    conv_lhs => rw [hfw]
    rw [existsDerivation_mul_pow_eq, P.1.map_add_eq_of_lt_left (h1 ▸ h2), h1]
  have h0 : existsDerivationEq k P.u f ≠ 0 := fun e => by
    rw [e, map_zero] at fn94
    exact WithZero.exp_ne_zero fn94.symm
  refine ⟨h0, ?_⟩
  rw [fn3.fn66, fn94, WithZero.log_exp]
  omega

end ExplicitBounds2.NSLeExpSub
