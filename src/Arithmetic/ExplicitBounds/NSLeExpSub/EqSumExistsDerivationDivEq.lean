import Arithmetic.ExplicitBounds.NSLeExpSub.TraceSubOneEqSubOne
import Arithmetic.ExplicitBounds.NSLeExpSub.OneAlgebraMapMulExistsDerivation
import Arithmetic.ExplicitBounds.NSLeExpSub.OneSubExistsDerivationMul
import Arithmetic.ExplicitBounds.NSLeExpSub.TraceExistsDerivationDivEq
import Arithmetic.ExplicitBounds.NSLeExpSub.OneTraceLeOne
import Arithmetic.ExplicitBounds.NSLeExpSub.AddExistsDerivationDivLe

section

noncomputable section

open NS287.V IntermediateField
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

theorem one_subOne_mul_existsDerivation (p : ℕ) [Fact p.Prime] [CharP F p] {w : F} (hw : TranscendentalAndIsSeparable k w)
    (Q : fn3 k F) {h : F} {M : ℕ} (hM : 2 ≤ M)
    (hh : Q.1 (h * existsDerivationEq k Q.u w) ≤ WithZero.exp (M : ℤ)) :
    Q.1 (subOneSub_lt p w h * existsDerivationEq k Q.u w) ≤ WithZero.exp ((M : ℤ) - 1) := by
  have hd : existsDerivationEq k Q.u w ≠ 0 := (transcendentalAnd_iff_existsDerivation_ne (transcendentalAnd2 Q)).1 hw
  have hp := (Fact.out : p.Prime).two_le
  by_cases h0 : h = 0
  · have : subOneSub_lt p w h = 0 := by
      have e := subOne_add_eq_subOne_add_subOne p hw 0 0
      rw [add_zero] at e
      rw [h0]
      linear_combination -e
    rw [this, zero_mul, map_zero]
    exact zero_le
  by_cases hc : subOneSub_lt p w h = 0
  · rw [hc, zero_mul, map_zero]
    exact zero_le
  have key := add_existsDerivation_div_le p hw Q h0 hc
  rw [existsDerivationVariableDef] at key
  rw [Q.one_eq10 (mul_ne_zero h0 hd), Q.mul_eq_add3 h0 hd] at hh
  rw [Q.one_eq10 (mul_ne_zero hc hd), Q.mul_eq_add3 hc hd, WithZero.exp_le_exp]
  rw [WithZero.exp_le_exp] at hh
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e1 : (-(M : ℤ)) / p ≤ (Q.fn66 h + Q.fn66 (existsDerivationEq k Q.u w)) / p :=
      Int.ediv_le_ediv hp0 (by omega)
  have e2 : -((M : ℤ) - 1) ≤ (-(M : ℤ)) / p := by
    rw [Int.le_ediv_iff_mul_le hp0]
    have : (2 : ℤ) ≤ M := by exact_mod_cast hM
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp
    nlinarith
  omega

section Sec52

variable {x : F} [Struct69 k k⟮x⟯] {w : k⟮x⟯} (hwK : TranscendentalAndIsSeparable k w) (t3 : TranscendentalAndIsSeparable k (w : F))
  (b : fn3 k k⟮x⟯)

def eqSumMem : F →ₗ[k] k where
  toFun h := ∑ Q ∈ ((RingHomEquivAdd.mulSum (IntermediateField.val k⟮x⟯)).abs_eq_finite b).toFinset,
      mul3 k (w : F) Q h - mul3 k w b (Algebra.trace k⟮x⟯ F h)
  map_add' h h' := by
    simp only [mul_add_eq_mul3 t3, Finset.sum_add_distrib, map_add, mul_add_eq_mul3 hwK]
    ring
  map_smul' a h := by
    rw [← algebraMap_smul k⟮x⟯ a h, map_smul, smul_eq_mul, mul_algebraMap_mul_eq hwK, algebraMap_smul,
      Algebra.smul_def]
    simp only [mul_algebraMap_mul_eq t3, ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]
    ring

theorem eqSum_eq_sum_mem (h : F) : eqSumMem hwK t3 b h =
    ∑ Q ∈ ((RingHomEquivAdd.mulSum (IntermediateField.val k⟮x⟯)).abs_eq_finite b).toFinset,
      mul3 k (w : F) Q h - mul3 k w b (Algebra.trace k⟮x⟯ F h) := rfl

theorem eqSum_eq_zero (hb : b.fn66 w = 1) {h : F}
    (hh : ∀ Q : fn3 k F, (RingHomEquivAdd.mulSum (IntermediateField.val k⟮x⟯)).eq52 Q = b →
      Q.1 (h * existsDerivationEq k Q.u (w : F)) ≤ 1) : eqSumMem hwK t3 b h = 0 := by
  rw [eqSum_eq_sum_mem]
  rw [Finset.sum_eq_zero fun Q hQ => mul_eq_zero13 t3 Q
    (hh Q ((RingHomEquivAdd.abs_eq_finite _ b).mem_toFinset.1 hQ)), zero_sub, neg_eq_zero]
  refine mul_eq_zero13 hwK b ?_
  rw [map_mul]
  exact mul_le_one' (one_trace_le_one w hwK t3 b hb h hh)
    (one_existsDerivation_le_one b ((b.zero_le_le w).1 (by omega)))

theorem eqSum_existsDerivation_eq_zero (G : F) : eqSumMem hwK t3 b (existsDerivationEq k (w : F) G) = 0 := by
  rw [eqSum_eq_sum_mem]
  rw [Finset.sum_eq_zero fun Q _ => mul_existsDerivation_eq_zero3 t3 Q G, trace_existsDerivation_eq_existsDerivation w hwK t3,
    mul_existsDerivation_eq_zero3 hwK, sub_zero]

theorem eqSum_existsDerivation_div_eq {f : F} (hf : f ≠ 0) :
    eqSumMem hwK t3 b (existsDerivationEq k (w : F) f / f) = 0 := by
  rw [eqSum_eq_sum_mem]
  have hN : Algebra.norm k⟮x⟯ f ≠ 0 := coordIdx_ne_zero (RingHomEquivAdd.mulSum (IntermediateField.val k⟮x⟯)) hf
  have fn94 : b.fn66 (Algebra.norm k⟮x⟯ f) = _ := coordIdx_eq_sum_mem (RingHomEquivAdd.mulSum (IntermediateField.val k⟮x⟯)) b f
  rw [Finset.sum_congr rfl fun Q _ => mul_existsDerivation_div_eq t3 Q hf, trace_existsDerivation_div_eq w hwK t3 hf,
    mul_existsDerivation_div_eq hwK b hN, sub_eq_zero, fn94]
  push_cast
  rfl

theorem eqSum_eq_eqSum_subOne (p : ℕ) [Fact p.Prime] [CharP F p] (hx : TranscendentalAndIsSeparable k x) (h : F) :
    eqSumMem hwK t3 b h = eqSumMem hwK t3 b (subOneSub_lt p (w : F) h) ^ p := by
  have : CharP k⟮x⟯ p := (algebraMap k⟮x⟯ F).charP (algebraMap k⟮x⟯ F).injective p
  have : CharP k p := (algebraMap k F).charP (algebraMap k F).injective p
  rw [eqSum_eq_sum_mem, eqSum_eq_sum_mem]
  rw [sub_pow_char, sum_pow_char, trace_subOne_eq_subOne p hx w hwK t3,
    mul_subOne_pow_eq_mul p hwK]
  simp only [mul_subOne_pow_eq_mul p t3]

theorem eqSum_eq_zero_of_mulSum_eq (hx : TranscendentalAndIsSeparable k x) (hb : b.fn66 w = 1) :
    ∀ (M : ℕ) (h : F), (∀ Q : fn3 k F, (RingHomEquivAdd.mulSum (IntermediateField.val k⟮x⟯)).eq52 Q = b →
      Q.1 (h * existsDerivationEq k Q.u (w : F)) ≤ WithZero.exp (M : ℤ)) → eqSumMem hwK t3 b h = 0
  | 0, h, hh => eqSum_eq_zero hwK t3 b hb fun Q hQ => by
      simpa using hh Q hQ
  | 1, h, hh => by
      have hS := fun Q => ((RingHomEquivAdd.mulSum (IntermediateField.val k⟮x⟯)).abs_eq_finite b).mem_toFinset
          (a := Q)
      obtain ⟨f, a, hf, hreg⟩ := mem_ne_zero_and t3
        ((RingHomEquivAdd.mulSum (IntermediateField.val k⟮x⟯)).abs_eq_finite b).toFinset (h := h) fun Q hQ => by
          simpa using hh Q ((hS Q).1 hQ)
      have := eqSum_eq_zero hwK t3 b hb fun Q hQ => hreg Q ((hS Q).2 hQ)
      rw [map_sub, map_sum, sub_eq_zero] at this
      rw [this]
      refine Finset.sum_eq_zero fun Q hQ => ?_
      rw [← Algebra.smul_def, map_smul, eqSum_existsDerivation_div_eq hwK t3 b (hf Q hQ), smul_zero]
  | M + 2, h, hh => by
      have hS := fun Q => ((RingHomEquivAdd.mulSum (IntermediateField.val k⟮x⟯)).abs_eq_finite b).mem_toFinset
          (a := Q)
      have e : ((M + 2 : ℕ) : ℤ) - 1 = ((M + 1 : ℕ) : ℤ) := by push_cast; ring
      by_cases hk : ((M + 2 - 1 : ℕ) : k) ≠ 0
      · obtain ⟨G, hG⟩ := one_sub_existsDerivation_mul t3
          ((RingHomEquivAdd.mulSum (IntermediateField.val k⟮x⟯)).abs_eq_finite b).toFinset (M := M + 2) (by omega)
          hk fun Q hQ => hh Q ((hS Q).1 hQ)
        have := eqSum_eq_zero_of_mulSum_eq hx hb (M + 1) (h - existsDerivationEq k (w : F) G)
          fun Q hQ => e ▸ hG Q ((hS Q).2 hQ)
        rwa [map_sub, eqSum_existsDerivation_eq_zero, sub_zero] at this
      · push Not at hk
        have hp0 : ringChar k ≠ 0 := fun e0 => by
          have := (CharP.cast_eq_zero_iff k (ringChar k) (M + 2 - 1)).1 hk
          rw [e0, zero_dvd_iff] at this
          omega
        have hpp : (ringChar k).Prime := (CharP.char_is_prime_or_zero k _).resolve_right hp0
        have : Fact (ringChar k).Prime := ⟨hpp⟩
        have : CharP F (ringChar k) := charP_of_injective_algebraMap (algebraMap k F).injective _
        rw [eqSum_eq_eqSum_subOne hwK t3 b (ringChar k) hx h,
          eqSum_eq_zero_of_mulSum_eq hx hb (M + 1) _ fun Q hQ =>
            e ▸ one_subOne_mul_existsDerivation (ringChar k) t3 Q (M := M + 2) (by omega) (hh Q hQ),
          zero_pow hpp.ne_zero]

end Sec52

theorem sum_mulSum_eq_mul {x : F} (hx : TranscendentalAndIsSeparable k x)
    [Struct69 k k⟮x⟯] (w : k⟮x⟯) (hwK : TranscendentalAndIsSeparable k w) (t3 : TranscendentalAndIsSeparable k (w : F)) (b : fn3 k k⟮x⟯)
    (hb : b.fn66 w = 1) (h : F) :
    ∑ᶠ (Q : fn3 k F) (_ : (RingHomEquivAdd.mulSum (IntermediateField.val k⟮x⟯)).eq52 Q = b),
      mul3 k (w : F) Q h = mul3 k w b (Algebra.trace k⟮x⟯ F h) := by
  rw [sum_eq_sum_mem_toFinset (RingHomEquivAdd.mulSum (IntermediateField.val k⟮x⟯)) b fun Q => mul3 k (w : F) Q h]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ Q ∈ ((RingHomEquivAdd.mulSum (IntermediateField.val k⟮x⟯)).abs_eq_finite b).toFinset,
      Q.1 (h * existsDerivationEq k Q.u (w : F)) ≤ WithZero.exp (M : ℤ) := by
    refine ⟨((RingHomEquivAdd.mulSum (IntermediateField.val k⟮x⟯)).abs_eq_finite b).toFinset.sup
      fun Q => (-Q.fn66 (h * existsDerivationEq k Q.u (w : F))).toNat, fun Q hQ => ?_⟩
    by_cases h0 : h * existsDerivationEq k Q.u (w : F) = 0
    · rw [h0, map_zero]
      exact zero_le
    rw [Q.one_eq10 h0, WithZero.exp_le_exp]
    have h1 := Finset.le_sup (f := fun Q : fn3 k F => (-Q.fn66 (h * existsDerivationEq k Q.u (w : F))).toNat) hQ
    have h2 := Int.self_le_toNat (-Q.fn66 (h * existsDerivationEq k Q.u (w : F)))
    omega
  have := eqSum_eq_zero_of_mulSum_eq hwK t3 b hx hb M h fun Q hQ =>
    hM Q (((RingHomEquivAdd.mulSum (IntermediateField.val k⟮x⟯)).abs_eq_finite b).mem_toFinset.2 hQ)
  rwa [eqSum_eq_sum_mem, sub_eq_zero] at this

end ExplicitBounds2.NSLeExpSub
