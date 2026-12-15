import Arithmetic.Assembly.LiftsImp
import Arithmetic.Assembly.FlatMapEqGtTrueFalse
import Arithmetic.ExplicitBounds.ZeroZero.MemInsertPowPowLe
import Arithmetic.ExplicitBounds.Abc.Lemmas2

noncomputable section
namespace Arithmetic2.Assembly
open CoreLib CoreLib.NSAbsFinEq E E.Lifting

theorem neZero13 (scale : ZeroLtImpOneLe) (hL : GlobalSystemDegreeFnStruct) {T : Problem} {eq45 : T.V → ℝ}
    {s : JetTheory.ZeroZero2} {m Q₀ : ℕ} {J : ℝ} (hyp : NSAbsSomeEq.LeLe T s m) (hl : ∀ r ∈ T.rules, 0 ≤ eq45 r.z ∧ eq45 r.z ≤ T.k)
    (tendstoAtTop : liftBound T.n m ≤ J) (h6 : (100 * m ^ 3) ^ 12 ≤ Q₀) : NeZeroImpLogPlusLe T eq45 s m Q₀ J := by
  obtain ⟨field53⟩ := G.pred39
  obtain ⟨A⟩ := nonempty_globalSystem field53
  obtain ⟨d⟩ := nonempty_degreeFn A
  obtain ⟨-, n0, hQ, h8⟩ := ExplicitBounds2.ZeroZero2.le_and_zero_lt hyp
  have eqGt23 : 10 ^ 6 * (ExplicitBounds2.maxDefMulPow 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ h8
    have h₁ : ExplicitBounds2.maxDefMulPow 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold ExplicitBounds2.maxDefMulPow; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (ExplicitBounds2.maxDefMulPow 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, x2, hK, depth⟩ := scale T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [liftBound, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) tendstoAtTop)
  have hT : 10 ^ 6 * ((ExplicitBounds2.maxDefMulPow 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ x2
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 eqGt23)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := ExplicitBounds2.ZeroZero2.mem_insertPow_pow_le (logLe_liftExp_mul hT hK (log_le4 n0 hT hK depth)) hQ h8 x2
  obtain ⟨S, num, le24, sizes⟩ := hL d (ExplicitBounds2.Abc.NSAddMulSqrt.struct19 d) T.n J t _ n0 hT hK depth s₁ s₂
  exact neZero8 ⟨num, le24, hQ, n0, h8, x2, sizes⟩ hyp hl ((Nat.cast_nonneg _).trans tendstoAtTop) h6

theorem zeroLt20 : ZeroLtImpGlobalSystem := fun scale hL T _ _ m _ hyp hl tendstoAtTop =>
  have hQ := (ExplicitBounds2.ZeroZero2.le_and_zero_lt hyp).2.2.1
  neZero13 scale @hL hyp hl tendstoAtTop
    (((Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans
      (Nat.le_self_pow (by unfold liftExp; omega) _))

end Arithmetic2.Assembly
