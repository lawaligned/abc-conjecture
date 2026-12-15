module

public import Arithmetic.CoreLib.JetTheory.FrobLimitZeroFbarEqZero
public import Arithmetic.CoreLib.JetTheory.FrobLimitZeroFbarEqZeroTheoremFbar
public import Arithmetic.CoreLib.JetTheory.InvFunBasisVecMul

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace CoreLib.JetTheory.NSEqEqDilatransvection
open MetricCone CoreLib.ModP
variable {p m : ℕ} [Fact p.Prime] {Ω : FinSystem.{0} (Fbar p)} {κ : ℝ} (X : ActSysActionStruct m Ω κ) {a b : ℕ} (h : a ≠ b)

abbrev toLpAbbrevZMod (a b : ℕ) : Struct66 Ω := X.toLpDefSingleOne (fn267 a b)
abbrev fn257 (a b : ℕ) (s : ZMod (p ^ (m + 1))) : Ω.F := X.ζ (field27 0 a b s)
abbrev fn176 (a b : ℕ) (s : OnePoint (Fbar p)) : Ω.F := frobLimitZeroFbarEqZero (X.singleOneTheoremImpEq a) (fn257 X a b 1) s
abbrev frobLimitBasisVecOne (a b : ℕ) (s : OnePoint (Fbar p)) : Ω.F := frobLimitZeroFbarEqZeroTheoremFbar (X.ζ (fn287 (basisVec a))) (fn257 X a b 1) (X.ζ (fn287 (basisVec b))) s

omit [Fact p.Prime] in
theorem orAt2 (v : VecPow p m) : OrAtTopDef (fn287 v) := .inl (Submodule.fg_span_singleton v)
theorem singleOne_lawOn_eq_zero (a : ℕ) (c : ℝ) : (X.singleOneTheoremImpEq a).up.lawOn {c} = 0 := by
  rw [X.singleOne_eq_basisVec, X.lawOn_eq_basisVec_zero (a := a) Finsupp.single_eq_same, X.basisVec_zero_lawOn_eq]

include h
theorem toLp_eq_span_basisVec : (toLpAbbrevZMod X a b).up = X.ζ (.span _ {basisVec a, basisVec b}) := by rw [(X.toLp_eq_supportedAbs_one _ (eq_mem_finset_one h)).1, supportedAbs_one_eq_span h]
theorem toLp_pred2 (s : ZMod (p ^ (m + 1))) : (toLpAbbrevZMod X a b).Pred64 (fn257 X a b s) :=
  X.toLp_pred (.inl (field175 0 s)) (pred46 ((field_le_span_basisVec 0 s).trans (supportedAbs_one_eq_span h).ge))
theorem toLp_pred3 (s : OnePoint (Fbar p)) : (toLpAbbrevZMod X a b).Pred64 (fn176 X a b s) :=
  pred_frobLimit (X.toLp_pred_toLp_and _ _).1 (toLp_pred2 X h 1) (X.toLp_pred_toLp_and _ _).2 s

theorem singleOne_field_toLp_eq : (X.singleOneTheoremImpEq a).field98 ⊞₂ (toLpAbbrevZMod X a b).up = X.ζ (fn287 (basisVec b)) := by
  rw [X.singleOne_field_eq_one, toLp_eq_span_basisVec X h, X.field133.mod _ _ (.inr (atTop4 1 a)) (.inl (span_struct _ _)), one_span_basisVec_eq, one_span_eq h,
    X.field133.top, eq70, zero_eq]

theorem frobLimit_eq_toLp (s : OnePoint (Fbar p)) : frobLimitBasisVecOne X a b s = fn176 X a b s ⊞₂ (toLpAbbrevZMod X a b).up := by
  rw [frobLimitBasisVecOne, ← singleOne_field_toLp_eq X h, ← X.singleOne_eq_basisVec]
  exact frobLimit_eq_frobLimit (X.toLp_pred_toLp_and _ _).1 (toLp_pred2 X h 1) (X.toLp_pred_toLp_and _ _).2 s

theorem frobLimit_one_fbar_eq : frobLimitBasisVecOne X a b (1 : Fbar p) = fn257 X a b 1 ⊞₂ (toLpAbbrevZMod X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := absEq_zero_eq_basisVec (p := p) (m := m) h
  have fib := X.field133.zMod2 g 1
  rw [spanAbs_eq_field_zero h₀ h₁, spanAbs_eq_field_zero h₀ h₁, h₀, h₁, ZMod.val_one, Nat.cast_one, eq70, ← toLp_eq_span_basisVec X h] at fib
  have one : ptEmb (K := Fbar p) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : Fbar p) :=
    congrArg OnePoint.some (map_one (algebraMap (ZMod p) (Fbar p)))
  rwa [one] at fib

theorem one_fbar_eq_one : fn176 X a b (1 : Fbar p) = fn257 X a b 1 :=
  (toLpAbbrevZMod X a b).opposite2.aux340 (toLp_pred3 X h _) (toLp_pred2 X h 1) ((frobLimit_eq_toLp X h _).symm.trans (frobLimit_one_fbar_eq X h))

theorem invFun_smul_frobLimit_eq (s : Fbar p) : X.a (invFunBasisVecMul p m a b) • frobLimitBasisVecOne X a b s = frobLimitBasisVecOne X a b (1 - s : Fbar p) := by
  obtain ⟨g, h₀, h₁⟩ := absEq_zero_eq_basisVec (p := p) (m := m) h
  have base := congrArg (ProjLine.DefEqEq.eq20 · ((1 - s : Fbar p) : OnePoint (Fbar p))) (X.field133.base g)
  simp only [zero_eq_frobLimit, spanAbs_eq_field_zero h₀ h₁, h₀, h₁] at base
  rw [frobLimitBasisVecOne, smul_frobLimit_eq_frobLimit_smul, X.smul_eq_eqEq _ (orAt2 _), X.smul_eq_eqEq _ (orAt2 _), X.smul_eq_eqEq _ (.inl (field175 0 1)), eqEq_eq_one, eqEq_eq_one,
    eqEq_invFun_field_zero h, invFun_one_basisVec_eq_basisVec_add_basisVec h, invFun_one_basisVec_eq_sub_basisVec h, sub_eq3, ← frobLimit_one_sub_fbar]
  exact base.symm

theorem invFun_smul_eq_one (s : Fbar p) : X.a (invFunBasisVecMul p m a b) • fn176 X a b s = fn176 X a b (1 - s : Fbar p) := by
  have fix := X.theorem_toLp_eq_toLp (eqEq_invFun3 (p := p) (m := m) h)
  have up : X.a (invFunBasisVecMul p m a b) • (toLpAbbrevZMod X a b).up = (toLpAbbrevZMod X a b).up := congrArg Struct66.up fix
  have field98 : X.a (invFunBasisVecMul p m a b) • (toLpAbbrevZMod X a b).field98 = (toLpAbbrevZMod X a b).field98 := congrArg Struct66.field98 fix
  have pred5 := carrierEqAbs.pred5 (X.a (invFunBasisVecMul p m a b)) (toLp_pred3 X h s)
  rw [up, field98] at pred5
  refine (toLpAbbrevZMod X a b).opposite2.aux340 pred5 (toLp_pred3 X h _) ?_
  rw [← frobLimit_eq_toLp X h, ← invFun_smul_frobLimit_eq X h, frobLimit_eq_toLp X h, carrierEqAbs.smul_eq_smul, up]

theorem invFun_smul_eqMap_singleOne (D : ℕ) (t : (Fbar p)ˣ) : X.a (invFunBasisVecMul p m a b) • eqMapEndOne ((X.singleOneTheoremImpEq a).tor p D t)⁻¹ • fn257 X a b 1 =
    X.a (invFunEqSub a (basisVec b)) • eqMapEndOne ((X.singleOneTheoremImpEq a).tor p D t)⁻¹ • fn257 X a b (-1) := by
  have fix : X.theorem4 (dilatransvectionMonoLapplyOne b (-1)) (X.singleOneTheoremImpEq a) = X.singleOneTheoremImpEq a := X.theorem_toLp_eq_toLp (eqEq_dilatransvectionMono _ b _)
  rw [invFunBasisVecMul, map_mul, mul_smul, ← map_inv, ← mul_smul (X.a (dilatransvectionMonoLapplyOne b (-1))), X.mul_eqMap_tor_eq_eqMap_theorem_tor, fix, mul_smul,
    X.smul_eq_eqEq _ (.inl (field175 0 1)), eqEq_dilatransvectionMono_field_eq h, one_mul, Units.val_neg, Units.val_one]

theorem invFun_basisVec_smul_eqMap (D : ℕ) {σ τ : (Fbar p)ˣ} (e : (σ : Fbar p) + τ = 1) :
    Eq7 (X.a (invFunEqSub a (basisVec b)) • eqMapEndOne ((X.singleOneTheoremImpEq a).tor p D σ)⁻¹ • fn257 X a b (-1))
      (eqMapEndOne ((X.singleOneTheoremImpEq a).tor p D τ)⁻¹ • fn257 X a b 1) (6 / (p : ℝ) ^ D) := by
  have pow : 1 - (σ : Fbar p) ^ p ^ D = (τ : Fbar p) ^ p ^ D := by
    rw [sub_eq_iff_eq_add', ← add_pow_char_pow, e, one_pow]
  have left := (frobLimit_fbar_pow_fbar (singleOne_lawOn_eq_zero X a) (one_fbar_eq_one X h) D σ).smul (X.a (invFunBasisVecMul p m a b))
  rw [invFun_smul_eq_one X h, invFun_smul_eqMap_singleOne X h, pow] at left
  have both := left.symm.trans (frobLimit_fbar_pow_fbar (singleOne_lawOn_eq_zero X a) (one_fbar_eq_one X h) D τ)
  rwa [← add_div, show (3 : ℝ) + 3 = 6 by norm_num] at both

theorem singleOne_pred_one (D : ℕ) : (X.singleOneTheoremImpEq a).Pred55 p D 1 (fn257 X a b 1) :=
  pred_one2 p (mulAdd_sub_one (singleOne_lawOn_eq_zero X a) (one_fbar_eq_one X h)) D

end CoreLib.JetTheory.NSEqEqDilatransvection
