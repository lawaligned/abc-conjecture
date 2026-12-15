module

public import Arithmetic.CoreLib.JetTheory.ZeroLtProdVar
import Arithmetic.CoreLib.JetTheory.AbsVarTDepEq

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp
open FinSystem LatticeSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace Struct47
variable (S : Struct47 dep) (t : Jet.VarT dep → ℕ)
theorem powOne_eq_powOne (Z : S.Ω.Sub Unit) {Z' : S.Ω.Sub Unit} (h : S.X.Alg S.P ≤ Z') :
    S.powOneComapLift t (Z ⊓ Z') = S.powOneComapLift t Z ⊓ S.powOneComapLift t Z' := by
  rw [powOneComapLift, S.m.lift_inf Z Z' (S.le_alg.trans h), (NSAbsZeroZero.galoisConnection_oneMap_sub_imp S.fn247).u_inf, inf_inf_distrib_left]
  rfl
theorem card_one_dep_eq : (Fintype.card (One3 S.p dep S.P.N) : ℝ) =
    (abs4 (fun β : Jet.VarT dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun _ => NSAbsZeroZero.mem_abs_varT_dep_eq_gt_pow.symm))

private theorem GeneralPosition.zero_le29 {S : Struct47 dep} {t : Jet.VarT dep → ℕ} {C₀ : ℝ} (h : S.GeneralPosition t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos

private theorem dimOfLiftDimOf {Z : S.Ω.Sub Unit} (h : S.X.Alg S.P ≤ Z) :
    dimOf (Z ⊓ S.X.M S.P) - dimOf (S.X.fn272 S.P) ≤ dimOf (S.m.lift Z) ∧
      dimOf (S.m.lift Z) ≤ dimOf (Z ⊓ S.X.M S.P) - dimOf (S.X.fn272 S.P) + 2 * S.P.ε * S.X.relAlgDef S.P := by
  have lower := S.m.dimOfLeDimOf Z
  have upper := S.m.dimOfLe Z
  rw [inf_eq_right.2 (S.le_alg.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (Jet.VarT dep)) ≤ S.P.ε * (2 * S.X.relAlgDef S.P) :=
    mul_le_mul (by nlinarith [NSAbsZeroZero.le_one15 S]) S.mul_pow_card_varT
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.le235]) _)) hε.le
  exact ⟨lower, by linarith⟩

private theorem relAlg_eq_dimOf_sub : S.X.relAlgDef S.P = dimOf (S.X.M S.P) - dimOf (S.X.Alg S.P) := by
  rw [Struct20.relAlgDef, ModularVal.rel, inf_eq_right.2 S.alg_le]
  rfl
end Struct47

theorem fn20 (dep : ι → ℕ) (C₀ : ℝ) : ExistsZeroLeAndZero dep fun S C => ∀ t, S.GeneralPosition t C₀ →
    |Fintype.card (One3 S.p dep S.P.N) * dimOf (S.fn237 t) - S.X.relAlgDef S.P| ≤ C * S.P.ε * S.X.relAlgDef S.P := by
  obtain ⟨C, hC, count⟩ := NSAbsZeroZero.zero_le_and_struct_prodVar_mul_real dep
  refine ⟨2 * (C + (1 + C) * |C₀| + 10 * Fintype.card (Jet.VarT dep)), 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨low, up⟩ := count S
  have hC₀ := ht.zero_le29
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.abs_relAlg_sub_mul
  have x2 := NSAbsZeroZero.mul_real_absZero_varT S
  have hε := S.ok.ε_pos
  have hε₁ := NSAbsZeroZero.le_one15 S
  have hr := S.ok.r_pos
  have hm : 0 ≤ dimOf (S.fn237 t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.card_one_dep_eq]
  set V := volume.real (absZeroZeroSection (Jet.VarT dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have h6 : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.prodVarTDepPowOne * dimOf (S.fn237 t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.prodVarTDepPowOne * dimOf (S.fn237 t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.prodVarTDepPowOne * dimOf (S.fn237 t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (Jet.VarT dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (Jet.VarT dep)) * (S.P.ε * (2 * S.X.relAlgDef S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x2 hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have x3 := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith

private theorem dimOf_top_sub_unit (dep : ι → ℕ) (C₀ : ℝ) : ExistsZeroLeAndZero dep fun S C => ∀ t, S.GeneralPosition t C₀ →
    dimOf (⊤ : S.m.N.Sub Unit) - dimOf (((S.fn237 t).pow _).oneMapEqGt S.fn247 ⊔ S.m.lift (S.X.Alg S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.relAlgDef S.P := by
  obtain ⟨C, hC, count⟩ := NSAbsZeroZero.zero_le_and_struct_exists_prodVar_mul dep
  refine ⟨2 * (C + 2 * |C₀| + 10 * Fintype.card (Jet.VarT dep)) + 2, 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := ht.zero_le29
  have image := NSAbsZeroZero.abs_varT_dep_eq S t ht.high
  have top := (S.dimOfLiftDimOf (le_top (a := S.X.Alg S.P))).2
  have zeroOmit := (S.dimOfLiftDimOf le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.alg_le] at zeroOmit
  have l₂ := (abs_le.1 S.abs_relAlg_sub_mul).2
  have x2 := NSAbsZeroZero.mul_real_absZero_varT S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have h6 : 0 ≤ dimOf (S.fn237 t) - dimOf (S.fn237 t ⊓ S.botEq) := sub_nonneg.2 (strictMono_dimOf_sub_imp.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.prodVarTDepPowOne * (dimOf (S.fn237 t) - dimOf (S.fn237 t ⊓ S.botEq)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (absZeroZeroSection (Jet.VarT dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low h6
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (Jet.VarT dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (Jet.VarT dep)) * (S.P.ε * (2 * S.X.relAlgDef S.P)) := by gcongr
  linarith [S.relAlg_eq_dimOf_sub]

theorem of_existsZero_eq (dep : ι → ℕ) (C₀ : ℝ) : ExistsZeroLeAndZero dep fun S C => ∀ t, S.GeneralPosition t C₀ → ∀ Z, S.X.Alg S.P ≤ Z → Z ≤ S.X.M S.P →
    |dimOf (S.powOneComapLift t Z) - (dimOf Z - dimOf (S.X.Alg S.P))| ≤ C * S.P.ε * S.X.relAlgDef S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, tot⟩ := fn20 dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, x3⟩ := dimOf_top_sub_unit dep C₀
  refine ⟨C₁ + C₂ + 2, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun S hS t ht Z hO hM => ?_⟩
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot S (hS.trans (min_le_left ..)) t ht)
  have field32 := x3 S (hS.trans (min_le_right ..)) t ht
  have aux65 := NSAbsZeroZero.dimOf_oneMap_sub_dimOf S.fn247 ((S.fn237 t).pow _) (S.m.lift Z)
  have below := strictMono_dimOf_sub_imp.monotone (sup_le_sup_left (S.m.mono hO) (((S.fn237 t).pow _).oneMapEqGt S.fn247))
  have above := strictMono_dimOf_sub_imp.monotone (le_top (a := ((S.fn237 t).pow _).oneMapEqGt S.fn247 ⊔ S.m.lift Z))
  obtain ⟨u₁, powMulAddPowAdd⟩ := S.dimOfLiftDimOf (le_top (a := S.X.Alg S.P))
  obtain ⟨z₁, z₂⟩ := S.dimOfLiftDimOf hO
  rw [S.m.lift_top, top_inf_eq] at u₁ powMulAddPowAdd
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [dimOf_eq_pow_eq_card_mul_dimOf] at aux65
  have pos : 0 ≤ C₂ * S.P.ε * S.X.relAlgDef S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.zero_lt_relAlg.le
  rw [Struct47.powOneComapLift, abs_le]
  constructor <;> linarith [S.relAlg_eq_dimOf_sub]

end CoreLib.JetTheory.TransferProp
