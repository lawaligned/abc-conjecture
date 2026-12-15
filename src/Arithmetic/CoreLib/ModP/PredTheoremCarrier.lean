module

public import Arithmetic.CoreLib.ModP.MulAddModP
public import Arithmetic.CoreLib.ModP.CarrierEqAbsStabMulMem

@[expose] public section

noncomputable section
namespace CoreLib.ModP
open MetricCone Matrix
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem elimZero_eq_infty_one : (elimZeroSub (K := K) OnePoint.infty).1 = !![0, -1; 1, 0] := rfl

theorem elimZero_onePoint_one_eq (a : K) : (elimZeroSub (a : OnePoint K)).1 = !![1, 0; a, 1] := rfl

theorem elimZero_eq_infty_eq : elimZeroSub (K := K) OnePoint.infty = mul7 oneZeroOne oneZeroOneDet_fin_twoDef 1 := by
  refine Subtype.ext ?_
  simp only [elimZero_eq_infty_one, mul7, Matrix.SpecialLinearGroup.coe_mul]
  simp [oneZeroOne, oneZeroOneDet_fin_twoDef]

theorem elimZero_div_zero_one (g : SpecialLinearGroup (Fin 2) K) : ((elimZeroSub (div2 (g 0 0) (g 1 0)))⁻¹ * g) 1 0 = 0 := by
  unfold div2
  split_ifs with h <;>
    simp [elimZero_eq_infty_one, elimZero_onePoint_one_eq, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h]

theorem div_zero_one_zero {s s' : OnePoint K} (h : s ≠ s') :
    ∃ g : SpecialLinearGroup (Fin 2) K, div2 (g 0 0) (g 1 0) = s ∧ div2 (g 0 1) (g 1 1) = s' := by
  induction s using OnePoint.rec with
  | infty =>
    induction s' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => exact ⟨⟨!![0, -1; 1, -b], by simp [det_fin_two]⟩, by simp [div2], by simp [div2]⟩
  | coe a =>
    induction s' using OnePoint.rec with
    | infty => exact ⟨oneZeroOne a, by simp [div2, oneZeroOne], by simp [div2, oneZeroOne]⟩
    | coe b =>
      have hab : b - a ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      refine ⟨⟨!![1, (b - a)⁻¹; a, (b - a)⁻¹ * b], ?_⟩, by simp [div2], ?_⟩
      · rw [det_fin_two_of]
        field_simp
      · simp [div2, hab, mul_right_comm _ b]

theorem theoremCarrier_zero_eq_zero (u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ) : theoremCarrierTheoremCarrierEq u (0 : M.F) = 0 := theoremCarrier_eq fun a => by
  rw [RFiltration.zero_rFiltration_step_zero]
  split_ifs
  exacts [Stab.top _, Stab.bot_bot _]

theorem theoremCarrier_indic_eq_indic {u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ} {T : M.Sub Unit} (h : Stab u.1 T) : theoremCarrierTheoremCarrierEq u (RFiltration.indic T) = RFiltration.indic T :=
  theoremCarrier_eq fun a => by
    rw [RFiltration.indic_step_eq_le]
    split_ifs
    exacts [Stab.top _, h, Stab.bot_bot _]

theorem opposite_theoremCarrier (u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ) {x x' : M.F} (h : RFiltration.Opposite x x') : RFiltration.Opposite (theoremCarrierTheoremCarrierEq u x) (theoremCarrierTheoremCarrierEq u x') := by
  rw [RFiltration.Opposite, ← theoremCarrier_eq_theoremCarrier, h, theoremCarrier_zero_eq_zero]

theorem pred_theoremCarrier {u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'ˣ} {x x' : M.F} {T : M.Sub Unit} (hT : Stab u.1 T)
    (h : RFiltration.Pred37 x x' T) : RFiltration.Pred37 (theoremCarrierTheoremCarrierEq u x) (theoremCarrierTheoremCarrierEq u x') T := by
  rwa [RFiltration.Pred37, ← theoremCarrier_indic_eq_indic hT, inner__theoremCarrier_eq_inner_, inner__theoremCarrier_eq_inner_]
end CoreLib.ModP
