module

public import Arithmetic.CoreLib.ProjLine.GenEqGenOne2
public import Arithmetic.CoreLib.ProjLine.InnerLeInnerAnd
public import Arithmetic.CoreLib.NSBotEqZero.IntegrableEqGtStepSubLeZero

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity LatticeSystem LatticeSystem.Sub
namespace ProjLine.NSEqGenAdd

section Sec149
variable {L : Type*} [ValLattice L]

theorem integralIoi_sub_integralIoi_le_integralIoi {f g k : L → ℝ} (h6 : f ⊥ = 0) (h8 : g ⊥ = 0) (h9 : k ⊥ = 0) (top : f ⊤ - g ⊤ = k ⊤)
    (le : ∀ S, f S - g S ≤ k S) {x : RFiltration L} (hx : (Set.range x.step).Finite) :
    RFiltration.integralIoiZeroStepAdd f x - RFiltration.integralIoiZeroStepAdd g x ≤ RFiltration.integralIoiZeroStepAdd k x := by
  have hf := NSBotEqZero.integrable_eq_gt_step_sub_le_zero h6 hx
  have hg := NSBotEqZero.integrable_eq_gt_step_sub_le_zero h8 hx
  have hk := NSBotEqZero.integrable_eq_gt_step_sub_le_zero h9 hx
  rw [NSBotEqZero.integralIoi_eq_integral_step_sub_le_zero hf, NSBotEqZero.integralIoi_eq_integral_step_sub_le_zero hg, NSBotEqZero.integralIoi_eq_integral_step_sub_le_zero hk, ← integral_sub hf hg]
  refine integral_mono (hf.sub hg) hk fun a => ?_
  dsimp only
  split_ifs <;> linarith [le (x.step a)]
end Sec149

variable {K : Type} [Field K] [Infinite K] {Λ : Struct34 K} {M : FinSystem.{0} K}

namespace EqGenAdd
variable {j : ℕ} {s : OnePoint K} {c : OppositePair M} {F : Pred36 Λ M →o M.Sub Unit} (hF : EqGenAdd j s c F)
include hF

private theorem eqEq_gen_add_sub (y : M.F) (i : ℕ) (𝔟 : SatIsSaturatedNamespace M) (h : 𝔟.BddAboveRangeEq) :
    Pred36.eqEq3 s y (Pred36.gen Λ (j + i) 𝔟 h) - Pred36.eqEq3 s ((Λ.Q j)⁻¹ • c.z) (Pred36.gen Λ (j + i) 𝔟 h) ≤
      inner_ (RFiltration.indic (F (Pred36.gen Λ (j + i) 𝔟 h))) (c.eq54.unit2 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  have scale : ∀ w : M.F, ((Λ.q ^ i : ℕ) : ℝ≥0) • w = Λ.Q (j + i) • (Λ.Q j)⁻¹ • w := fun w => by
    have := (Λ.zero_lt26 j).ne'
    rw [← mul_smul]
    congr 1
    simp only [Struct34.Q, pow_add, Nat.cast_mul] at this ⊢
    rw [mul_right_comm, mul_inv_cancel₀ this, one_mul]
  have eq54 : ∀ w, (c.smul (Λ.q ^ i)).eq54.unit2 w = c.eq54.unit2 w := fun w =>
    RFiltration.ext (funext fun a => hF.smul_pow_unit_eq i _)
  have count := 𝔟.eqEq_sub_eqEq_le_inner_ (ptMatrix_det_ne_zero (Λ.fn21 (j + i) s)) (c.smul (Λ.q ^ i)) (Λ.Q (j + i) • y)
  rw [eq54, smul_eq_ge_zero_smul, smul_eq_ge_zero, scale, scale, FinSystem.FintypeSubImp.unit2, RFiltration.pushforward_smul_eq_smul, ← smul_eq_smul, inner__smul_eq_mul_inner_2] at count
  rw [Pred36.eqEq_gen_eq_eqEq, Pred36.eqEq_gen_eq_eqEq, hF.gen, SatIsSaturatedNamespace.eqEqPtMatrixSmul, SatIsSaturatedNamespace.eqEqPtMatrixSmul, ← sub_div, div_le_iff₀' (NNReal.coe_pos.2 (Λ.zero_lt26 _))]
  exact count

theorem eqEq_sub_eqEq_inv (y : M.F) (x : Pred36 Λ M) : Pred36.eqEq3 s y x - Pred36.eqEq3 s ((Λ.Q j)⁻¹ • c.z) x ≤
    inner_ (RFiltration.indic (F x)) (c.eq54.unit2 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  set z := (Λ.Q j)⁻¹ • c.z
  set w := c.eq54.unit2 y ⊞₂ (Λ.Q j)⁻¹ • c.z'
  refine sub_nonpos.1 (ModularVal.le134 (mem_absExists3 j)
    (f := fun x => Pred36.eqEq3 s y x - Pred36.eqEq3 s z x - inner_ (RFiltration.indic (F x)) w) (fun x ε hε => ?_) ?_ x)
  · have pos : 0 < nrm y + nrm z + nrm w + 1 := by linarith [zero_le_nrm y, zero_le_nrm z, zero_le_nrm w]
    refine ⟨(ε / (nrm y + nrm z + nrm w + 1)) ^ 2, by positivity, fun x' imp2 => ?_⟩
    have root : √(ModularVal.spread x x') ≤ ε / (nrm y + nrm z + nrm w + 1) := Real.sqrt_le_iff.2 ⟨by positivity, imp2.le⟩
    have h₁ := Pred36.eqEq_sub_eqEq_le3 s y x x'
    have h₂ := Pred36.eqEq_sub_eqEq_le3 s z x' x
    have h₃ := (abs_le.1 (RFiltration.aux478 (F x)                 (F x') w)).1
    have h₄ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt     (hF.spread_le x x')) (zero_le_nrm w)
    rw [ModularVal.spread_eq_spread2] at h₂
    rw [le_div_iff₀ pos] at root
    nlinarith [Real.sqrt_nonneg (ModularVal.spread x x')]
  · rintro _ ⟨i, 𝔟, h, rfl⟩
    exact sub_nonpos.2 (hF.eqEq_gen_add_sub y i 𝔟 h)

theorem eqEq_sub_eqEq_le3 (y : M.F) (ξ : DefEqEq Λ M) : DefEqEq.eqEq3 s y ξ - DefEqEq.eqEq3 s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    inner_ (c.eq54.unit2 y ⊞₂ (Λ.Q j)⁻¹ • c.z') (RFiltration.pushforward F hF.val hF.top ξ) := by
  set z := (Λ.Q j)⁻¹ • c.z with hz
  set w := c.eq54.unit2 y ⊞₂ (Λ.Q j)⁻¹ • c.z' with hw
  have cont : ∀ u : M.F, Continuous (DefEqEq.eqEq3 s u : DefEqEq Λ M → ℝ) := fun u =>
    (LipschitzWith.of_le_add_mul ⟨nrm u, zero_le_nrm u⟩ fun ξ η =>
      sub_le_iff_le_add'.1 (DefEqEq.eqEq_sub_eqEq_le_nrm_mul_dist ξ η s u)).continuous
  refine RFiltration.dense_rFiltration_abs_range2.induction (P := fun ξ => DefEqEq.eqEq3 s y ξ - DefEqEq.eqEq3 s z ξ ≤
    inner_ w (RFiltration.pushforward F hF.val hF.top ξ)) (fun ξ hξ => ?_) (isClosed_le ((cont y).sub (cont z))
      (continuous_eq_gt_inner__one.comp (continuous_const.prodMk (RFiltration.lipschitzWith_one_pushforward F hF.val hF.top).continuous))) ξ
  have top : ∀ u : M.F, Pred36.eqEq3 s u (⊤ : Pred36 Λ M) = u.average := fun u => by rw [← Pred36.top_sub_unit_eq, Pred36.eqEq_eq_inner_, RFiltration.inner__indic_top_eq_average]
  have bot : ∀ u : M.F, Pred36.eqEq3 s u (⊥ : Pred36 Λ M) = 0 := fun u => by
    rw [← Pred36.bot_sub_unit_eq, Pred36.eqEq_eq_inner_, RFiltration.indic_bot_eq_zero, inner__zero_eq_zero4]
  have h6 : y.average = z.average + w.average := by
    have law : (c.eq54.unit2 y).average = y.average := by rw [RFiltration.average, FinSystem.FintypeSubImp.unit_lawOn_eq_lawOn2, RFiltration.average]
    rw [hw, RFiltration.average_eq_average_add_average, (c.opposite2.smul _).average, law]
    ring
  have le := integralIoi_sub_integralIoi_le_integralIoi (k := fun x => inner_ (RFiltration.indic (F x)) w) (bot y) (bot z)
    (by rw [hF.bot_bot, RFiltration.indic_bot_eq_zero, inner__zero_eq_zero4]) (by rw [top, top, hF.top, RFiltration.inner__indic_top_eq_average, h6, add_sub_cancel_left])
    (hF.eqEq_sub_eqEq_inv y) hξ
  rw [inner__eq_inner_, RFiltration.inner__eq_integralIoi_eq_gt_inner__indic]
  simpa only [DefEqEq.eqEq3, RFiltration.integralIoiZeroStepAdd, RFiltration.pushforward_step_eq_step, hF.top] using le
end EqGenAdd

end ProjLine.NSEqGenAdd
end CoreLib
