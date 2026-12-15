module

public import Arithmetic.CoreLib.ProjLine.LimUnderEqNrmPow
import Arithmetic.CoreLib.RFiltration.IntegrableEqGtSub

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
namespace NSAux25
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem inner__indic_add_sub {z : M.F} {R : ℕ} (h : IntegralIn z R) (S : M.Sub Unit) {n : ℕ} (hn : 2 * R ≤ n) :
    inner_ (RFiltration.indic S) z + (n - R) * FinSystem.dimOf S = ∑ i ∈ Finset.range n, FinSystem.dimOf (M := M) (S ⊓ z.step (R - i)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [← h.inner__indic_eq2]
    push_cast
    ring
  | succ n hn ih =>
    have hn' : (2 * R : ℝ) ≤ n := by exact_mod_cast hn
    have top : z.step (R - n) = ⊤ := top_unique (h.2.1.ge.trans (z.anti (by linarith)))
    rw [Finset.sum_range_succ, ← ih, top, inf_top_eq]
    push_cast
    ring

theorem sum_mem_range_sum (a : ℕ → ℝ) (n : ℕ) :
    ∑ e ∈ Finset.range n, ∑ j ∈ Finset.range (e + 1), a j = ∑ j ∈ Finset.range n, (n - j : ℝ) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ fun j => ((n + 1 : ℕ) - j : ℝ) * a j,
      Finset.sum_range_succ a, ← add_assoc, ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem le_const_top (𝔟 : SatIsSaturatedNamespace M) : 𝔟 ≤ SatIsSaturatedNamespace.const ⊤ := SatIsSaturatedNamespace.le_iff_le7.2 fun e => le_top.trans (SatIsSaturatedNamespace.const_top_sub_unit e).ge
theorem const_bot_le (𝔟 : SatIsSaturatedNamespace M) : SatIsSaturatedNamespace.const ⊥ ≤ 𝔟 := SatIsSaturatedNamespace.le_iff_le7.2 fun e => (SatIsSaturatedNamespace.const_bot_sub_unit e).le.trans bot_le

private theorem eq_gt_le_zero (r : ℝ) : (fun a : ℝ => if a ≤ 0 then r else 0) =ᵐ[volume] fun a => if a < 0 then r else 0 := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [le_iff_lt_or_eq, show a ≠ 0 from ha, or_false]

theorem integrable_eq_gt_step4 (c : Struct21 M) (χ : SatIsSaturatedNamespace M → ℝ) (h₀ : χ (SatIsSaturatedNamespace.const ⊥) = 0) {r : ℝ}
    (h₁ : χ (SatIsSaturatedNamespace.const ⊤) = r) : Integrable fun a => χ (c.step a) - if a < 0 then r else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have := integrable_eq_gt_sub c.anti c.fin (fun a ha => (le_const_top _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha : c.step a ≤ _).antisymm (const_bot_le _)) χ h₀
  exact this.congr (EventuallyEq.rfl.sub (h₁ ▸ eq_gt_le_zero _))

theorem inner__eq_inner__indic_step_sub {L : Type*} [ValLattice L] (x y : RFiltration L) :
    Integrable (fun a => inner_ (RFiltration.indic (x.step a)) y - if a < 0 then y.average else 0) ∧
      inner_ x y = ∫ a, (inner_ (RFiltration.indic (x.step a)) y - if a < 0 then y.average else 0) :=
  ⟨(x.integrable_eq_gt3 y).congr (EventuallyEq.rfl.sub (eq_gt_le_zero _)),
    (x.inner__eq_inner__indic_step_sub y).trans (integral_congr_ae (EventuallyEq.rfl.sub (eq_gt_le_zero _)))⟩

theorem const_sub_eq_inner_ {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : IntegralIn z R)
    (S : M.Sub Unit) : (SatIsSaturatedNamespace.const S).sub3 g z R = inner_ (RFiltration.indic S) z := by
  rw [← SatIsSaturatedNamespace.eqEq_eq_sub2 hg _ hz, SatIsSaturatedNamespace.const_eqEq_eq_inner_ hg]

theorem limUnder_eq_limUnder (c c' : Struct21 M) : c.limUnderCofiniteEq c' = c'.limUnderCofiniteEq c := by simp only [Struct21.limUnderCofiniteEq, inner__eq_inner_]

theorem sqrt_le4 {x C : ℝ} (hC : 0 ≤ C) (h : x ≤ C * √x) : √x ≤ C := by
  by_contra! lt
  have pos : 0 < √x := hC.trans_lt lt
  nlinarith [Real.mul_self_sqrt (Real.sqrt_pos.1 pos).le]

end NSAux25
end ProjLine
end CoreLib
