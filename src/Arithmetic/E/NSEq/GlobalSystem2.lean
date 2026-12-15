import Arithmetic.E.NSEq.PowLeImpGlobalSystemImpGlobalSystem

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSEq14.Struct35
open CoreLib CoreLib.NSAbsFinEq CoreLib.NSAbsFinEq.NSEq21 MetricCone

private theorem pow_le_and_le {J : ℝ} (tendstoAtTop : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ ExplicitBounds2.iccPowMul J) :
    J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem globalSystem99 : GlobalSystemDegreeFnStruct3 := by
  intro A d n W P hP
  have tendstoAtTop : (0 : ℝ) ≤ W.J := by linarith [W.logLe.le12]
  obtain ⟨h, h'⟩ := pow_le_and_le tendstoAtTop hP
  obtain ⟨𝒥, x2, -⟩ := W.leMemField.eq32
  have eq := (x2 P h h').2
  have B := W.field38 P h h'
  refine ⟨?_, B.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [eq]
    exact addFintype_sum_mem_pow (𝒥 P h h') (fn289 W.b W.t) (zero_invPow_and_invPow_one W.leMemField.field167) fun x hx =>
      ⟨(W.leMemField.mem x hx).1, (W.leMemField.mem x hx).2.trans (by exact_mod_cast pow_le5)⟩
  · refine (B.imp2 E a hE).trans (le_of_eq ?_)
    simp only [Struct35.sqrtMulDef]
    push_cast
    ring
  · rw [eq]
    exact (𝒥 P h h').unit E _ β hE

end Arithmetic2.E.NSEq14.Struct35
