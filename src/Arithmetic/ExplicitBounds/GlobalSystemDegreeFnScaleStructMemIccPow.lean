import Arithmetic.ExplicitBounds.ScaleStructLogLe.IccPowMul

open scoped NNReal
namespace ExplicitBounds2
open CoreLib CoreLib.NSAbsFinEq CoreLib.NSAbsFinEq.NSEq21 MetricCone

def GlobalSystemDegreeFnScaleStructMemIccPow : Prop := ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (W : ScaleStructLogLe d n),
  ∀ P ∈ iccPowMul W.scale,
  AddFintypeDecidableEq (W.eq32 P) (pow2 W.scale W.fieldOneDiv) (sumMemInvPowMulLogRatio W.scale W.fieldOneDiv)
    (fn289 W.field56 W.scale) ∧
  JetTheory.Struct18 (W.field128 P) (JetTheory.sumMemUpperEndPowSub (invPow W.scale) W.fieldOneDiv) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod ((P : ℕ) ^ n))
    (a : σ × Fin n → ℝ≥0), IsUniform (fun ω α => E α ω) →
    dist (W.field128 P E a) (W.eq32 P E a) ≤ W.field21 * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Omega → ZMod ((P : ℕ) ^ n)) a
    (β : σ → (ZMod ((P : ℕ) ^ n))ˣ), IsUniform (fun ω α => E α ω) →
    W.eq32 P (fun α ω => β α * E α ω) a = W.eq32 P E a

theorem globalSystem6 : GlobalSystemDegreeFnScaleStructMemIccPow := by
  intro A d n W P hP
  have hP' := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
  have h₀ : (0 : ℝ) ≤ 2 * W.scale ^ 10 := by positivity
  have hlo : W.scale ^ 10 ≤ (P : ℕ) := Nat.ceil_le.1 hP'.1
  have hhi : ((P : ℕ) : ℝ) ≤ 2 * W.scale ^ 10 := (Nat.le_floor_iff h₀).1 hP'.2
  obtain ⟨𝒥, x2, -⟩ := W.leMemField.eq32
  have h6 := (x2 P hlo hhi).2
  have x3 := W.field38 P hlo hhi
  refine ⟨?_, x3.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [h6]
    exact addFintype_sum_mem_pow _ _ (zero_invPow_and_invPow_one W.leMemField.field167) fun x hx =>
      ⟨(W.leMemField.mem x hx).1, (W.leMemField.mem x hx).2.trans pow_le5⟩
  · refine (x3.imp2 E a hE).trans_eq ?_
    rw [ScaleStructLogLe.field21]
    push_cast
    ring
  · rw [h6]
    exact (𝒥 P hlo hhi).unit E _ β hE

end ExplicitBounds2
