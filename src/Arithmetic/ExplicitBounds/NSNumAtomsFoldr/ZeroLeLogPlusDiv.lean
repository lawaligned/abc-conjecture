import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.StructImpDepBoolZero

namespace ExplicitBounds2.NSNumAtomsFoldr

theorem zero_le_logPlus_div (T : Arithmetic2.Problem) (Q : ℕ) (J : ℝ) (q : ℕ)
    (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) (hT : T.WellFormed) (tendstoAtTop : 0 < J)
    (hV : Arithmetic2.E.ZeroEqZero T Q J q y e) (r : Arithmetic2.Rule T.ι T.V) (hr : r ∈ T.rules)
    (f : Arithmetic2.Factor T.ι T.V) (hf : f ∈ r.pl) :
    0 ≤ Arithmetic2.logPlus (y r.z f.ϖ) / J ∧ Arithmetic2.logPlus (y r.z f.ϖ) / J ≤ 1 := by
  have h6 : 0 ≤ Arithmetic2.logPlus (y r.z f.ϖ) := Real.log_nonneg (le_max_left _ _)
  have x2 := ((hV.field20 r hr).1 f hf).2.2
  have hτ := (hT.tau f.ϖ).2
  have hk : (0 : ℝ) ≤ 1 / T.k := by positivity
  refine ⟨div_nonneg h6 tendstoAtTop.le, (div_le_one tendstoAtTop).2 ?_⟩
  nlinarith

end ExplicitBounds2.NSNumAtomsFoldr
