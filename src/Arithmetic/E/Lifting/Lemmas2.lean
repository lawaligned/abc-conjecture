import Arithmetic.E.Lifting.Lifts

noncomputable section
namespace Arithmetic2.E.Lifting
open CoreLib CoreLib.ModP

theorem defPred6 : DefPredOrderOne := by
  intro K n s _ _ w p
  have ok := w.ok
  have ht : (10 : ℝ) ^ 6 ≤ Arithmetic2.NSDef.fn284 s := (Arithmetic2.NSDef.le204 le_rfl).trans ok.1
  have h6 : Arithmetic2.NSDef.fn284 s ≤ s.lam := by
    simpa using ok.pow_le_lam (a := 1) (by have := w.exponent; omega)
  have h8 : s.lam ≤ s.J := by simpa using ok.lam_pow_le (a := 1) (by have := K.le5; omega)
  have tendstoAtTop : 2 ≤ s.J := by linarith
  have h9 : 2 * s.J ≤ s.J ^ 10 := by
    have : s.J ≤ s.J ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hp : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) := p.2.1
  have h0 : 0 < Arithmetic2.NSDef.fn284 s := by linarith
  refine ⟨⟨?_, by rw [Arithmetic2.NSDef.invPow]; positivity, ?_, by linarith, by linarith⟩, rfl, ht,
    (Arithmetic2.NSDef.le247 (n : ℝ)).trans ok.1, ok.pow_le_lam w.exponent⟩
  · exact_mod_cast (show (7 : ℝ) ≤ ((p.1 : ℕ) : ℝ) by linarith)
  · rw [Arithmetic2.NSDef.invPow, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith

end Arithmetic2.E.Lifting
