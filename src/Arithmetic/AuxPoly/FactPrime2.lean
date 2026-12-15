import Arithmetic.AuxPoly.WdegOneLe
import Arithmetic.CoreLib.JetTheory.SpanAbsLeSpanAbs

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.AuxPoly
open CoreLib.JetTheory.Jet

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} {q : Ideal (Alg K (constDep r n))}

private theorem wdegOne_add {θ : ℝ} {A B : Alg K (constDep r n)} (hA : WdegOneLe p q θ A) (hB : WdegOneLe p q θ B) :
    WdegOneLe p q θ (A + B) := fun I hI => by
  rw [map_add]
  exact q.add_mem (hA I hI) (hB I hI)

private theorem wdegOne_add_mul {s t : ℝ} {A B : Alg K (constDep r n)} (hA : WdegOneLe p q s A) (hB : WdegOneLe p q t B) :
    WdegOneLe p q (s + t) (A * B) := by
  classical
  intro I hI
  rw [mul_eq_sum_mem2]
  refine Ideal.sum_mem _ fun x hx => ?_
  have h6 : wdeg p 1 x.1 + wdeg p 1 x.2 = wdeg p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, wdeg_add_eq_wdeg_add_wdeg]
  by_cases h₁ : wdeg p 1 x.1 ≤ s
  · exact Ideal.mul_mem_right _ _ (hA _ h₁)
  · exact Ideal.mul_mem_left _ _ (hB _ (by linarith))

theorem factPrime99 : FactPrimeFieldIdealAlg := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR
  have base : ∀ A ∈ spanAbsExistsMonDep p c Q, WdegOneLe p q δ A := fun A hA I hI =>
    hq (AuxPoly.spanAbs_le_spanAbs3 (by linarith) Q (AuxPoly.mem_spanAbs_add_wdeg hA I))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  induction k generalizing R with
  | zero => simpa using base R (by simpa using hR)
  | succ k ih =>
    rw [pow_succ] at hR
    have h : WdegOneLe p q ((k + 1 : ℕ) * δ + δ) R :=
      Submodule.mul_induction_on hR (fun a ha b hb => wdegOne_add_mul (ih a (Nat.succ_pos k) ha) (base b hb))
        fun x y hx hy => wdegOne_add hx hy
    convert h using 2
    push_cast
    ring

end Arithmetic2.AuxPoly
