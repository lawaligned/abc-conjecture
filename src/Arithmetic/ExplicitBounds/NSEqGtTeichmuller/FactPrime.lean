import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.SumMemDenNumMem
import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.EvalEqDenPow
import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.FintypeImp
import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.FintypeMv
import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.OneTheoremImp
import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.EqWeightedHomogeneousSubmoduleOne

namespace ExplicitBounds2.NSEqGtTeichmuller

open CoreLib CoreLib.JetTheory.Jet MvPolynomial

theorem aux341 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
    [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) : NSEq.ZeroLtImp5 p K n den num := by
  intro c t hn ht hden hnum x2
  exact ⟨sumMemEqTo p K n den num t, fun N A => sumMem_den_num_eqGt den num t N A,
    sumMem_den_num_one den num hn ht,
    fun τ t₀ γ A h0 hτ hA => sumMem_den_num_mem den num hn hden hnum h0 hτ hA,
    fun b A hb hA hV => eval₂HomMapAlgebraMapEqGt_eq_den_pow den num hn ht hden hnum x2 hb hA hV⟩

theorem factPrime120 : NSEq.FactPrimeField := fun p _ K _ _ n =>
  ⟨fun α β _ _ den num => aux341 p K n α β den num, fintypeImp12 p K n, fintypeMv4 p K n,
    fintypeImp29 p K n, clear p K n⟩

end ExplicitBounds2.NSEqGtTeichmuller
