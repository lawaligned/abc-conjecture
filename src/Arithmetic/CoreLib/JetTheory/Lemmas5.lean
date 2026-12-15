module
public import Arithmetic.CoreLib.JetTheory.ProdVarTDep
public import Arithmetic.CoreLib.JetTheory.WeightEqMapDomainOneOneEq
import Arithmetic.CoreLib.JetTheory.LiftProdVarDepComp

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem aux345 {c : ℕ → ℕ} (hc : ZeroEqOneEqOne p c) {K : Type} [Field K] [CharP K p] [Infinite K] {E : Type} [Ring E]
    [Algebra K E] (D : ℕ) {t : Mon (oneAddOne dep) →₀ E} (ht : ZeroEqOneAddWittPt p K t)
    (h6 : ∀ I (β : VarT dep), p ^ (D + β.1.2 + 1) ≤ pdeg p I β → t I = 0) :
    ∃ ϱ ν, Lift p K D t (prodVarTDep p dep c K) ϱ ν := by
  obtain ⟨A, _, _, f, T, hf, hT, hcoeff, x2⟩ := ht.injective_and_zeroConstant_and
  obtain ⟨n, M, h, hM, x3⟩ := NSDepLeMem.aux426 hc ht h6 hf hT hcoeff x2
  obtain ⟨M', ν, g⟩ := h.depLe hc
  exact ⟨_, _, NSDepLeMem.lift_prodVar_dep_comp hc h g hM x3⟩

end CoreLib.JetTheory.Jet
