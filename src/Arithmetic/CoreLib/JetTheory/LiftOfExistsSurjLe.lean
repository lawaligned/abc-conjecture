module
public import Arithmetic.CoreLib.JetTheory.SurjLeDepProdVarDep
public import Arithmetic.CoreLib.JetTheory.Lemmas5

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet
open MvPolynomial

theorem lift_of_exists_surjLe (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (K : Type) [Field K]
    [CharP K p] [Infinite K] : ∃ π e, SurjLeImp p dep K π e ∧ ∀ (E : Type) [Ring E] [Algebra K E] (D : ℕ)
      (t : Mon (oneAddOne dep) →₀ E), ZeroEqOneAddWittPt p K t → (∀ I (β : VarT dep), p ^ (D + β.1.2 + 1) ≤ pdeg p I β → t I = 0) →
      ∃ ϱ ν, Lift p K D t e ϱ ν := by
  obtain ⟨c, hc⟩ := zeroEq2 (p := p)
  obtain ⟨π, hπ⟩ := surjLe_dep_prodVar_dep (dep := dep) hc K
  exact ⟨π, _, hπ, fun E _ _ D t ht x2 => aux345 hc D ht x2⟩

end CoreLib.JetTheory.Jet
