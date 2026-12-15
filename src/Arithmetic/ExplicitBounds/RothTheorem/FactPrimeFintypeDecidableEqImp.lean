import Arithmetic.ExplicitBounds.RothTheorem.DefMapAlgebraFact

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

def FactPrimeFintypeDecidableEqImp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (n d j : ℕ)
      (G : MvPolynomial ι ℤ),
    G.IsWeightedHomogeneous w d → j < n →
    (aeval (genPt p (fun _ : ι => n) (ModP.Fbar p)) G).coeff j ∈
      wtEq p (fun _ : ι => n) (ModP.Fbar p) (fun l => (w l : ℝ))
              ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)

end ExplicitBounds2.RothTheorem2
