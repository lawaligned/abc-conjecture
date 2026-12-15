import Arithmetic.ExplicitBounds.SubspaceTheorem.LeImpKappa
import Arithmetic.ExplicitBounds.SubspaceTheorem.ProdMemFilterEqGt
import Arithmetic.ExplicitBounds.SubspaceTheorem.LeImpKappa6
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
def kappa28 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa23 kappa25 kappa26 kappa27

def ComputableEqGt : Prop :=
  Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => kappa28 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

end ExplicitBounds2.SubspaceTheorem2
