module
public import Arithmetic.CoreLib.JetTheory.ListTermConstraint
public import Arithmetic.CoreLib.JetTheory.Jet.Basic

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory

def intPtEqGt (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {n : ℕ} (z : WittPt (ZMod (p ^ n))) : Jet.WittPt p (Fin 7) K :=
  Jet.intPt p K fun l => ((z l).val : ℤ)

def constraintSpace (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (N : ℝ) :
    Constraint (WittPt (ZMod (p ^ n))) → Submodule K (Jet.TruncDual p (Jet.eqOneDef n) K N)
  | .t z T θ => Jet.annih p (Jet.eqOneDef n) K N (Jet.vanishAt (Jet.eqOneDef n) K (intPtEqGt p K z) (Jet.indWt T) (θ * N))
  | .c ω γ => Jet.annih p (Jet.eqOneDef n) K N (Jet.wtLT p (Jet.eqOneDef n) K (fun l => (ω l : ℝ)) (γ * N))

def finrankSubFinrank {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A B : Submodule K V) : ℝ :=
  (Module.finrank K ↥(A ⊔ B) : ℝ) - Module.finrank K B

def finrankSubEvalConstraintSpace : factPrimeImp := fun p _ n N x y =>
  finrankSubFinrank (x.eval (constraintSpace p (ModP.Fbar p) n N)) (y.eval (constraintSpace p (ModP.Fbar p) n N)) /
    Module.finrank (ModP.Fbar p) (Jet.TruncDual p (Jet.eqOneDef n) (ModP.Fbar p) N)

end CoreLib.JetTheory
