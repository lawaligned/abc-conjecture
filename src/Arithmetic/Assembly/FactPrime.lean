import Arithmetic.Assembly.FactPrimeFintype
import Arithmetic.ExplicitBounds.NSAux.FintypeDecidable

namespace Arithmetic2.Assembly
open CoreLib.JetTheory.TransferProp (Fpbar)
open CoreLib.JetTheory.Jet (TruncJets vanishAt intPt indWt wtLT)

theorem factPrime86 : FactPrimeFintypeDecidableEqDep := by
  intro p _ ι V _ _ dep N e y y' K hy
  suffices h : ConstantTuple.absAtomEqGtAbsEq p dep ((1 - e) * N) y K ≤
      (absAtomEqGtVanishAt p dep N ((1 - e) * N)
        (((K.map (absEqGtOneSub e)).map (G.absEqGtAbsEq y')).map (fn51 e))).comap
        (TruncJets p dep (CoreLib.ModP.Fbar p) ((1 - e) * N)).subtype from fun F hF => h hF
  induction K with
  | atom a =>
    cases a with
    | t z T θ =>
      intro F hF
      have h := ExplicitBounds2.NSAux11.fintypeDecidable36 p dep (y z) (y' z) T T (θ * ((1 - e) * N)) (fun l _ => hy z l)
        le_rfl hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ vanishAt dep (Fpbar p) (intPt p (Fpbar p) (y' z)) (indWt T) (((1 - e) * θ - e + e) * N)
      rw [show ((1 - e) * θ - e + e) * N = θ * ((1 - e) * N) by ring]
      exact h
    | c ω γ =>
      intro F hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ wtLT p dep (Fpbar p) (fun l => (ω l : ℝ)) (((1 - e) * γ + e - e) * N)
      rw [show ((1 - e) * γ + e - e) * N = γ * ((1 - e) * N) by ring]
      exact hF
  | sup x x' ih ih' =>
    intro F hF
    exact ⟨ih hF.1, ih' hF.2⟩
  | inf x x' ih ih' =>
    exact sup_le (ih.trans (Submodule.comap_mono le_sup_left))
      (ih'.trans (Submodule.comap_mono le_sup_right))

end Arithmetic2.Assembly
