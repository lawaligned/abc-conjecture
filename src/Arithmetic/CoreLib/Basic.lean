module

public import Arithmetic.CoreLib.ProjLine.MapEndLeAndAdd
public import Arithmetic.CoreLib.ISupAlongEq
import Arithmetic.CoreLib.ProjLine.ProdWordUnit

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K} {k : ℕ}

def Indep (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), LatticeSystem.Struct70 𝒰 ι S → LatticeSystem.Struct70 𝒰' κ T →
    FinSystem.dimOf (M := M) (S.fn169 T) = FinSystem.dimOf S * FinSystem.dimOf T
theorem add [Infinite K] {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') (E E' E'' : Data2 M k)
    (hE : ∀ v a, LatticeSystem.Struct70 𝒰 Unit ((E.z v).step a)) (h6 : ∀ v a, LatticeSystem.Struct70 𝒰' Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) (p : K × K) (hp : p ≠ 0) :
    E''.eqGtTheoremPred.eq20 p = E.eqGtTheoremPred.eq20 p ⊞₂ E'.eqGtTheoremPred.eq20 p := by
  let D : Data2 M k :=
    { E'' with R := fun v => E.R v + E'.R v, int := fun v => hz v ▸ (E.int v).box (E'.int v) }
  have ranges : E''.eqGtTheoremPred.eq20 p = D.eqGtTheoremPred.eq20 p := by
    simpa [RFiltration.aux_zero_eq2] using smul_eq_aux_sum D E'' (.refl _) 0 (fun v => ⟨1, (one_smul K _).symm⟩)
      (fun v => by simp [D, RFiltration.aux_zero_eq2]) (by simp) p 1 one_ne_zero
  exact ranges.trans (NSFintypeSubStruct.ProdWordUnit.add (D := E) (D' := E') (D'' := D) ⟨@h, hE, h6, hg.1, hg.2, hz, fun _ => rfl⟩ hp)
end ProjLine
end CoreLib
