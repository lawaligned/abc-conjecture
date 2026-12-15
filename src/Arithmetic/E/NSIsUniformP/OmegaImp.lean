import Arithmetic.E.NSIsUniformP.EqCastSuccAdd

noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP

theorem omegaImp2 : OmegaImpOmega := by
  intro Γ Δ Θ T Z E h hE
  obtain ⟨I, hI⟩ := (h.1.paired h.2.1).paired hE
  have d4 : DependsOn T (I : Set CoordIdx) := fun _ _ e => congrArg (fun x => x.1.1) (hI e)
  have d5 : DependsOn Z (I : Set CoordIdx) := fun _ _ e => congrArg (fun x => x.1.2) (hI e)
  have d6 : DependsOn (paired E T) (I : Set CoordIdx) := fun _ _ e =>
    Prod.ext (congrArg Prod.snd (hI e)) (congrArg (fun x => x.1.1) (hI e))
  obtain ⟨σ, I', aux55, hσ⟩ := disjoint_union_and_existsImp I ∅
  have d7 : DependsOn (permute σ Z) (I' : Set CoordIdx) := by
    simpa using hσ.dependsOn_permute_union_finset (Finset.disjoint_empty_left _) (Z := Z) (by simpa using d5)
  have field101 : Disjoint I I' := (aux55.mono_right Finset.subset_union_left).symm
  have law : EqGt (paired T (permute σ Z)) (paired T Z) :=
    NSImpFinSize.eqGt_paired (indep11 d4 d7 field101) h (fun _ => rfl)
      (NSImpFinSize.eqGt_permute h.2.1 σ)
  obtain ⟨g, hg⟩ := conj' (h.1.paired (h.2.1.permute σ)) (h.1.paired h.2.1) law
  have hT : permute g T = T := congrArg (fun W ω => (W ω).1) hg
  have eqGt5 : permute g (permute σ Z) = Z := congrArg (fun W ω => (W ω).2) hg
  refine ⟨g, hT, ?_⟩
  have key := (indep11 d6 d7 field101).permute g
  rwa [show permute g (paired E T) = paired (permute g E) (permute g T) from rfl, hT, eqGt5] at key

end Arithmetic2.E.NSIsUniformP
