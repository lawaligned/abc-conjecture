import Arithmetic.ExplicitBounds.RothTheorem.MulSubMulCoeff

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

theorem factPrime25 : FactPrimeMvPolynomial := by
  intro p _ n d F hd hF hp hsq
  obtain ⟨α, β, hfac, hα, hαβ⟩ := mul_sub_mul_coeff p d F hd hF hp hsq
  refine ⟨α, β, fun j _ => ?_, fun i => Or.inl (hα i), hαβ⟩
  have key : aevalGenPtFbar p n F = eval₂Hom
      (WittVector.map (algebraMap (ModP.Fbar p) (Alg (ModP.Fbar p) (defMapAlgebraFact n))))
      (genPt p (defMapAlgebraFact n) (ModP.Fbar p))
          (MvPolynomial.map (Int.castRingHom (WittVector p (ModP.Fbar p))) F) := by
    rw [aevalGenPtFbar, coe_eval₂Hom, eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have h6 : aevalGenPtFbar p n F = ∏ i, mapAlgebraMapFbar p n (α i) (β i) := by
    rw [key, hfac, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp [mapAlgebraMapFbar]
  rw [h6]

end ExplicitBounds2.RothTheorem2
