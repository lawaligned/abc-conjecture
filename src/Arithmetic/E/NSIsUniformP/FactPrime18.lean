import Arithmetic.E.NSIsUniformP.EqCastSuccAdd

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone

theorem factPrime6 : FactPrimeNeZero6 := by
  intro p _ _ W _ n j k l η Δ D L c E Z y h hj hc hE hi hy α s
  have hc' : Function.Injective fun i => ((c i : ℤ) : AlgebraicClosure (ZMod p)) := fun i i' e =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa using e))
  have i1 : IsUniform (truncMod p j ∘ E) := hE.comp (cardDiv_truncMod_zMod_pow hj)
  have hi' : Indep (truncMod p j ∘ E) Z := hi.mono (fun _ _ e => congrArg (truncMod p j) e) fun _ _ e => e
  obtain ⟨B, hB, hZ'⟩ := i1.aux426 hi'
  have hG := L.good j
  have eqvIsEqvIsEqvIs : EqvIsUniformImp (eqGtOneSubWindowInd D η l j) := eqvIs4 fun _ => (AdmissibleWt.const 1).aux36 (admissibleWt_windowInd (p := p) η l).1
  obtain ⟨opposite2, inPolar, on, -⟩ := aux6 ⟨hG.eqvIsEqvIsEqvIs.inPolar _ i1, (hG.eqvIsEqvIsEqvIs.eqv.dependsOnRV i1).on hB.ge⟩
    ⟨eqvIsEqvIsEqvIs.inPolar _ i1, (eqvIsEqvIsEqvIs.eqv.dependsOnRV i1).on hB.ge⟩ ((hG.aux169 h i1).1.trans hB.top.symm)
  have keep := eqGt_eq_gt_smul_eq_eqGt_ge p hc' opposite2 (fun v => (pred_and_inner__eq_zero_and_inner_ opposite2 ⟨hG.eqvIsEqvIsEqvIs.inPolar _ i1, (hG.eqvIsEqvIsEqvIs.eqv.dependsOnRV i1).on hB.ge⟩
    ⟨inPolar, on⟩ ((hy v).offPart hZ')).1) α s
  simp only [OmegaImpZMod.up, eq70 (α • _), eq70 (((k : ℝ≥0) * α) • _)]
  exact keep

end Arithmetic2.E.NSIsUniformP
