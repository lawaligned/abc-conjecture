import Arithmetic.ExplicitBounds.NSEqGtImp.GlobalSystemDegreeFnFinsetPrimes
import Arithmetic.CoreLib.ModP.PermutePairedEqPaired
import Arithmetic.ExplicitBounds.OneLeAndFactOne
import Arithmetic.ExplicitBounds.FintypeImp3

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSEqGtImp
open CoreLib CoreLib.NSAbsFinEq MetricCone

theorem fintypeDecidable35 (hV : FintypeImpAndFintypeImp) : FintypeDecidableEqNeZeroImpFinset := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, x3, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p x4 h6 h8
  obtain ⟨⟨J, tendstoAtTop⟩, -⟩ := h8.1
  obtain ⟨g, K, hK, hex⟩ := ModP.disjoint_union_and_existsImp (J \ I') (I ∪ I')
  obtain ⟨-, hKI, x5⟩ : Disjoint K (J \ I') ∧ Disjoint K I ∧ Disjoint K I' := by
    simpa [Finset.disjoint_union_right] using hK
  have hfix : permuteDefUpdateEq g V = V := funext fun α =>
    ModP.Renaming.permute_eq4 (ModP.ExistsImpPerm.renaming hex).1
      (Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, x5⟩) (x4 α)
  have h9 := x3 q V E₀ p h8 (fun α => ⟨I', x4 α⟩) g
  rw [hfix] at h9
  refine ⟨fun α => permute g (E₀ α), h9, ?_⟩
  have hJ' : DependsOn (fun ω α => E₀ α ω) ((J ∩ I' ∪ J \ I' : Finset CoordIdx) : Set CoordIdx) := by
    rwa [Finset.union_comm, Finset.sdiff_union_inter]
  have d4 : Disjoint (J ∩ I') (J \ I' ∪ K) :=
    Finset.disjoint_union_right.2
      ⟨(Finset.disjoint_sdiff_inter J I').symm, (x5.mono_right Finset.inter_subset_right).symm⟩
  refine ModP.indep11 (ModP.ExistsImpPerm.dependsOn_permute_union_finset hex d4 hJ')
    (ModP.NSOneAndImp.dependsOn_coordsOn_set_coordIdx I) ?_
  exact Finset.disjoint_union_left.2
    ⟨h6.symm.mono_left Finset.inter_subset_right, hKI⟩

theorem globalSystem14 (hW : OneLeAndFactOne) : GlobalSystemDegreeFnFinsetPrimes38 := by
  obtain ⟨-, -, -, -, -, -, -, x2, hAnd, -⟩ := hW
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine x2 S (m + m') (m + m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P - ⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P : ℕ) ^ n), fun ω α => permute g⁻¹ (E α) ω, g⁻¹ • w, hind, fun h hh => ?_, ?_⟩
  · have hT : permute (g * h * g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc permute (g * h * g⁻¹) (fun ω α => E α ω)
          = permute g (permute h (permute g⁻¹ (fun ω α => E α ω))) := rfl
        _ = permute (g * g⁻¹) (fun ω α => E α ω) := congrArg (permute g) hh
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    calc h • g⁻¹ • w = g⁻¹ • ((g * h * g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α]
  · have hr : A.pushforwardEqRes P (g⁻¹ • y) = g⁻¹ • A.pushforwardEqRes P y := GlobalSystem.pushforwardEq_eqEq_eq_res P g⁻¹ y
    rw [hr, _root_.dist_smul]
    exact hd

theorem globalSystem15 (hW : OneLeAndFactOne) : GlobalSystemDegreeFnFinsetPrimes15 := by
  obtain ⟨-, -, -, -, -, -, -, x2, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine x2 S m m' _ _ hS hm fun P _ hq E hE => ?_
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩

end ExplicitBounds2.NSEqGtImp
