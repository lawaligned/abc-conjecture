module

public import Arithmetic.CoreLib.JetTheory.WittVectorImpLabelledNetwork
import Arithmetic.CoreLib.JetTheory.ExistsAtEqGtEqMap

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP
variable {p m : ℕ} [Fact p.Prime] {Ω M : FinSystem.{0} (Fbar p)} {κ : ℝ}

private theorem nonempty_wittVector_eq_gt {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → Struct66 Ω) (hL : ∀ z, (L z).field98 = (L 0).field98)
    {Φ : Ω.toLatticeSystem.Hom M.toLatticeSystem} (h : FinSystem.FintypeSubDimOf Φ)
    (field29 : ∀ ξ ε, Eq7 (eqMapEndOne ((ofFnFinEq L D ε)⁻¹ * (ofFnFinEq L D ξ)⁻¹ * ofFnFinEq L D (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, Eq7 (eqMapEndOne (ofFnFinEq L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    Nonempty (WittVectorImpLabelledNetwork (fun z => (L z).map h) D c) := by
  obtain ⟨co, imp9, g, g', field138, fn26⟩ := aux502 (fun z => (L z).map h) D fun z => congrArg (unitTheoremHom h) (hL z)
  refine ⟨⟨ofFnFinEq _ D, ofFn_zero_eq_one _ D, co, imp9, g, g', field138, fn26, fun ξ ε => ?_, fun z => ?_⟩⟩
  · have := (unitTheorem_iff h).2 (field29 ξ ε)
    have inv : ∀ η, Units.map (theoremHomTov747052 Φ).toMonoidHom (ofFnFinEq L D η)⁻¹ = (ofFnFinEq (fun z => (L z).map h) D η)⁻¹ :=
      fun η => (map_inv _ _).trans (congrArg _ (map_theoremHom_toMonoidHom_ofFn L D h η))
    rwa [unitTheorem_eqMap_smul_eq, (Units.map _).map_mul, (Units.map _).map_mul, inv, inv, map_theoremHom_toMonoidHom_ofFn L D h] at this
  · have := (unitTheorem_iff h).2 (pt z)
    rwa [unitTheorem_eqMap_smul_eq, map_theoremHom_toMonoidHom_ofFn L D h] at this

theorem nonempty_wittVector_eq_add (hp : p ≠ 2) (X : ActSysActionStruct m Ω κ) {Φ : Ω.toLatticeSystem.Hom M.toLatticeSystem} (h : FinSystem.FintypeSubDimOf Φ) :
    ∃ c : ℝ, ∀ᶠ D in atTop, Nonempty (WittVectorImpLabelledNetwork (n := m + 1) (fun z => (X.aux38 z).map h) D c) := by
  obtain ⟨c₁, field29⟩ := X.existsAt_eq_wittVector_fbar hp
  obtain ⟨c₂, pt⟩ := X.existsAt_eq_gt_eqMap hp
  refine ⟨max c₁ c₂, ?_⟩
  filter_upwards [field29, pt] with D field29 pt
  refine nonempty_wittVector_eq_gt X.aux38 (fun z => (X.aux_field_eq_one z).trans (X.aux_field_eq_one 0).symm) h (fun ξ ε => ?_) fun z => ?_
  · exact (field29 (ξ, ε)).mono (by gcongr; exact le_max_left _ _)
  · exact (pt z).mono (by gcongr; exact le_max_right _ _)

end CoreLib.JetTheory
