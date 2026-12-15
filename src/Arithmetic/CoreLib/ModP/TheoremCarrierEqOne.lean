module

public import Arithmetic.CoreLib.ProjLine.TheoremSubUnit
public import Arithmetic.CoreLib.ModP.CarrierEqAbsStabMulMem

@[expose] public section

noncomputable section
namespace CoreLib.ModP
open LatticeSystem ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K} (O : M.Sub Unit)

def eqEq6 : M.W →ₗ[K] (ProjLine.fn148 ⊤ O le_top).W where
  toFun w := Submodule.Quotient.mk ⟨fun _ => w, trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem surjective_eqEq : Function.Surjective (eqEq6 O) := fun y => by
  obtain ⟨⟨x, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨x (), rfl⟩

variable {O}

theorem eqEq_eq_zero_iff_mem {w : M.W} : eqEq6 O w = 0 ↔ (fun _ => w) ∈ O.1 := Submodule.Quotient.mk_eq_zero _

theorem eqEq_one_eq_zero {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (hf : Stab f O) {w : M.W} (hw : eqEq6 O w = 0) : eqEq6 O (f.1 w) = 0 :=
  eqEq_eq_zero_iff_mem.2 (hf ⟨_, eqEq_eq_zero_iff_mem.1 hw, rfl⟩)

theorem mem_top_le_top_one {ι : Type} [Fintype ι] {S : M.Sub ι} {y} :
    y ∈ (eq52 ⊤ O le_top ι S).1 ↔ ∃ x ∈ S.1, (fun i => eqEq6 O (x i)) = y := by
  have spec (x : ι → M.W) : (fun i => eqEq6 O (x i)) ∈ (eq52 ⊤ O le_top ι S).1 ↔ x ∈ (S ⊔ boxProd fun _ => O).1 := by
    have h := (aux180 ⊤ O le_top).choose_spec ι S fun p => x p.1
    rw [boxProd_eq_gt_top, inf_top_eq] at h
    exact Iff.trans ⟨fun h => ⟨fun _ => trivial, h⟩, fun ⟨_, h⟩ => h⟩ h
  constructor
  · intro hy
    choose z hz using fun i => surjective_eqEq O (y i)
    obtain rfl : (fun i => eqEq6 O (z i)) = y := funext hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Sub.mem_one_iff_exists_mem_one_exists.1 ((spec z).1 hy)
    refine ⟨a, ha, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, eqEq_eq_zero_iff_mem.2 ((mem_boxProd_one_iff_eq_gt_mem _ b).1 hb i), add_zero]
  · rintro ⟨x, hx, rfl⟩
    exact (spec x).2 (Submodule.mem_sup_left hx)

theorem top_unit_top_eq_top : eq52 ⊤ O le_top Unit ⊤ = ⊤ := top_le_iff.1 fun y _ => by
  obtain ⟨w, hw⟩ := surjective_eqEq O (y ())
  exact mem_top_le_top_one.2 ⟨fun _ => w, trivial, funext fun _ => hw⟩

theorem unit_le_unit {S T : M.Sub Unit} : eq52 ⊤ O le_top Unit S ≤ eq52 ⊤ O le_top Unit T ↔ S ≤ T ⊔ O := by
  constructor
  · intro h x hx
    obtain ⟨a, ha, e⟩ := mem_top_le_top_one.1 (h (mem_top_le_top_one.2 ⟨x, hx, rfl⟩))
    refine Sub.mem_one_iff_exists_mem_one_exists.2 ⟨a, ha, x - a, (eqEq_eq_zero_iff_mem (w := x () - a ())).1 ?_, add_sub_cancel a x⟩
    rw [map_sub, congrFun e (), sub_self]
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := mem_top_le_top_one.1 hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Sub.mem_one_iff_exists_mem_one_exists.1 (h hx)
    refine mem_top_le_top_one.2 ⟨a, ha, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, (eqEq_eq_zero_iff_mem (w := b i)).2 hb, add_zero]

theorem top_le_top_unit_iSup {J : Sort*} (A : J → M.Sub Unit) :
    eq52 ⊤ O le_top Unit (⨆ j, A j) = ⨆ j, eq52 ⊤ O le_top Unit (A j) := by
  refine le_antisymm ?_ (iSup_le fun j => (eq52 ⊤ O le_top Unit).mono (le_iSup A j))
  obtain ⟨T, hT⟩ := surjective6 ⊤ O le_top Unit (⨆ j, eq52 ⊤ O le_top Unit (A j))
  rw [← hT, unit_le_unit]
  exact iSup_le fun j => unit_le_unit.1 (hT ▸ le_iSup (fun j => eq52 ⊤ O le_top Unit (A j)) j)

theorem dimOf_top_le_top_unit (S : M.Sub Unit) : FinSystem.dimOf (eq52 ⊤ O le_top Unit S) ≤ FinSystem.dimOf S := by
  rw [dimOf_eq_dimOf_eq_eq, boxProd_eq_gt_top, inf_top_eq]
  exact sub_le_self _ (FinSystem.zero_le_dimOf _)

theorem eq425 {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (hf : Stab f O) :
    ∃ g : (ProjLine.fn148 ⊤ O le_top).toLatticeSystem.carrierEqAbsExistsMemMul_mem', ∀ w, g.1 (eqEq6 O w) = eqEq6 O (f.1 w) := by
  obtain ⟨s, hs⟩ := (eqEq6 O).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (surjective_eqEq O))
  have key : ∀ w, (eqEq6 O ∘ₗ f.1 ∘ₗ s) (eqEq6 O w) = eqEq6 O (f.1 w) := fun w => by
    have h : eqEq6 O (s (eqEq6 O w) - w) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hs _
    simpa only [map_sub, sub_eq_zero, LinearMap.comp_apply] using eqEq_one_eq_zero hf h
  refine ⟨⟨eqEq6 O ∘ₗ f.1 ∘ₗ s, (eq52 ⊤ O le_top _ (fn106 f)).1, (eq52 ⊤ O le_top _ (fn106 f)).2, fun y => ?_⟩, key⟩
  rw [mem_top_le_top_one]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [key, ← mem_one_iff_inr_eq_one.1 hx]
  · intro hy
    obtain ⟨w, hw⟩ := surjective_eqEq O (y (.inl ()))
    refine ⟨Sum.elim (fun _ => w) fun _ => f.1 w, mem_one_iff_inr_eq_one.2 rfl, funext fun | .inl () => hw | .inr () => ?_⟩
    rw [hy, ← hw, key]
    rfl

private theorem eq393 {g g' : (ProjLine.fn148 ⊤ O le_top).toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (h : ∀ w, g.1 (eqEq6 O w) = g'.1 (eqEq6 O w)) : g = g' :=
  Subtype.ext (LinearMap.ext ((surjective_eqEq O).forall.2 h))

variable (O) in
theorem top_le_top_carrierEq_one : ∃ Φ : carrierEqAbsStabMul_mem' O →ₐ[K] (ProjLine.fn148 ⊤ O le_top).toLatticeSystem.carrierEqAbsExistsMemMul_mem',
    ∀ f w, (Φ f).1 (eqEq6 O w) = eqEq6 O (f.1.1 w) := by
  choose φ h using fun f : carrierEqAbsStabMul_mem' O => eq425 f.2
  refine ⟨AlgHom.mk' ⟨⟨⟨φ, eq393 fun w => h 1 w⟩, fun f g => eq393 fun w => ?_⟩, eq393 fun w => ?_,
    fun f g => eq393 fun w => ?_⟩ fun c f => eq393 fun w => ?_, h⟩
  · exact (h _ w).trans ((h f _).symm.trans (congrArg (φ f).1 (h g w).symm))
  · exact (h _ w).trans (map_zero _)
  · exact (h _ w).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) (h f w).symm (h g w).symm))
  · exact (h _ w).trans ((map_smul _ _ _).trans (congrArg (c • ·) (h f w).symm))

variable (O) in
def theoremCarrierEqOne : carrierEqAbsStabMul_mem' O →ₐ[K] (ProjLine.fn148 ⊤ O le_top).toLatticeSystem.carrierEqAbsExistsMemMul_mem' := (top_le_top_carrierEq_one O).choose

theorem theoremCarrier_one_eqEq_eq (f : carrierEqAbsStabMul_mem' O) (w : M.W) : (theoremCarrierEqOne O f).1 (eqEq6 O w) = eqEq6 O (f.1.1 w) :=
  (top_le_top_carrierEq_one O).choose_spec f w

theorem top_le_top_unit_mapEnd (f : carrierEqAbsStabMul_mem' O) (S : M.Sub Unit) :
    (eq52 ⊤ O le_top Unit S).mapEnd (theoremCarrierEqOne O f) = eq52 ⊤ O le_top Unit (S.mapEnd f.1) := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_top_le_top_one.1 hz
    exact mem_top_le_top_one.2 ⟨_, ⟨x, hx, rfl⟩, funext fun i => (theoremCarrier_one_eqEq_eq f _).symm⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := mem_top_le_top_one.1 hy
    exact ⟨_, mem_top_le_top_one.2 ⟨x, hx, rfl⟩, funext fun i => theoremCarrier_one_eqEq_eq f _⟩

theorem mapEnd_theoremCarrier_eq_top (f : carrierEqAbsStabMul_mem' O) : mapEndTopDef (theoremCarrierEqOne O f) = eq52 ⊤ O le_top Unit (mapEndTopDef f.1) := by
  rw [mapEndTopDef, ← top_unit_top_eq_top, top_le_top_unit_mapEnd, mapEndTopDef]

theorem theoremCarrier_eq_zero {f : carrierEqAbsStabMul_mem' O} (h : mapEndTopDef f.1 ≤ O) : theoremCarrierEqOne O f = 0 :=
  eq393 fun w => (theoremCarrier_one_eqEq_eq f w).trans (eqEq_eq_zero_iff_mem.2 (h ⟨fun _ => w, trivial, rfl⟩))

theorem Stab.inclOf {f : carrierEqAbsStabMul_mem' O} {T : M.Sub Unit} (h : Stab f.1 T) : Stab (theoremCarrierEqOne O f) (eq52 ⊤ O le_top Unit T) :=
  (top_le_top_unit_mapEnd f T).trans_le ((eq52 ⊤ O le_top Unit).mono h)
end CoreLib.ModP
