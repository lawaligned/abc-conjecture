import Arithmetic.ExplicitBounds.FinFintypeSub.FintypeDecidableEqStruct

section

noncomputable section
namespace ExplicitBounds2.NS393.FinFintypeSub
open NS393.NSAddLePow

namespace FintypeDecidableEqStruct
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem lead_map_eq_lead {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl

theorem def_map_eq_def {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    def2 (M.map f) τ i l = f (def2 M τ i l) :=
  lead_map_eq_lead f M _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : Struct7 σ s s' r)
  (z : ImpFinImpFinImp (σ ⊕ Fin r) s s' r' S)

omit [Fintype σ] in
theorem map_eq_map5 : κ.fn90 (z.map f) = (κ.fn90 z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [Struct7.fn90, ImpFinImpFinImp.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp

omit [Fintype σ] in
theorem leadDef_map_eq_leadDef (i : Fin (s + r + 1)) : κ.leadDefEq (z.map f) i = f (κ.leadDefEq z i) := by
  unfold Struct7.leadDefEq
  rw [map_eq_map5, lead_map_eq_lead]

omit [Fintype σ] [DecidableEq σ] in
theorem eqEq_map_eq_eqEq : κ.eqEq16 (z.map f) = f (κ.eqEq16 z) := by
  unfold Struct7.eqEq16
  rw [RingHom.map_det]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem map_eq2 (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem eq_gt_snoc_eq (a : Fin r') : (Matrix.of fun l' =>
    Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
        (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [ImpFinImpFinImp.map]

end FintypeDecidableEqStruct

open FintypeDecidableEqStruct in
theorem fintypeDecidable28 : FintypeDecidableEqStruct := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨leadDef_map_eq_leadDef f κ z, eqEq_map_eq_eqEq f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [Struct7.fn22, map_eq2, leadDef_map_eq_leadDef, eqEq_map_eq_eqEq, map_eq_map5, def_map_eq_def, eq_gt_snoc_eq, lead_map_eq_lead,
          apply_ite f, map_ofNat]
  · simp [Struct7.mul2, map_eq2, leadDef_map_eq_leadDef, map_prod]

end ExplicitBounds2.NS393.FinFintypeSub
