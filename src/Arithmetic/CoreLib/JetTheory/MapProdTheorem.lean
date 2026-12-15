module

public import Arithmetic.CoreLib.JetTheory.WittVectorImpLabelledNetwork

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.TransferProp
open CoreLib.ModP
variable {K : Type} [Field K] {M : FinSystem.{0} K}

section Over
variable {Z Z' : Type} {L : Z → Struct66 M} {L' : Z' → Struct66 M} {φ φ' : LabelledNetwork M}

def Over (L : Z → Struct66 M) (φ : LabelledNetwork M) : Prop := ∀ ψ, (∀ z, (L z).CommuteAuxDef ψ) → Commute ψ φ

theorem Over.aux43 (z : Z) (f : ℝ → K) : Over L ((L z).aux43 f) := fun _ h => (h z f).symm
theorem Over.mul (h : Over L φ) (h' : Over L φ') : Over L (φ * φ') := fun ψ hψ => (h ψ hψ).mul_right (h' ψ hψ)
theorem Over.inv2 {u : (LabelledNetwork M)ˣ} (h : Over L u.1) : Over L u⁻¹.1 := fun ψ hψ => (h ψ hψ).units_inv_right

theorem Over.commute5 (keep : ∀ z z', (L z).Pred64 (L' z').up ∧ (L z).Pred64 (L' z').field98) (h : Over L φ)
    (h' : Over L' φ') : Commute φ φ' :=
  h' φ fun z' f => h _ fun z => Struct66.commuteAux_aux (keep z z').1 (keep z z').2 f
end Over

section SysAction
variable {p n D : ℕ} [Fact p.Prime] {L : ZMod (p ^ n) → Struct66 M} {c c' : ℝ}

theorem _root_.CoreLib.JetTheory.WittVectorImpLabelledNetwork.over (u : WittVectorImpLabelledNetwork L D c) (ξ : WittVector p K) : Over L (u.U ξ).1 :=
  fun ψ h => (u.field138 ψ h).1 ξ

theorem _root_.CoreLib.JetTheory.WittVectorImpLabelledNetwork.stab_one2 (u : WittVectorImpLabelledNetwork L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).Pred37 T) : Stab (u.U ξ).1 T := ((u.fn26 T h).1 ξ).1

theorem _root_.CoreLib.JetTheory.WittVectorImpLabelledNetwork.inv_one2 (u : WittVectorImpLabelledNetwork L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).Pred37 T) : Stab (u.U ξ)⁻¹.1 T := ((u.fn26 T h).1 ξ).2

def _root_.CoreLib.JetTheory.WittVectorImpLabelledNetwork.mono (u : WittVectorImpLabelledNetwork L D c) (h : c ≤ c') : WittVectorImpLabelledNetwork L D c' :=
  { u with
    field29 := fun ξ ε => (u.field29 ξ ε).mono (by gcongr)
    pt := fun z => (u.pt z).mono (by gcongr) }
end SysAction

theorem commute6 {φ e : LabelledNetwork M} (he : e * e = e) (h : Stab φ (mapEndTopDef e)) (h' : Stab φ (mapEndTopDef (1 - e))) :
    Commute φ e := by
  have h₁ : e * (φ * e) = φ * e := (mapEnd_le_mapEnd_iff he).1 ((mapEnd_mul_eq_mapEnd2 φ e).trans_le h)
  have h₂ : (1 - e) * (φ * (1 - e)) = φ * (1 - e) :=
    (mapEnd_le_mapEnd_iff (IsIdempotentElem.one_sub he)).1 ((mapEnd_mul_eq_mapEnd2 φ _).trans_le h')
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, mul_sub, h₁, sub_eq_zero] at h₂
  exact h₂.symm

section Prod
variable {σ : Type}

theorem map_eq_gt_mul_prod_eq_map {A : Type} [Monoid A] {f g : σ → A} (h : ∀ β β', β ≠ β' → Commute (g β) (f β'))
    {l : List σ} (hl : l.Nodup) : (l.map fun β => f β * g β).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have field138 : Commute (g β) (l.map f).prod := Commute.list_prod_right _ _ fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      exact h β β' fun e => hβ (e ▸ hβ')
    simp only [List.map_cons, List.prod_cons, ih hl]
    rw [mul_assoc, ← mul_assoc (g β), field138.eq, mul_assoc, mul_assoc]

theorem stab_map_prod {f : σ → LabelledNetwork M} {S : M.Sub Unit} (h : ∀ β, Stab (f β) S) (l : List σ) :
    Stab (l.map f).prod S := by
  induction l with
  | nil => exact .one_one S
  | cons β l ih => exact (h β).mul ih

theorem struct_map_prod_length {f : σ → LabelledNetwork M} {x : M.F} {c : ℝ} (h : ∀ β, Struct55 (f β) x x c) (l : List σ) :
    Struct55 (l.map f).prod x x (l.length * c) := by
  induction l with
  | nil => simpa using Struct55.struct_zero fun a => Stab.one_one (x.step a)
  | cons β l ih => simpa [add_mul, add_comm] using (h β).mul ih

variable [Fintype σ]

def mapProdTheorem {A : Type} [Monoid A] (f : σ → A) : A := (Finset.univ.toList.map f).prod

theorem mapProd_eq_gt_one {A : Type} [Monoid A] : mapProdTheorem (fun _ : σ => (1 : A)) = 1 := by simp [mapProdTheorem]

variable {Z : σ → Type} {L : ∀ β, Z β → Struct66 M}
  (keep : ∀ β β', β ≠ β' → ∀ z z', (L β z).Pred64 (L β' z').up ∧ (L β z).Pred64 (L β' z').field98)
include keep

theorem mapProd_mul_mapProd_eq {f g : σ → LabelledNetwork M} (hf : ∀ β, Over (L β) (f β)) (hg : ∀ β, Over (L β) (g β)) :
    mapProdTheorem f * mapProdTheorem g = mapProdTheorem fun β => f β * g β :=
  (map_eq_gt_mul_prod_eq_map (fun β β' h => (hg β).commute5 (keep β β' h) (hf β')) (Finset.nodup_toList _)).symm

def eqMapProdEq (u : σ → (LabelledNetwork M)ˣ) (hu : ∀ β, Over (L β) (u β).1) : (LabelledNetwork M)ˣ where
  val := mapProdTheorem fun β => (u β).1
  inv := mapProdTheorem fun β => (u β)⁻¹.1
  val_inv := by simp only [mapProd_mul_mapProd_eq keep hu fun β => (hu β).inv2, Units.mul_inv, mapProd_eq_gt_one]
  inv_val := by simp only [mapProd_mul_mapProd_eq keep (fun β => (hu β).inv2) hu, Units.inv_mul, mapProd_eq_gt_one]
end Prod

end CoreLib.JetTheory.TransferProp
