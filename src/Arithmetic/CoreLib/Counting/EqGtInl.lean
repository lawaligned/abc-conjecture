module

public import Arithmetic.CoreLib.Counting.FintypeImpGroupRing
public import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic
import Arithmetic.CoreLib.Counting.SumIndicEq

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary)
open Fintype (card)
noncomputable section

lemma unary_eq_gt3 {ι κ : Type} {f : (ι → F) → F} {g : (κ → F) → ι → F} (hf : Unary f) (hg : ∀ i, Unary (g · i)) :
    Unary fun x => f (g x) :=
  let ⟨i, φ, e⟩ := hf
  let ⟨j, ψ, e'⟩ := hg i
  ⟨j, φ ∘ ψ, fun x => (e _).trans (congrArg φ (e' x))⟩

lemma ExistsFintypeBoolCube.existsFintype7 [V : Val] {T s α : ℕ} {ι I : Type} {Φ : I → (BoolCube T → ι → F) → GroupRing} (H : @ExistsFintypeBoolCube Val.fn283 _ _ _ s α Φ) :
    ExistsFintypeBoolCube s α Φ := ExistsFintypeBoolCube.lift' (V := Val.fn283) (fun t => Empty.elim t) H

lemma card_boolCube_imp_eq (T : ℕ) (A : Type) [Fintype A] : card (BoolCube T → A → F) = 2 ^ (card A * 2 ^ T) := by
  simp [pow_mul]

lemma sum_nrm_le_pow_add_card_mul {D T m : ℕ} {A : Type} [Fintype A] {f : (BoolCube T → A → F) → GroupRing}
    (hf : ∀ u, nrm D (f u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, nrm D (f u) ≤ 2 ^ ((m + card A) * 2 ^ T) := by
  rw [add_comm, add_mul]
  exact sum_nrm_le_pow (card_boolCube_imp_eq T A).le hf

def eqGtInl (X S S' : Type) : (X → S ⊕ S' → F) ≃ (X → S → F) × (X → S' → F) where
  toFun a := (fun g s => a g (.inl s), fun g s => a g (.inr s))
  invFun p g := Sum.elim (p.1 g) (p.2 g)
  left_inv a := by ext g (s | s) <;> rfl
  right_inv _ := rfl

lemma indic_eq_groupRing_eq {X S S' : Type} (a b : X → S ⊕ S' → F) :
    (indic (a = b) : GroupRing) = indic ((eqGtInl X S S' a).1 = (eqGtInl X S S' b).1) *
      indic ((eqGtInl X S S' a).2 = (eqGtInl X S S' b).2) := by
  rw [indic_mul_indic_eq_indic_and, ← Prod.ext_iff, (eqGtInl X S S').apply_eq_iff_eq]

lemma eq_gt_indic_eq_of_existsFintype_card [Val] {T : ℕ} {κ S : Type} [Fintype S] (l r : S → κ) :
    ExistsFintypeUnitEq (card S) 0 fun x : BoolCube T → κ → F => indic ((fun g s => x g (l s)) = fun g s => x g (r s)) :=
  (ExistsFintypeBoolCube.loc2 (card_mul_eq_gt fun s : S => one_eq_gt_indic (.aux45 (l s)) (.aux45 (r s)) (.aux45 (r s)) fun a b _ => a = b)).mono
    (by simp) le_rfl fun _ x => by simp only [prod_indic_eq_indic, funext_iff]

namespace FintypeImpGroupRing
variable {Struct60 : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T] {Φ Φ' : Z → T → T → GroupRing}

lemma aux24 (H : FintypeImpGroupRing Struct60 h i k c Φ Φ') (T' : Type) [Fintype T'] :
    FintypeImpGroupRing Struct60 h i k c (fun z (a b : T × T') => Φ z a.1 b.1 * indic (a.2 = b.2))
      fun z a b => Φ' z a.1 b.1 * indic (a.2 = b.2) :=
  ((mul_one_mul (m := 0) (A := Unit) H (fun _ (a b : T') _ => indic (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (ExistsSignTypeEq.indic _).f670928) fun _ _ _ => by simpa using nrm_indic_le_one _).fintypeImp_struct_eq_gt_eq_gt (.prodComm T T')).congr
    (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]

lemma aux519 (H : FintypeImpGroupRing Struct60 h i k c Φ Φ') (r : Z' → Z) {M : Z' → GroupRing} (hM : ∀ z, ExistsSignTypeEq (M z)) :
    FintypeImpGroupRing Struct60 h i k c (fun z a b => Φ (r z) a b * M z) fun z a b => Φ' (r z) a b * M z :=
  ((mul_one_mul (m := 0) (A := Unit) H (fun z (_ _ : Unit) _ => M z) (fun z _ _ _ => r z)
    (fun z _ _ _ => (hM z).f670928) fun z _ _ => by simpa using (hM z).nrm_le2).fintypeImp_struct_eq_gt_eq_gt (Equiv.punitProd T).symm).congr
    (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end FintypeImpGroupRing

end
end CoreLib.Counting
