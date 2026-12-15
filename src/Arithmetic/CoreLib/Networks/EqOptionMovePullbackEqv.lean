module

public import Arithmetic.CoreLib.Networks.EqOptionTrivObjEqvEq
import Arithmetic.CoreLib.Networks.NormZeroPlaneNorm
import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSEqSumEq

variable {I : Finset BitIdx} {j : ℕ} {g : Equiv.Perm (Sample BitIdx)}

theorem existsMem_move_eq_existsMem (x : VarPath BitIdx) : existsMemZeroFilter (x.move g) = existsMemZeroFilter x := by
  have h : MemZeroLt (x.move g) = MemZeroLt x := funext fun E => propext (and_congr_right fun _ =>
    forall₅_congr fun _ _ _ _ _ => (NeZeroImp.toOrderIsoMoveSymm g).injective.eq_iff)
  rw [existsMemZeroFilter, existsMemZeroFilter, h]

private theorem image_eq_image2 {A B : Type} [Fintype A] [DecidableEq B] {f f' : A → B}
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') : #(univ.image f) = #(univ.image f') := by
  have le {f f' : A → B} (h : ∀ a a', f a = f a' → f' a = f' a') : #(univ.image f') ≤ #(univ.image f) := by
    refine card_le_card_of_surjOn (Function.extend f f' id) fun b hb => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 hb
    exact ⟨f a, mem_image_of_mem f (mem_univ a), Function.FactorsThrough.extend_apply (fun _ _ => h _ _) id a⟩
  exact le_antisymm (le fun a a' => (h a a').2) (le fun a a' => (h a a').1)

variable {e : CMFieldProperties I j ≃ CMFieldProperties I j}
  (he : ∀ (Y : VarT BitIdx) ω ω', (e ω).fn225 (Y.move g) = (e ω').fn225 (Y.move g) ↔ ω.fn225 Y = ω'.fn225 Y)
include he

theorem logImage_move_eq_logImage (Y : VarT BitIdx) : logImageCMFieldProperties (Y.move g) I j = logImageCMFieldProperties Y I j := by
  rw [logImageCMFieldProperties, logImageCMFieldProperties, ← image_eq_image2 (he Y), ← image_univ_equiv e, image_image, image_univ_equiv]
  rfl

theorem logRatio_move_eq_logRatio (x : VarPath BitIdx) : logRatioDivMul (x.move g) I j = logRatioDivMul x I j := by
  simp only [logRatioDivMul, VarPath.move, logImage_move_eq_logImage he]

theorem eqOption_move_pullback_eqv (x : VarPath BitIdx) : ((eqOptionExistsMemAbbrev I j (x.move g)).pullback e).Eqv (eqOptionExistsMemAbbrev I j x) := by
  have hw : ((eqOptionEqRecCMFieldProperties I j (x.move g) (existsMemZeroFilter x)).pullback e).field7 = (eqOptionEqRecCMFieldProperties I j x (existsMemZeroFilter x)).field7 :=
    congrArg Neg.neg (logRatio_move_eq_logRatio he x)
  rw [eqOptionExistsMemAbbrev, eqOptionExistsMemAbbrev, existsMem_move_eq_existsMem]
  refine ⟨NSEq4.aux430 ((NSEq4.oneEq_eqOption_eq_gt_rec_eq_gt ..).pullback e) (NSEq4.oneEq_eqOption_eq_gt_rec_eq_gt ..) (fun l => .inr ⟨l, rfl⟩) ?_ hw.le,
    NSEq4.aux430 (NSEq4.oneEq_eqOption_eq_gt_rec_eq_gt ..) ((NSEq4.oneEq_eqOption_eq_gt_rec_eq_gt ..).pullback e) (fun l => .inr ⟨l, rfl⟩) ?_ hw.ge⟩
  · rintro (_ | u) ω ω' h
    exacts [congrArg e (h none rfl), (he _ ω ω').2 (h (some u) rfl)]
  · rintro (_ | u) ω ω' h
    exacts [e.injective (h none rfl), (he _ ω ω').1 (h (some u) rfl)]

end CoreLib.Networks.NSEqSumEq
