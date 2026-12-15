module

public import Arithmetic.CoreLib.ConvexityImports
import Arithmetic.CoreLib.NSActOnOne.OfDataEqPushforwardEqUnit
import Arithmetic.CoreLib.NSActOnOne.Lemmas
import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp.NSIsFrame
open FinSystem LatticeSystem

variable {R : Type} [CommRing R]

section System
variable {M : LatticeSystem.{0} R} {κ : Type} [Fintype κ] {A B : M.Sub κ}

theorem mem_one_iff_eq_gt_inr_sub (t : Matrix κ κ M.carrierEqAbsExistsMemMul_mem') (B : M.Sub κ) : ∃ X : M.Sub ((Unit ⊕ Unit) × κ), ∀ x,
    x ∈ X.1 ↔ (fun k => x (.inr (), k)) - eqGtSumOneComp t (fun k => x (.inl (), k)) ∈ B.1 := by
  classical
  refine ⟨(B.oneComapEqGtDefCarrierEq (Matrix.fromCols (-t) 1)).pullback
    (selMat R (Sum.elim (fun k => (.inl (), k)) fun k => (.inr (), k))), fun x => Sub.mem_pullback_selMat_one.trans ?_⟩
  refine iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [eqGt_eq_sum_one, Fintype.sum_sum_type, Matrix.one_apply, apply_ite, ite_apply, sub_eq_neg_add]

theorem one_eq_eqGt_one (hBA : B ≤ A) (t : Matrix κ κ M.carrierEqAbsExistsMemMul_mem') (hA : A.oneMapEqGt t ≤ A) (hB : B.oneMapEqGt t ≤ B) :
    ∃ g : (LatticeSystem.fn148 A B hBA).carrierEqAbsExistsMemMul_mem', ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨eqGtSumOneComp t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  let g : Module.End R (LatticeSystem.fn148 A B hBA).W :=
    Submodule.mapQ _ _ ((eqGtSumOneComp t).restrict fun x hx => hA ⟨x, hx, rfl⟩) fun x hx => hB ⟨x.1, hx, rfl⟩
  obtain ⟨X, hX⟩ := mem_one_iff_eq_gt_inr_sub t B
  have eqGt15 : B.eqGt15 (Unit ⊕ Unit) ≤ X := fun x hx =>
    (hX x).2 (B.1.sub_mem (Sub.mem_eqGt_one_iff_eq_gt.1 hx _) (hB ⟨_, Sub.mem_eqGt_one_iff_eq_gt.1 hx _, rfl⟩))
  have lift : carrierEqOneDef (theoremSubCarrierEq hBA X) = X ⊓ A.eqGt15 _ := by
    rw [carrierEq_theoremSub_eq_eqGt, sup_eq_left.2 (le_inf eqGt15 (NSActOnOne.eqGt_le_eqGt6 hBA))]
  refine ⟨⟨g, _, (theoremSubCarrierEq hBA X).2, fun y => ?_⟩, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := NSActOnOne2.eq103 (hBA := hBA) y
  refine (NSActOnOne2.eq_gt_mem_one (hBA := hBA) x).trans ?_
  rw [lift]
  refine (and_iff_left (Sub.mem_eqGt_one_iff_eq_gt.2 fun i => (x i).2)).trans ((hX _).trans ?_)
  exact (Submodule.Quotient.eq (B.1.comap A.1.subtype) (x := x (.inr ()))
    (y := ⟨eqGtSumOneComp t (x (.inl ())).1, hA ⟨_, (x (.inl ())).2, rfl⟩⟩)).symm
end System

variable {M : FinSystem.{0} R} {b a : M.Sub Unit} (h : b ≤ a)

abbrev eqEq6 (x : a.1) : (M.theoremFintypeImp b a h).toLatticeSystem.W := Submodule.Quotient.mk x

theorem eqEq_eq_zero_iff_mem {x : a.1} : eqEq6 h x = 0 ↔ x.1 ∈ b.1 := Submodule.Quotient.mk_eq_zero _

theorem mem_eqPullback_unit_one {S : M.Sub Unit} (hS : S ≤ a) {y : Unit → (M.theoremFintypeImp b a h).toLatticeSystem.W} :
    y ∈ (eqPullbackSelMat h Unit S).1 ↔ ∃ x : a.1, x.1 ∈ S.1 ∧ y = fun _ => eqEq6 h x := by
  have key : ∀ x : a.1, (fun _ => eqEq6 h x) ∈ (eqPullbackSelMat h Unit S).1 ↔ x.1 ∈ (S ⊔ b).1 := fun x => by
    refine (NSActOnOne2.eq_gt_mem_one (hBA := h) (S := eqPullbackSelMat h Unit S) fun _ => x).trans
      ((NSActOnOne.mem_one_iff_eq_gt_one_mem (T := eqPullbackSelMat h Unit S) (x := x.1)).symm.trans ?_)
    rw [NSActOnOne.eqPullback_eq_pow, Sub.pow_unit_eq2, Sub.pow_unit_eq2, inf_eq_left.2 hS]
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (y ())
    obtain rfl : y = fun _ => eqEq6 h x := funext fun _ => hx.symm
    obtain ⟨s, hs, z, hz, e⟩ := Submodule.mem_sup.1 ((key x).1 hy)
    refine ⟨⟨s, hS hs⟩, hs, funext fun _ => (Submodule.Quotient.eq _).2 ?_⟩
    change x.1 - s ∈ b.1
    rwa [← e, add_sub_cancel_left]
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 (Submodule.mem_sup_left hx)

def OneEqGt (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (g : (M.theoremFintypeImp b a h).toLatticeSystem.carrierEqAbsExistsMemMul_mem') : Prop :=
  ∀ x y : a.1, (fun k => f.1 (x.1 k)) = y.1 → g.1 (eqEq6 h x) = eqEq6 h y

theorem oneEq2 (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (ha : a.mapEnd f ≤ a) (hb : b.mapEnd f ≤ b) : ∃ g, OneEqGt h f g := by
  have act : ∀ x : Unit → M.toLatticeSystem.W, eqGtSumOneComp (Matrix.of fun _ _ : Unit => f) x = fun k => f.1 (x k) := fun x => by
    funext k
    simp [eqGt_eq_sum_one]
  obtain ⟨g, hg⟩ := one_eq_eqGt_one h (Matrix.of fun _ _ : Unit => f)
    (by rintro _ ⟨x, hx, rfl⟩; exact act x ▸ ha ⟨x, hx, rfl⟩) (by rintro _ ⟨x, hx, rfl⟩; exact act x ▸ hb ⟨x, hx, rfl⟩)
  exact ⟨g, fun x y e => (hg x).trans (congrArg (eqEq6 h) (Subtype.ext ((act x.1).trans e)))⟩

theorem eq160 {g g' : (M.theoremFintypeImp b a h).toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (e : ∀ x, g.1 (eqEq6 h x) = g'.1 (eqEq6 h x)) : g = g' :=
  Subtype.ext (LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact e x)

theorem oneEq_algebraMap (r : R) : OneEqGt h (algebraMap R _ r) (algebraMap R _ r) := fun x y e => by
  obtain rfl : r • x = y := Subtype.ext e
  rfl

namespace OneEqGt
variable {h} {f f' : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {g g' : (M.theoremFintypeImp b a h).toLatticeSystem.carrierEqAbsExistsMemMul_mem'}

theorem apply (hg : OneEqGt h f g) (ha : a.mapEnd f ≤ a) (x : a.1) :
    g.1 (eqEq6 h x) = eqEq6 h ⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ := hg _ _ rfl

theorem eq301 (hg : OneEqGt h f g) (hg' : OneEqGt h f g') (ha : a.mapEnd f ≤ a) : g = g' :=
  eq160 h fun x => (hg.apply ha x).trans (hg'.apply ha x).symm

theorem mul (hg : OneEqGt h f g) (hg' : OneEqGt h f' g') (ha' : a.mapEnd f' ≤ a) : OneEqGt h (f * f') (g * g') :=
  fun x y e => (congrArg g.1 (hg'.apply ha' x)).trans (hg _ y e)

theorem add (hg : OneEqGt h f g) (hg' : OneEqGt h f' g') (ha : a.mapEnd f ≤ a) (ha' : a.mapEnd f' ≤ a) :
    OneEqGt h (f + f') (g + g') := fun x y e => by
  obtain rfl : (⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ : a.1) + ⟨fun k => f'.1 (x.1 k), ha' ⟨x.1, x.2, rfl⟩⟩ = y :=
    Subtype.ext e
  exact congrArg₂ (· + ·) (hg.apply ha x) (hg'.apply ha' x)

theorem eqPullback_unit_mapEnd_eq (hg : OneEqGt h f g) (ha : a.mapEnd f ≤ a) {S : M.Sub Unit} (hS : S ≤ a) :
    (eqPullbackSelMat h Unit S).mapEnd g = eqPullbackSelMat h Unit (S.mapEnd f) := by
  have h6 : S.mapEnd f ≤ a := ((Sub.galoisConnection_mapEnd_eq_oneComap f).monotone_l hS).trans ha
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_eqPullback_unit_one h hS).1 hz
    exact (mem_eqPullback_unit_one h h6).2 ⟨_, ⟨x.1, hx, rfl⟩, funext fun _ => hg.apply ha x⟩
  · obtain ⟨z, ⟨x, hx, e⟩, rfl⟩ := (mem_eqPullback_unit_one h h6).1 hy
    exact ⟨_, (mem_eqPullback_unit_one h hS).2 ⟨⟨x, hS hx⟩, hx, rfl⟩, funext fun _ => hg ⟨x, hS hx⟩ z e⟩

theorem eq_zero_iff_mapEnd (hg : OneEqGt h f g) (ha : a.mapEnd f ≤ a) : g = 0 ↔ a.mapEnd f ≤ b := by
  constructor
  · rintro rfl _ ⟨x, hx, rfl⟩
    exact (eqEq_eq_zero_iff_mem h).1 (hg.apply ha ⟨x, hx⟩).symm
  · exact fun l => eq160 h fun x => (hg.apply ha x).trans ((eqEq_eq_zero_iff_mem h).2 (l ⟨x.1, x.2, rfl⟩))
end OneEqGt

end CoreLib.JetTheory.TransferProp.NSIsFrame
