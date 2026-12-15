module

public import Arithmetic.CoreLib.FinSystem.FintypeSubImp
public import Arithmetic.CoreLib.NSActOnOne.TendstoEqGtSumAtTopZero
public import Arithmetic.CoreLib.RFiltration.PushforwardSmulEqSmul

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.NSActOnOne
universe u
open LatticeSystem LatticeSystem.Sub FinSystem
variable {R : Type} [CommRing R] {M : FinSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section Sec14
variable {b a : M.Sub Unit} {h : b ≤ a}

def fn216 (T : (M.theoremFintypeImp b a h).Sub ι) : M.Sub ι := (up ι).symm (LatticeSystemStrictFintypeSubRel.lift T)

theorem eq_lift (T : (M.theoremFintypeImp b a h).Sub ι) : up ι (fn216 T) = LatticeSystemStrictFintypeSubRel.lift T := (up ι).apply_symm_apply _
theorem le_iff_le5 {S T : (M.theoremFintypeImp b a h).Sub ι} : fn216 S ≤ fn216 T ↔ S ≤ T := (up ι).symm.le_iff_le.trans LatticeSystemStrictFintypeSubRel.lift_le_lift_le
theorem injective13 : Function.Injective (fn216 : (M.theoremFintypeImp b a h).Sub ι → M.Sub ι) :=
  fun _ _ e => le_antisymm (le_iff_le5.1 e.le) (le_iff_le5.1 e.ge)
theorem eqPullback_eq_pow (S : M.Sub ι) : fn216 (eqPullbackSelMat h ι S) = S ⊓ a.pow ι ⊔ b.pow ι :=
  (up ι).symm_apply_eq.2 (carrierEq_theoremSub_eq_pow h S)
theorem eq476 (S T : (M.theoremFintypeImp b a h).Sub ι) : fn216 (S ⊓ T) = fn216 S ⊓ fn216 T :=
  (congrArg (up ι).symm (LatticeSystemStrictFintypeSubRel.lift_eq_lift S T)).trans ((up ι).symm.map_inf _ _)
theorem eq435 (S T : (M.theoremFintypeImp b a h).Sub ι) : fn216 (S ⊔ T) = fn216 S ⊔ fn216 T :=
  (congrArg (up ι).symm (LatticeSystemStrictFintypeSubRel.lift_eq_lift2 S T)).trans ((up ι).symm.map_sup _ _)
theorem map_eq_map11 (t : Matrix κ ι R) (S : (M.theoremFintypeImp b a h).Sub ι) :
    fn216 (S.map t : (M.theoremFintypeImp b a h).Sub κ) = (fn216 S).map t ⊔ b.pow κ :=
  (up κ).symm_apply_eq.2 <| (LatticeSystemStrictFintypeSubRel.lift_map_sub_eq_lift_map t S).trans <| by rw [OrderIso.map_sup, map_eq_map_oneMul, pow_eq_eqGt, eq_lift]
theorem mem_one_iff_eq_gt_one_mem {T : (M.theoremFintypeImp b a h).Sub ι} {x} : x ∈ (fn216 T).1 ↔ (fun p => x p.1) ∈ (LatticeSystemStrictFintypeSubRel.lift T).1 :=
  mem_eqGt_symm_one
theorem pow_le8 (T : (M.theoremFintypeImp b a h).Sub ι) : b.pow ι ≤ fn216 T :=
  (up ι).le_iff_le.1 (by rw [pow_eq_eqGt, eq_lift]; exact eqGt_le_carrierEq T)
theorem le_pow22 (T : (M.theoremFintypeImp b a h).Sub ι) : fn216 T ≤ a.pow ι :=
  (up ι).le_iff_le.1 (by rw [pow_eq_eqGt, eq_lift]; exact carrierEq_le_eqGt T)
theorem eqPullback_eq {S : M.Sub ι} (h₁ : b.pow ι ≤ S) (h₂ : S ≤ a.pow ι) : fn216 (eqPullbackSelMat h ι S) = S := by
  rw [eqPullback_eq_pow, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem eqPullback_eq2 (T : (M.theoremFintypeImp b a h).Sub ι) : eqPullbackSelMat h ι (fn216 T) = T :=
  injective13 (eqPullback_eq (pow_le8 T) (le_pow22 T))

theorem eqPullback_unit_one_eq (c : Set.Icc b a) : fn216 (eqPullbackSelMat h Unit c.1) = c.1 :=
  eqPullback_eq ((pow_unit_eq2 b).le.trans c.2.1) (c.2.2.trans (pow_unit_eq2 a).ge)

theorem eqPullback_unit_one_le {c d : Set.Icc b a} : eqPullbackSelMat h Unit c.1 ≤ eqPullbackSelMat h Unit d.1 ↔ c ≤ d := by
  rw [← le_iff_le5, eqPullback_unit_one_eq, eqPullback_unit_one_eq, Subtype.coe_le_coe]

def eqUnitOne (h : b ≤ a) : Set.Icc b a ≃o (M.theoremFintypeImp b a h).Sub Unit where
  toFun c := eqPullbackSelMat h Unit c.1
  invFun T := ⟨fn216 T, (pow_unit_eq2 b).ge.trans (pow_le8 T), (le_pow22 T).trans (pow_unit_eq2 a).le⟩
  left_inv c := Subtype.ext (eqPullback_unit_one_eq c)
  right_inv := eqPullback_eq2
  map_rel_iff' := eqPullback_unit_one_le

theorem eqUnit_eq [Fact (b ≤ a)] (c : Set.Icc b a) : val (eqUnitOne h c) = val c := by
  refine (dimOf_eqPullback_eq_dimOf h c.1).trans ?_
  rw [pow_unit_eq2, pow_unit_eq2, inf_eq_left.2 c.2.2, inf_eq_right.2 c.2.1]
  rfl

theorem eqUnit_eqLe_eq_eqPullback [Fact (b ≤ a)] (S : M.Sub Unit) : eqUnitOne h (RFiltration.eqLe_sup_rightSup_le b a S) = eqPullbackSelMat h Unit S := by
  refine injective13 ((eqPullback_eq_pow (S ⊓ a ⊔ b)).trans ?_)
  rw [eqPullback_eq_pow, pow_unit_eq2, pow_unit_eq2, inf_eq_left.2 (sup_le inf_le_right h), sup_assoc, sup_idem]

theorem ofData_eq_pushforward_eqUnit [Fact (b ≤ a)] (x : M.F) : ofDataUnitOne h x =
    RFiltration.pushforward ⟨eqUnitOne h, (eqUnitOne h).monotone⟩ eqUnit_eq (eqUnitOne h).map_top (RFiltration.eq52 b a x) :=
  RFiltration.ext (funext fun c => (eqUnit_eqLe_eq_eqPullback (x.step c)).symm)
end Sec14

end CoreLib.NSActOnOne
