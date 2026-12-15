module

public import Arithmetic.CoreLib.FinSystem.FintypeSubImp
public import Arithmetic.CoreLib.NSActOnOne.CarrierEqTheoremSubEqPow

@[expose] public section

open scoped ENNReal
noncomputable section
namespace CoreLib.Networks.NSRelEqRel
open LatticeSystem LatticeSystem.Sub NSActOnOne
variable {M : LatticeSystemStrictFintypeSubRel.{0} ℚ} {A B : M.toLatticeSystem.Sub Unit} {h : B ≤ A} {hfin : M.rel A B ≠ ∞}
  {ι κ : Type} [Fintype ι] [Fintype κ]

def fn216 (T : (M.fn148 A B h hfin).Sub ι) : M.toLatticeSystem.Sub ι := (up ι).symm (LatticeSystemStrictFintypeSubRel.lift T)

def fn70 (h : B ≤ A) (hfin : M.rel A B ≠ ∞) (ι : Type) [Fintype ι] : M.toLatticeSystem.Sub ι →o (M.fn148 A B h hfin).Sub ι where
  toFun S := LatticeSystemStrictFintypeSubRel.eq52 h hfin (up ι S)
  monotone' _ _ l := LatticeSystemStrictFintypeSubRel.le275 ((up ι).monotone l)

theorem eq_lift (T : (M.fn148 A B h hfin).Sub ι) : up ι (fn216 T) = LatticeSystemStrictFintypeSubRel.lift T := (up ι).apply_symm_apply _
theorem injective13 : Function.Injective (fn216 : (M.fn148 A B h hfin).Sub ι → M.toLatticeSystem.Sub ι) :=
  (up ι).symm.injective.comp LatticeSystemStrictFintypeSubRel.injective_lift
theorem eq476 (S T : (M.fn148 A B h hfin).Sub ι) : fn216 (S ⊓ T) = fn216 S ⊓ fn216 T :=
  (congrArg (up ι).symm (LatticeSystemStrictFintypeSubRel.lift_eq_lift S T)).trans ((up ι).symm.map_inf _ _)
theorem eq435 (S T : (M.fn148 A B h hfin).Sub ι) : fn216 (S ⊔ T) = fn216 S ⊔ fn216 T :=
  (congrArg (up ι).symm (LatticeSystemStrictFintypeSubRel.lift_eq_lift2 S T)).trans ((up ι).symm.map_sup _ _)
theorem top_sub_eq_pow : fn216 (⊤ : (M.fn148 A B h hfin).Sub ι) = A.pow ι :=
  (up ι).symm_apply_eq.2 (LatticeSystemStrictFintypeSubRel.lift_top_eq_top.trans (pow_eq_eqGt A).symm)
theorem bot_sub_eq_pow : fn216 (⊥ : (M.fn148 A B h hfin).Sub ι) = B.pow ι :=
  (up ι).symm_apply_eq.2 (LatticeSystemStrictFintypeSubRel.lift_bot_eq_bot.trans (pow_eq_eqGt B).symm)
theorem map_eq_map11 (t : Matrix κ ι ℚ) (S : (M.fn148 A B h hfin).Sub ι) :
    fn216 (S.map t : (M.fn148 A B h hfin).Sub κ) = (fn216 S).map t ⊔ B.pow κ :=
  (up κ).symm_apply_eq.2 <| (LatticeSystemStrictFintypeSubRel.lift_map_sub_eq_lift_map t S).trans <| by rw [OrderIso.map_sup, map_eq_map_oneMul, pow_eq_eqGt, eq_lift]
theorem eq230 (t : Matrix κ ι ℚ) (S : (M.fn148 A B h hfin).Sub κ) :
    fn216 (S.pullback t : (M.fn148 A B h hfin).Sub ι) = (fn216 S).pullback t ⊓ A.pow ι :=
  (up ι).symm_apply_eq.2 <| (LatticeSystemStrictFintypeSubRel.lift_pullback_sub_eq_lift_pullback t S).trans <| by rw [OrderIso.map_inf, pullback_eq_pullback_oneMul, pow_eq_eqGt, eq_lift]
theorem pow_le8 (T : (M.fn148 A B h hfin).Sub ι) : B.pow ι ≤ fn216 T :=
  bot_sub_eq_pow.ge.trans ((up ι).symm.monotone (LatticeSystemStrictFintypeSubRel.lift_le_lift_le.2 bot_le))
theorem le_pow22 (T : (M.fn148 A B h hfin).Sub ι) : fn216 T ≤ A.pow ι :=
  ((up ι).symm.monotone (LatticeSystemStrictFintypeSubRel.lift_le_lift_le.2 le_top)).trans top_sub_eq_pow.le
theorem rel_eq_rel14 (S T : (M.fn148 A B h hfin).Sub ι) : (M.fn148 A B h hfin).rel S T = M.rel (fn216 S) (fn216 T) := by
  rw [LatticeSystemStrictFintypeSubRel.rel_eq_rel_lift, ← eq_lift, ← eq_lift, rel_eq_rel7]

theorem eq390 {S : M.toLatticeSystem.Sub ι} (h₁ : B.pow ι ≤ S) (h₂ : S ≤ A.pow ι) : fn216 (fn70 h hfin ι S) = S :=
  (up ι).symm_apply_eq.2 <| (LatticeSystemStrictFintypeSubRel.lift_eq_eqGt _).trans <| by
    rw [← pow_eq_eqGt, ← pow_eq_eqGt, ← OrderIso.map_inf, ← OrderIso.map_sup, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem eq537 (T : (M.fn148 A B h hfin).Sub ι) : fn70 h hfin ι (fn216 T) = T :=
  injective13 (eq390 (pow_le8 T) (le_pow22 T))
theorem eq262 {S : M.toLatticeSystem.Sub ι} {T : (M.fn148 A B h hfin).Sub ι} (e : fn216 T = S) : fn70 h hfin ι S = T :=
  e ▸ eq537 T

end CoreLib.Networks.NSRelEqRel
