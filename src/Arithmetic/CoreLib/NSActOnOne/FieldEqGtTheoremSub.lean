module

public import Arithmetic.CoreLib.NSActOnOne.DimOfEqSumDimOfSubDimOfEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace NSActOnOne2
open LatticeSystem LatticeSystem.Sub FinSystem MetricCone
variable {R : Type} [CommRing R] {M : FinSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (C : M.FinAddOne)

def field17 (Y : Fin C.n → M.Sub ι) : C.eq53.Sub ι := LatticeSystemStrictFintypeSubRel.eq52 C.piProd_fin_eq_gt (rel_ne6 _ _) (fn170 Y)

theorem lift_field_eq {Y : Fin C.n → M.Sub ι} (hb : ∀ j, (C.c j.succ).pow ι ≤ Y j)
    (ha : ∀ j, Y j ≤ (C.c j.castSucc).pow ι) : lift C (field17 C Y) = fn170 Y :=
  (LatticeSystemStrictFintypeSubRel.lift_eq_eqGt _).trans (by
    rw [piProd_eqGt_eq_gt_pow, piProd_eqGt_eq_gt_pow, inf_eq_left.2 (le260 ha), sup_eq_left.2 (le260 hb)])

theorem lift_map_eq_lift (t : Matrix κ ι R) (X : C.eq53.Sub ι) : lift C (X.map t) =
    (lift C X).map (oneMulKroneckerMap _ t) ⊔ fn170 fun j : Fin C.n => (C.c j.succ).pow κ :=
  (lift_map_sub_eq_lift_map t X).trans (congrArg _ (piProd_eqGt_eq_gt_pow _))

theorem lift_pullback_eq_lift (t : Matrix κ ι R) (X : C.eq53.Sub κ) : lift C (X.pullback t) =
    (lift C X).pullback (oneMulKroneckerMap _ t) ⊓ fn170 fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  (lift_pullback_sub_eq_lift_pullback t X).trans (congrArg _ (piProd_eqGt_eq_gt_pow _))

abbrev theoremFintypeDefFieldEq (j : Fin C.n) : FinSystem.{u} R := M.theoremFintypeImp _ _ (aux504 C j)

def fieldEqGtTheoremSub (S : ∀ j, (theoremFintypeDefFieldEq C j).Sub ι) : C.eq53.Sub ι := field17 C fun j => fn216 (S j)

theorem lift_fieldEq_eq_gt (S : ∀ j, (theoremFintypeDefFieldEq C j).Sub ι) : lift C (fieldEqGtTheoremSub C S) = fn170 fun j => fn216 (S j) :=
  lift_field_eq C (fun j => pow_le8 (S j)) fun j => le_pow22 (S j)

theorem fieldEq_eq_fieldEq (S T : ∀ j, (theoremFintypeDefFieldEq C j).Sub ι) : fieldEqGtTheoremSub C (S ⊓ T) = fieldEqGtTheoremSub C S ⊓ fieldEqGtTheoremSub C T :=
  eq384 (by simp only [lift_eq_lift, lift_fieldEq_eq_gt, Pi.inf_apply, eq476, eq_gt_eq12])

theorem fieldEq_eq_fieldEq2 (S T : ∀ j, (theoremFintypeDefFieldEq C j).Sub ι) : fieldEqGtTheoremSub C (S ⊔ T) = fieldEqGtTheoremSub C S ⊔ fieldEqGtTheoremSub C T :=
  eq384 (by simp only [lift_eq_lift2, lift_fieldEq_eq_gt, Pi.sup_apply, eq435, eq_gt_eq6])

theorem fieldEq_top_theoremFintype_sub : fieldEqGtTheoremSub C (⊤ : ∀ j, (theoremFintypeDefFieldEq C j).Sub ι) = ⊤ :=
  eq384 (by simp only [lift_top_eq_top, lift_fieldEq_eq_gt, Pi.top_apply, top_sub_eq_pow])

theorem fieldEq_bot_theoremFintype_sub : fieldEqGtTheoremSub C (⊥ : ∀ j, (theoremFintypeDefFieldEq C j).Sub ι) = ⊥ :=
  eq384 (by simp only [lift_bot_eq_bot, lift_fieldEq_eq_gt, Pi.bot_apply, bot_sub_eq_pow])

theorem fieldEq_eq_gt_map (t : Matrix κ ι R) (S : ∀ j, (theoremFintypeDefFieldEq C j).Sub ι) :
    fieldEqGtTheoremSub C (fun j => (S j).map t) = (fieldEqGtTheoremSub C S).map t :=
  eq384 (by simp only [lift_map_eq_lift, lift_fieldEq_eq_gt, map_eq_map11, eq_gt_eq6, eq_gt_map_eq_map_oneMul_unit])

theorem fieldEq_eq_gt_pullback (t : Matrix κ ι R) (S : ∀ j, (theoremFintypeDefFieldEq C j).Sub κ) :
    fieldEqGtTheoremSub C (fun j => (S j).pullback t) = (fieldEqGtTheoremSub C S).pullback t :=
  eq384 (by simp only [lift_pullback_eq_lift, lift_fieldEq_eq_gt, eq230, eq_gt_eq12, eq_gt_pullback_eq])

theorem dimOf_fieldEq_eq_sum (S : ∀ j, (theoremFintypeDefFieldEq C j).Sub ι) : dimOf (fieldEqGtTheoremSub C S) = ∑ j, dimOf (S j) := by
  simp only [dimOf_eq_sum_dimOf_sub_dimOf_eq C (lift_fieldEq_eq_gt C S), dimOf_eq_dimOf_sub]

theorem fieldEq_eq_gt_eqPullback (S : M.Sub ι) : fieldEqGtTheoremSub C (fun j => eqPullbackSelMat (aux504 C j) ι S) = C.defFinAddEq ι S :=
  eq384 (by simp only [lift_fieldEq_eq_gt, eqPullback_eq_pow, lift_defFin_eq]; rfl)

theorem app_iInf_eq2 {J : Type} {P : J → LatticeSystem.{u} R} {N : LatticeSystem.{u} R}
    (ψ : ∀ (ι : Type) [Fintype ι], (∀ j, (P j).Sub ι) → N.Sub ι)
    (inf : ∀ ι [Fintype ι] S T, ψ ι (S ⊓ T) = ψ ι S ⊓ ψ ι T) (sup : ∀ ι [Fintype ι] S T, ψ ι (S ⊔ T) = ψ ι S ⊔ ψ ι T)
    (top : ∀ ι [Fintype ι], ψ ι ⊤ = ⊤) (bot : ∀ ι [Fintype ι], ψ ι ⊥ = ⊥)
    (map : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S, ψ κ (fun j => Sub.map t (S j)) = (ψ ι S).map t)
    (comap : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S,
      ψ ι (fun j => Sub.pullback t (S j)) = (ψ κ S).pullback t) :
    ∃ φ : (LatticeSystem.piProd P).Hom N, ∀ ι [Fintype ι] S, φ.app ι (iInfOneComap S) = ψ ι S := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => ψ ι (omitFintypeTheorem A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_,
    fun t A => ?_⟩, fun ι _ S => congrArg (ψ ι) (omitFintype_iInf_eq S)⟩
  · rw [← sup, ← iInf_omitFintype_eq A, ← iInf_omitFintype_eq B, ← iInf_eq_iInf10]; simp only [omitFintype_iInf_eq]
  · dsimp only
    rw [← inf, ← iInf_omitFintype_eq A, ← iInf_omitFintype_eq B, ← iInf_eq_iInf11]; simp only [omitFintype_iInf_eq]
  · dsimp only
    rw [← iInf_top_sub_eq, omitFintype_iInf_eq, top]
  · dsimp only
    rw [← iInf_bot_sub_eq, omitFintype_iInf_eq, bot]
  · change ψ _ (omitFintypeTheorem (A.map t)) = (ψ _ (omitFintypeTheorem A)).map t
    rw [← map, ← iInf_omitFintype_eq A, ← iInf_eq_gt_map]; simp only [omitFintype_iInf_eq]
  · change ψ _ (omitFintypeTheorem (A.pullback t)) = (ψ _ (omitFintypeTheorem A)).pullback t
    rw [← comap, ← iInf_omitFintype_eq A, ← iInf_eq_gt_pullback]; simp only [omitFintype_iInf_eq]

theorem dimOf_eq_sum_dimOf_eq_omitFintype {J : Type} [Fintype J] {P : J → FinSystem.{u} R} (A : (FinSystem.piProd P).Sub ι) :
    dimOf A = ∑ j, dimOf (M := P j) (omitFintypeTheorem A j) := by
  have bot : omitFintypeTheorem (N := fun j => (P j).toLatticeSystem) (⊥ : (FinSystem.piProd P).Sub ι) = ⊥ :=
    (congrArg omitFintypeTheorem iInf_bot_sub_eq.symm).trans (omitFintype_iInf_eq _)
  refine (ENNReal.toReal_sum fun j _ => rel_ne6 _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (fun B => ((P j).rel (omitFintypeTheorem A j) B).toReal) (congrFun bot j)

theorem fintypeSub_and_fintype_sub_app_iInf_eq : ∃ φ : (FinSystem.piProd fun j => M.theoremFintypeImp _ _ (aux504 C j)).toLatticeSystem.Hom C.eq53.toLatticeSystem, FintypeSubDimOf φ ∧
    ∀ ι [Fintype ι] (S : M.Sub ι), φ.app ι (iInfOneComap fun j => eqPullbackSelMat (aux504 C j) ι S) = C.defFinAddEq ι S := by
  obtain ⟨φ, hφ⟩ := app_iInf_eq2 (P := fun j => (theoremFintypeDefFieldEq C j).toLatticeSystem) (N := C.eq53.toLatticeSystem) (fun ι _ => fieldEqGtTheoremSub C)
    (fun _ _ => fieldEq_eq_fieldEq C) (fun _ _ => fieldEq_eq_fieldEq2 C) (fun _ _ => fieldEq_top_theoremFintype_sub C) (fun _ _ => fieldEq_bot_theoremFintype_sub C)
    (fun _ _ _ _ => fieldEq_eq_gt_map C) fun _ _ _ _ => fieldEq_eq_gt_pullback C
  refine ⟨φ, fun ι _ A => ?_, fun ι _ S => (hφ ι _).trans (fieldEq_eq_gt_eqPullback C S)⟩
  have e : φ.app ι A = fieldEqGtTheoremSub C (omitFintypeTheorem A) := (congrArg _ (iInf_omitFintype_eq A).symm).trans (hφ ι _)
  exact (congrArg dimOf e).trans ((dimOf_fieldEq_eq_sum C _).trans (dimOf_eq_sum_dimOf_eq_omitFintype A).symm)
end NSActOnOne2

end CoreLib
