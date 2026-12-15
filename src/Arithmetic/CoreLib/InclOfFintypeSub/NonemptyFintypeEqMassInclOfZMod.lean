module

public import Arithmetic.CoreLib.Fintype
import Arithmetic.CoreLib.Closed.EqCastMatEqGt
import Arithmetic.CoreLib.RFiltration.DimOfEqDimOf
import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelToRealEqDimOf

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

namespace InclOfFintypeSub
variable {M : FinSystem.{0} ℚ} {T : Closed2} (b : InclOfFintypeSub M T) {K : Type} [Field K] (r : T.Struct54 K)
  {ι κ : Type} [Fintype ι] [Fintype κ]

private def truncMod : M.Sub ι →o r.M.Sub ι := r.ρ.comp b.inclOf

private theorem mem61 (S : M.Sub ι) : b.inclOf S ∈ T.C ι := (b.pure S).1.1
private theorem le_pow23 (S : M.Sub ι) : b.inclOf S ≤ T.o.pow ι := (b.pure S).1.2.1

private theorem dimOf_truncMod_eq_dimOf (S : M.Sub ι) : FinSystem.dimOf (b.truncMod r S) = FinSystem.dimOf S :=
  (r.fintypeMemLe3 _ (b.mem61 S) (b.le_pow23 S)).trans (b.pure S).2

private theorem sub7 (S : M.Sub ι) (S' : M.Sub κ) :
    b.truncMod r (S.oplus S' : M.Sub (ι ⊕ κ)) = (b.truncMod r S).oplus (b.truncMod r S') :=
  (congrArg r.ρ (b.oplus S S')).trans (r.fintypeMemLePowImp _ (b.mem61 S) (b.le_pow23 S) _ (b.mem61 S') (b.le_pow23 S'))

private theorem field87 (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (b.truncMod r S).map (castMat K t) ≤ b.truncMod r (S.map (castMat ℚ t)) ∧
    r.M.rel (b.truncMod r (S.map (castMat ℚ t))) ((b.truncMod r S).map (castMat K t)) ≤
      T.rel (b.inclOf (S.map (castMat ℚ t))) ((b.inclOf S).map t) := by
  have e : (b.truncMod r S).map (castMat K t) = r.ρ ((b.inclOf S).map t) := (r.fintypeMatrixMemLePow t _ (b.mem61 S) (b.le_pow23 S)).symm
  rw [e]
  refine ⟨r.ρ.mono (b.map t S), ?_⟩
  exact (r.rel_eq_rel_window (b.mem61 _) (b.le_pow23 _) (T.fintypeMatrixMemMapMem t _ (b.mem61 S)) ((b.map t S).trans (b.le_pow23 _))).trans_le
    (T.rel_le_rel3 _ le_sup_left)

private theorem dimOf_truncMod_eq_dimOf2 {S S' : M.Sub ι} (h : b.inclOf (S ⊔ S') = b.inclOf S ⊔ b.inclOf S') :
    FinSystem.dimOf (b.truncMod r S ⊓ b.truncMod r S') = FinSystem.dimOf (S ⊓ S') := by
  have sup : b.truncMod r (S ⊔ S') = b.truncMod r S ⊔ b.truncMod r S' :=
    (congrArg r.ρ h).trans (r.fintypeMemLe _ (b.mem61 S) (b.le_pow23 S) _ (b.mem61 S') (b.le_pow23 S'))
  have mod := FinSystem.dimOf_add_dimOf_eq_dimOf_add_dimOf (b.truncMod r S) (b.truncMod r S')
  rw [← sup, b.dimOf_truncMod_eq_dimOf, b.dimOf_truncMod_eq_dimOf, b.dimOf_truncMod_eq_dimOf] at mod
  linarith [FinSystem.dimOf_add_dimOf_eq_dimOf_add_dimOf S S']

private theorem dimOf_eq_iSup_along_eq_gt_castMat (v : Matrix ι κ ℤ) (U : κ → M.Sub Unit) :
    FinSystem.dimOf (M := r.M) (⨆ i, LatticeSystem.Sub.along (fun j => castMat K v j i) (b.truncMod r (U i))) =
      T.fn262 (LatticeSystem.Sub.fn46 v fun i => b.inclOf (U i)) := by
  have mem := Closed2.mem60 v fun i => b.mem61 (U i)
  have le : (LatticeSystem.Sub.fn46 v fun i => b.inclOf (U i)) ≤ T.o.pow ι := Finset.sup_le fun i _ =>
    (b.map (Matrix.of fun j _ => v j i) (U i)).trans (b.le_pow23 _)
  rw [← r.fintypeMemLe3 _ mem le, r.eq_castMat_eq_gt v fun i => ⟨b.mem61 _, b.le_pow23 _⟩, FinSystem.sub_eq_iSup_along]
  rfl
end InclOfFintypeSub

namespace Full.Local2
variable {Z : Full} {P : ℕ} [hP : Fact P.Prime] (D : Z.Local2 P) (r : D.R.T.Struct54 (ZMod P))

private theorem dimOf_truncMod {a : FinSystem.SysAction (RenamingGroup CoordIdx) r.M}
    (ha : ∀ g S, (a.hom g).app Unit (D.inclOf2.truncMod r S) = D.inclOf2.truncMod r ((Z.eqMassEq.act.hom g).app Unit S)) :
    Z.eqMassEq.DimOfEqDimOf r.M (D.inclOf2.truncMod r) a where
  dimOf := D.inclOf2.dimOf_truncMod_eq_dimOf r
  top := (congrArg r.ρ (D.inclOf2.inclOf_top_eq Z.rep.mass)).trans r.pow_eq_top
  act := ha
  pair _ _ hx hx' β β' := D.inclOf2.dimOf_truncMod_eq_dimOf2 r (D.inclOf_step_eq_inclOf hP.out hx hx' β β')
  power c _ _ _ _ v x β hx := by
    obtain ⟨w, rfl⟩ : ∃ w, castMat (ZMod P) w = v :=
      ⟨fun j i => (ZMod.intCast_surjective (v j i)).choose,
        Matrix.ext fun j i => (ZMod.intCast_surjective (v j i)).choose_spec⟩
    refine (D.inclOf2.dimOf_eq_iSup_along_eq_gt_castMat r w _).trans (Eq.trans ?_ (D.inclOf2.dimOf_eq_iSup_along_eq_gt_castMat r w _).symm)
    have pow := fun i => D.isTameImpInclOf _ (β i) (c.pow_isTame_and_foldrAdd (hx i)).1
    have sum := fun i => D.isTameImpInclOf _ (β i) (c.pow_isTame_and_foldrAdd (hx i)).2
    exact (congrArg (fun V => D.R.T.fn262 (LatticeSystem.Sub.fn46 w V)) (funext pow)).trans
      ((D.eq_gt_pow_eq_gt_foldrAdd_ofFn hP.out c w x β hx).trans (congrArg (fun V => D.R.T.fn262 (LatticeSystem.Sub.fn46 w V)) (funext sum)).symm)

theorem nonempty_fintype_eqMass_inclOf_zMod : Nonempty (Fintype2 Z.eqMassEq D.inclOf2 (ZMod P)) := by
  obtain ⟨r⟩ := D.R.T.nonempty_struct_zMod P (D.fintypeDecidable49 hP.out)
  obtain ⟨a, x2, x3⟩ := r.app_eq7 ZMod.intCast_surjective D.act
  have act : ∀ g ι [Fintype ι] (S : Z.M.Sub ι),
      (a.hom g).app ι (D.inclOf2.truncMod r S) = D.inclOf2.truncMod r ((Z.eqMassEq.act.hom g).app ι S) := fun g ι _ S =>
    (x3 g ι _ (D.inclOf2.mem61 S) (D.inclOf2.le_pow23 S)).trans (congrArg r.ρ (D.app_inclOf_eq_inclOf_app hP.out g S))
  exact ⟨{ res := (D.dimOf_truncMod r (a := ⟨a, x2⟩) fun g => act g Unit).eqEq22
           red := D.inclOf2.truncMod r
           fintypeSubDimOfEq := D.inclOf2.dimOf_truncMod_eq_dimOf r
           varPathCoordIdxIsTameImpRed _ _ _ := rfl
           fintypeSub g ι _ S := (act g ι S).symm
           sub7 := D.inclOf2.sub7 r
           field87 := D.inclOf2.field87 r }⟩
end Full.Local2

end CoreLib
