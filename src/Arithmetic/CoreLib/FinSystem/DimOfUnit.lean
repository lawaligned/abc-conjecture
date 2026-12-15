module

public import Arithmetic.CoreLib.Fintype
import Arithmetic.CoreLib.RFiltration.DimOfEqDimOf

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

private theorem castMat_map_algebraMap_eq {ι κ : Type} (t : Matrix κ ι ℤ) : (castMat K t).map (algebraMap K K') = castMat K' t := by
  ext k i
  simp

namespace FinSystem.BaseChange
variable {M : FinSystem.{0} K} {N : FinSystem.{0} K'} (B : FinSystem.BaseChange M N) {ι : Type} [Fintype ι]

private def fn66 (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι := ⟨B.app ι, OrderHomClass.mono _⟩

private theorem rel_app_eq_rel (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [rel_eq_ofReal_rel, ModularVal.rel, eq_dimOf, ← InfHomClass.map_inf, B.fintypeEq]
end FinSystem.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem FieldSystem.dimOf_unit (A : FieldSystem K) {N : FinSystem.{0} K'} (B : FinSystem.BaseChange A.M N)
    {b : FinSystem.SysAction (RenamingGroup CoordIdx) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.DimOfEqDimOf N (B.fn66 Unit) b where
  dimOf := B.fintypeEq Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.fintypeEq Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (VarPath.foldrAddTrivObj (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem Fintype2.aux290 {A : FieldSystem ℚ} {T : Closed2} {b : InclOfFintypeSub A.M T} (r : Fintype2 A b K) :
    Nonempty (Fintype2 A b K') := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.nonempty_baseChange (K' := K')
  obtain ⟨a, ha⟩ := B.app_eq7 ⟨r.res.act, r.res.fintypeSubDimOf⟩
  refine ⟨{ res := (r.res.dimOf_unit B fun g => ha g Unit).eqEq22
            red := (B.fn66 _).comp r.red
            fintypeSubDimOfEq S := (B.fintypeEq _ _).trans (r.fintypeSubDimOfEq S)
            varPathCoordIdxIsTameImpRed x c hx := congrArg (B.app Unit) (r.varPathCoordIdxIsTameImpRed x c hx)
            fintypeSub g ι _ S := (congrArg (B.app ι) (r.fintypeSub g ι S)).trans (ha g ι _).symm
            sub7 S S' := (congrArg (B.app _) (r.sub7 S S')).trans (B.app_oplus_eq_app_oplus_app _ _)
            field87 t S := ?_ }⟩
  obtain ⟨le, rel⟩ := r.field87 t S
  have e := B.fintypeMatrix2 (castMat K t) (r.red S)
  rw [castMat_map_algebraMap_eq] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((B.rel_app_eq_rel _ _).trans_le rel)⟩

end CoreLib
