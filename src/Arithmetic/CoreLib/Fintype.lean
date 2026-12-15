module

public import Arithmetic.CoreLib.Full.EqGtPowEqGtFoldrAddOfFn
public import Arithmetic.CoreLib.GlobalSystem.GlobalSystem

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
set_option warn.classDefReducibility false
universe u

structure Fintype2 (A : FieldSystem ℚ) {T : Closed2} (b : InclOfFintypeSub A.M T) (K : Type) [Field K] where
  res : FieldSystem K
  red : ∀ {ι : Type} [Fintype ι], A.M.Sub ι →o res.M.Sub ι
  fintypeSubDimOfEq : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), FinSystem.dimOf (M := res.M) (red S) = FinSystem.dimOf S
  varPathCoordIdxIsTameImpRed : ∀ (x : VarPath CoordIdx) a, x.IsTame → red ((A.F x).step a) = (res.F x).step a
  fintypeSub : ∀ g ι [Fintype ι] (S : A.M.Sub ι), red ((A.act.hom g).app ι S) = (res.act.hom g).app ι (red S)
  sub7 : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ),
    red (S.oplus S' : A.M.Sub (ι ⊕ κ)) = (red S).oplus (red S')
  field87 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    (red S).map (castMat _ t) ≤ red (S.map (castMat ℚ t)) ∧
    res.M.rel (red (S.map (castMat ℚ t))) ((red S).map (castMat _ t)) ≤
      T.rel (b.inclOf (S.map (castMat ℚ t))) ((b.inclOf S).map t)

end CoreLib
