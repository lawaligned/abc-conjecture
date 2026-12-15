module

public import Arithmetic.CoreLib.NSAbsFinEq.InfIsValidAndInf
public import Arithmetic.CoreLib.NSAbsFinEq.Loc

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq

open MetricCone
namespace ImpImp5
variable {R : UltrafilterFilterLeAtTopImp} (S : ImpImp5 R)
@[reducible] def eq27 : ConeActMulAction R where
  X := S.X
  smulEqSmul g x y := Subtype.ext (S.eqGt_eq_eqGt12 g x.1 y.1)
  projectiveVarietiesGeZero g t x := Subtype.ext (S.eqGt_smul_eq_smul_eqGt g t x.1)
  inner_SmulEqInner_ g x y := S.inner__eqGt_eq_inner_ g x.1 y.1
  D := S.D
  zero_le2 := S.zero_le2
  smul_eq_mul2 := S.smul_eq_mul2
  smulEq3 := S.smulEq3
  lowerSemicontinuous := S.lowerSemicontinuous
  bdd := S.fn189
  clip := S.aux11
  clipMemBdd a x := S.eqGt_mem_pred_mul a x.1 x.2
  le4 := S.le4
  nrmLeNrm := S.nrmLeNrm
  tendstoEqGtAtTop := S.tendstoEqGtAtTop
  bdd_smul _ t _ h := Pred23.smul h t
  κ := S.κ
  zeroLt7 := S.zeroLt7
  K := S.K
  field156 := S.field156
  field122 := S.field122
  field162 := S.field162
  field139 := S.field139
  field153 := S.field153
  field143 := S.field143
  B 𝔭 := (S.fam 𝔭).B
  ν 𝔭 := (S.fam 𝔭).ν
  field5 𝔭 := (S.fam 𝔭).field5
  smulEqSmul2 _ g x h := (S.field133 h).smulEqSmul2 g x
  distLeDist _ x y h := (S.field133 h).distLeDist x y
  distEq _ x h := (S.field133 h).distEq x
  memIcc _ x h := (S.field133 h).memIcc x
  eqZero _ x h := (S.field133 h).eqZero x
  smulEq _ t x p h := (S.field133 h).smulEq t x p
  smul3 _ g x p h := (S.field133 h).smul3 g x p
  sub8 _ x y p q h := (S.field133 h).sub8 x y p q
  inner_Le _ x z h := (S.field133 h).inner_Le x z
  distPowLeDistPow _ x p h := (S.field133 h).distPowLeDistPow x p
  col := S.sub_add_sum_depth
  mem8 := S.mem8
end ImpImp5

end CoreLib.NSAbsFinEq
