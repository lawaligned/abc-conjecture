import Arithmetic.ExplicitBounds.FinFintypeSub.FintypeDecidableImpImpFintype

section

namespace ExplicitBounds2.NS393.FinFintypeSub
open Arithmetic2 Arithmetic2.V.EffectiveForm NS393.NSAddLePow

structure InheritCramerTangent : Prop where
  impFintype : ImpFintypeFieldImpMvPolynomial
  inherit : ImpFintypeField
  cramer : ImpFintypeImp2
  tangent : MvPolynomialImpImpFintype
  natural : FintypeDecidableEqStruct
  sizes : MvPolynomialImpFintype
  field151 : FintypeDecidableEqStructAbsFinite
  span : FintypeDecidableEqMatrix
  equations : ImpFintypeDecidableEqCommRingFintypeImp
  field114 : ImpFintypeDecidableEq2
  impFintype2 : ImpFintypeDecidableImp
  values : FintypeDecidableImpImpFintypeImp
  etale : FintypeDecidableEqFintypeImpImpFin
  model : MvPolynomialImpImpFintypeImpImpFintype
  gate : LeImpLeImpLe
  fintypeDecidable : FintypeDecidableImpImpFintype

theorem mvPolynomial11 (t : InheritCramerTangent) (bounded : MvPolynomialLeImp) : MvPolynomialImpAndPow :=
  t.fintypeDecidable t.etale (t.values (t.tangent bounded t.cramer) t.impFintype t.natural t.sizes t.field151)
      t.span t.field151
    (t.model bounded t.inherit t.equations t.field114 t.impFintype2 t.natural) t.gate

end ExplicitBounds2.NS393.FinFintypeSub
