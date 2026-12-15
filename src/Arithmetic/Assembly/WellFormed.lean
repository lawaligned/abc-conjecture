import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.StructImpDepBoolZero
import Arithmetic.E.NSAbsSomeEq.ValLatticePredImp

noncomputable section
namespace Arithmetic2.Assembly
open CoreLib Arithmetic2.E

variable {T : Problem} {s : JetTheory.ZeroZero2} {m : ℕ}

theorem wellFormed2 (h : NSAbsSomeEq.LeLe T s m) : ExplicitBounds2.NSNumAtomsFoldr.WellFormedLeOne T s m :=
  ⟨h.wf, h.tau, h.k, h.A, h.e, h.N, h.oneLeMul⟩

def eqCarrierEqValueEq {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : ExplicitBounds2.NSNumAtomsFoldr.Imp3 T s m dp w ε) : NSAbsSomeEq.ValLatticePredImp T s m dp w ε where
  𝔏 := L.carrier
  rk := L.arg60
  val := L.value
  Ψ := L.slope
  io := L.field66
  field14 := L.field164
  termPredZero := L.termStructImpZero
  le27 := L.memRulesMem3
  s''2 := L.memRulesMem
  field159 := L.memRulesMem4
  field155 := L.memRulesMemTermStructImp
  top := L.termStructImpAllAtoms
  termPredEval := L.termStructImp
  isValidImpAbsSome := L.predImpAbsSome
  con := L.memRulesMem2
  memRulesTerm := L.liouville

def carrierEqValue {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : NSAbsSomeEq.ValLatticePredImp T s m dp w ε) : ExplicitBounds2.NSNumAtomsFoldr.Imp3 T s m dp w ε where
  carrier := L.𝔏
  arg60 := L.rk
  value := L.val
  slope := L.Ψ
  field66 := L.io
  field164 := L.field14
  termStructImpZero := L.termPredZero
  memRulesMem3 := L.le27
  memRulesMem := L.s''2
  memRulesMem4 := L.field159
  memRulesMemTermStructImp := L.field155
  termStructImpAllAtoms := L.top
  termStructImp := L.termPredEval
  predImpAbsSome := L.isValidImpAbsSome
  memRulesMem2 := L.con
  liouville := L.memRulesTerm

end Arithmetic2.Assembly
