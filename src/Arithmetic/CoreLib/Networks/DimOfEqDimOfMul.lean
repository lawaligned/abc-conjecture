module

public import Arithmetic.CoreLib.Networks.TameAnd
public import Arithmetic.CoreLib.Networks.AbsSumFintype
import Arithmetic.CoreLib.Networks.PredEqPullEqEq

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks
variable {r : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)}

open NSAux4 in
theorem dimOf_eq_dimOf_mul4 (h : MoveFintypeImp r) {ρ : ZeroImpSubUnitImp r} (m : ZeroTrivObjZero ρ) {I I' : Finset BitIdx} (hd : Disjoint I I')
    (w : MulFintypeImp r I I') {ι κ : Type} [Fintype ι] [Fintype κ] (S : m.W.N.Sub ι) (T : m.W.N.Sub κ)
    (hS : AbsSumFintype (absExistsAnd VarPath.PosPath m.F I) ι S) (hT : AbsSumFintype (absExistsAnd VarPath.PosPath m.F I') κ T) :
    FinSystem.dimOf (M := m.W.N) (S.fn169 T) = FinSystem.dimOf S * FinSystem.dimOf T := by
  obtain ⟨ρ'⟩ := w.r.nonempty_zeroImp5
  obtain ⟨W⟩ : Nonempty (zero2 ρ' (w.A.pc VarPath.trivObj, w.B.pc VarPath.trivObj) (w.A.pr VarPath.trivObj, w.B.pr VarPath.trivObj)) :=
    aux440 _ _ _ le_sup_right (by rw [ρ'.M.rel_eq_rel8, ρ'.rel_eq2]; exact ENNReal.ofReal_ne_top)
  have L := eqEqEq ρ ρ'
  obtain ⟨S', h6, _, _, U, hU, x2⟩ := pred_eq_pullEq_eq2 W m h hS
  obtain ⟨T', eT, _, _, U', hU', x3⟩ := pred_eq_pullEq_eq W m h hT
  exact (L.dimOf_eq_dimOf3 (L.fn169 h6 eT)).trans ((dimOf_eq_mul_dimOf2 W hU hU' x2 x3).trans
    (congrArg₂ (· * ·) (L.dimOf_eq_dimOf3 h6).symm (L.dimOf_eq_dimOf3 eT).symm))

theorem finsetDisjoint (h : MoveFintypeImp r) {ρ : ZeroImpSubUnitImp r} (m : ZeroTrivObjZero ρ)
    (w : ∀ I I', Disjoint I I' → Nonempty (MulFintypeImp r I I')) : FinsetDisjointImp VarPath.PosPath m.F :=
  fun I I' hd _ _ _ _ S T hS hT => (w I I' hd).elim fun w =>
    dimOf_eq_dimOf_mul_dimOf _ _ (fun S T hS hT => dimOf_eq_dimOf_mul4 h m hd w S T hS hT) S T hS hT

end CoreLib.Networks
