module
public import Support.NSExistsFinsetLe.AbbrevDivNotEq
public import Support.NSExistsFinsetLe.EqZeroMin
public import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

namespace NSExistsFinsetLe
open Finset NSAux31
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

def transProdCongrLeftTrans {X X' H : Type} (ε : X' × H ≃ X) (pm : H → Equiv.Perm X') (fl : Equiv.Perm H) : Equiv.Perm X :=
  (ε.symm.trans ((Equiv.prodCongrLeft pm).trans ((Equiv.refl _).prodCongr fl))).trans ε
@[simp] lemma transProd_eq {X X' H : Type} (ε : X' × H ≃ X) (pm fl o u) :
    transProdCongrLeftTrans ε pm fl (ε (o, u)) = ε (pm u o, fl u) := by simp [transProdCongrLeftTrans]

def condOne {D H : Type} (port : D × Bool ↪ H) (p : (D × Bool) × H) (b : Bool) : H := cond b (port p.1) p.2

end
end NSExistsFinsetLe
