module
public import Support.NSExistsFinsetLe.Lemmas2

@[expose] public section

namespace NSExistsFinsetLe
open Finset NSAux31
open Classical
noncomputable section

def eqZeroMin {α : Type} [LinearOrder α] {u : ℕ} (l : BoolCube u × Fin u) (it : BoolCube u → α) (p : BoolCube u) : α :=
  if p l.2 = 0 then min (it p) (it (p + l.1)) else max (it p) (it (p + l.1))
def Struct10 {α β : Type} [LinearOrder α] {u : ℕ} (key : α → β) :
    List (BoolCube u × Fin u) → (BoolCube u → α) → Prop
  | [], _ => True
  | l :: boolCubeImpField, it => (∀ p, key (it p) = key (it (p + l.1)) → it p = it (p + l.1)) ∧
      Struct10 key boolCubeImpField (eqZeroMin l it)
def ExistsListBoolCube : Prop := ∀ u, ∃ ly : List (BoolCube u × Fin u), ly.length ≤ (u + 1) ^ 2 ∧
  ∀ (α β : Type) [LinearOrder α] [LinearOrder β] (key : α → β), Monotone key →
    ∀ it : BoolCube u → α, Struct10 key ly it ↔ ∀ p q, key (it p) = key (it q) → it p = it q

end
end NSExistsFinsetLe
