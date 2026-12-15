module
public import Support.NSLeMulImp.Lemmas2

@[expose] public section

namespace NSLeMulImp
open Finset NSAux31 NSExistsFinsetLe Classical
open W (F)
open Comp (Unary)
open Fintype (card)
noncomputable section
variable [Val]

def LeMulImp : Prop := ∀ a k, k ≤ a * a → ∃ (g : Fin (2 * 4 ^ a) → BoolCube k) (m C : ℕ),
  ∀ (J : Type) [Fintype J] (loc : J → BoolCube k), ∃ (pos : ℕ → J → BoolCube k) (mv : ℕ → J → Option (Fin (2 * 4 ^ a))),
    pos 0 = loc ∧ (∀ i j, pos (i + 1) j = pos i j + (mv i j).elim 0 g) ∧
    4 ^ a * ∑ u, ∑ p, (∑ i : Fin m, #{j | pos i j = u ∧ mv i j = some p}) ^ 2 ≤
      1000 * ∑ u, #{j | loc j = u} ^ 2 + C ∧
    ∀ v, 2 ^ k * #{j | pos m j = v} ^ 2 ≤ 1000 * ∑ u, #{j | loc j = u} ^ 2 + C

end
end NSLeMulImp
