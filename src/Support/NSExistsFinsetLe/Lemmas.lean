module
public import Support.NSExistsFinsetLe.Lemmas2

@[expose] public section

namespace NSExistsFinsetLe
open Finset NSAux31
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

structure Struct51 (W : Type) (z : ℕ) where
  s : ℕ
  A : ℕ
  S : ℕ
  enc : Fin z ↪ W
  hs : 1 ≤ s

variable {E W O : Type} [Field E] [Fintype W] [Inhabited W] [Inhabited O]
  {Λ Λ' ι α β X X' R R' N : Type} {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ} {Γ : Struct51 W z}

def Struct51.fn65 (Γ : Struct51 W z) (c : ℕ) := 2 ^ c * (Γ.S + z ^ c)
def Struct51.up (Γ : Struct51 W z) (c : ℕ) : Struct51 W z :=
  ⟨2 ^ c * Γ.s, Γ.A + c, Γ.fn65 c, Γ.enc, Nat.mul_pos (by positivity) Γ.hs⟩
lemma pow_le_pow12 (h : c ≤ c') : 2 ^ c ≤ 2 ^ c' := Nat.pow_le_pow_right two_pos h
lemma le285 (h : c ≤ c') : Γ.fn65 c ≤ Γ.fn65 c' := Nat.mul_le_mul (pow_le_pow12 h) (by have := pow_le_pow11 (z := z) h; omega)
lemma pow_le10 : z ^ c ≤ Γ.fn65 c := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
lemma mul_le_add7 (n) : n * Γ.fn65 c ≤ Γ.fn65 (n + c) := by
  unfold Struct51.fn65; rw [pow_add 2, mul_assoc]
  have := pow_le_pow11 (z := z) (c.le_add_left n)
  gcongr; exact Nat.lt_two_pow_self.le
lemma add_le_add15 {a b} (h : a ≤ Γ.fn65 c) (h' : b ≤ Γ.fn65 c') : a + b ≤ Γ.fn65 (2 + (c + c')) := by
  have := le285 (Γ := Γ) (c.le_add_right c'); have := le285 (Γ := Γ) (c'.le_add_left c)
  have := mul_le_add7 (Γ := Γ) (c := c + c') 2; omega

variable {T T' : X → (R → O → W) → (Λ → W) → E}

variable {ν : X → (R → O → W) → N}
instance : NeZero z := ⟨by have := hz.out; omega⟩

variable {α1 : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ] [Fintype Λ']

variable {val : (α1 → O → W) → E} {ElimTrueEq : (α1 ⊕ R → O → W) → (X → Λ → W) → E}

end
end NSExistsFinsetLe
