import Arithmetic.V.EffectiveForm.AlgOfSize

section

namespace ExplicitBounds2.NS393.Zero4

def addPowAdd (a b : ℕ) : ℕ := (a + b + 2) ^ (a + 10) ^ 2

def MonotoneAndAddPow (a : ℕ) (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, addPowAdd a b ≤ G b

def Pred28 (a : ℕ) (G G' : ℕ → ℕ) : Prop := MonotoneAndAddPow a G ∧ ∀ b, G^[9] b ≤ G' b

def AndPowLe : Prop := ∀ a : ℕ, MonotoneAndAddPow a (addPowAdd a) ∧
  (∀ i b, (addPowAdd a)^[i] b ≤ (a + b + 2) ^ (a + 11) ^ (2 * i)) ∧ ∀ G, MonotoneAndAddPow a G →
    (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
        (∀ i b x e, x ≤ G^[i] b + a + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G^[i + 1] b) ∧
    (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → 1000 * (x + y + x * y + 1) ≤ G^[i + 1] b ∧ G x ≤
        G^[i + 1] b) ∧
    ∀ i G', (∀ b, G^[9 ^ (i + 1)] b ≤ G' b) → Pred28 a G^[9 ^ i] G'

end ExplicitBounds2.NS393.Zero4
