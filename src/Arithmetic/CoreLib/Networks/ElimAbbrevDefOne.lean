module

public import Arithmetic.CoreLib.ExistsZeroLt.NonemptySetFlatImports

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSEq12
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]

def someOneEq {I : Type} [DecidableEq I] (T : (V → X) → ℚ) (u : V) (c : X → I) (z : Option V → X × I) : ℚ :=
  if c (z (some u)).1 = (z none).2 then T fun v => (z (some v)).1 else 0

variable {I J P : Type} [DecidableEq I] [DecidableEq J]

def Eq10 (G : Type) [SMul G I] (T : (V → X) → ℚ) (u : V) (c : X → I) : Prop :=
  ∀ g : G, ∃ r : V → X → X, (∀ x : V → X, T (fun v => r v (x v)) = T x) ∧ ∀ a, c (r u a) = g • c a

def fn79 (A : Finset I) (T : (V → X) → ℚ) (u : V) (c : X → I) (x : V → X) : ℚ := if c (x u) ∈ A then T x else 0

abbrev elimAbbrevDefOne (p : P) (y : V → P) : Option V → P := fun o => o.elim p y

abbrev defOneOneImp (q p : P) (y : V → P) : Option (Option V) → P := elimAbbrevDefOne q (elimAbbrevDefOne p y)

def one_one2 (T : (V → X) → ℚ) (u : V) (c : X → I) (z : Option (Option V) → X × I) : ℚ :=
  if c (z (some (some u))).1 = (z (some none)).2 ∧ c (z (some (some u))).1 = (z none).2
    then T fun v => (z (some (some v))).1 else 0

def fn4 {G : Type} [SMul G I] (w : J → G) (T : (V → X) → ℚ) (u : V) (c : X → I)
    (z : Option (Option V) → (X × I) × J) : ℚ :=
  if (∀ v, (z (some (some v))).2 = (z (some (some u))).2) ∧ c (z (some (some u))).1.1 = (z (some none)).1.2 ∧
      w (z (some (some u))).2 • c (z (some (some u))).1.1 = (z none).1.2
    then T fun v => (z (some (some v))).1.1 else 0

end CoreLib.Networks.NSEq12
