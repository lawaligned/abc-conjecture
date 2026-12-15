module

public import Arithmetic.CoreLib.Plane

@[expose] public section

open Finset Filter Topology

namespace CoreLib

namespace finAddFinFinOption

abbrev NS3 := Fin 2 × Bool
abbrev Struct63 (g : ℕ) := Fin 2 → Fin g
abbrev Pred58 (g : ℕ) := Fin 2 × Fin (g + 1) × Fin g
abbrev LabelledNetwork (g : ℕ) := Fin 2 × Bool × Fin g

variable {g k : ℕ} {Q : Type}

def oneSuccOne (s : Struct63 g) (l : NS3) : Pred58 g := (l.1, if l.2 then (s l.1).succ else (s l.1).castSucc, s l.1.rev)

def oneLastZero (e : LabelledNetwork g) : Pred58 g := (e.1, if e.2.1 then Fin.last g else 0, e.2.2)

def fn91 (Q : Type) [DecidableEq Q] (z : NS3 → Q) : ℚ := if ∀ i, z (i, true) = z (i, false) then 1 else 0

def fn107 (g : ℕ) (Q : Type) [DecidableEq Q] (x : LabelledNetwork g → Q) : ℚ :=
  if ∀ i j, x (i, true, j) = x (i, false, j) then 1 else 0

def eqEq12 [Fintype Q] [DecidableEq Q] (B : Struct63 g → (NS3 → Q) → ℚ) (x : LabelledNetwork g → Q) : ℚ :=
  ∑ e : Pred58 g → Q, if ∀ p, e (oneLastZero p) = x p then ∏ s, B s fun l => e (oneSuccOne s l) else 0

def fn105 (L : Fin 3 → (NS3 → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) (z : NS3 → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if ∀ c, #{i | ω i = c} = τ c then ∏ i, L (ω i) fun l => z l i else 0

def Pred41 (L : Fin 3 → (NS3 → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) (M : Finset (Fin k)) (z : NS3 → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ (∀ i ∈ M, ω i = 0) ∧ ∀ i ∉ M, ω i = 0 → ∀ i' ∈ M, i' < i
    then ∏ i ∈ Mᶜ, L (ω i) fun l => z l i else 0

abbrev structImpFinImpFin (g k : ℕ) := Struct63 g → Fin 3 → Fin (k + 1)

def fn246 [Fintype Q] [DecidableEq Q] (L : Fin 3 → (NS3 → Q) → ℚ) (τ : structImpFinImpFin g k) : (LabelledNetwork g → Fin k → Q) → ℚ :=
  eqEq12 fun s => fn105 L k fun c => τ s c

def aux25 (g k j A A' : ℕ) : Finset (Fin j → structImpFinImpFin g k) :=
  {τ | (∀ i s, ∑ c, (τ i s c : ℕ) = k) ∧ ∑ i, ∑ s, (τ i s 2 : ℕ) < A ∧ ∑ i, ∑ s, (τ i s 1 : ℕ) < A'}

structure Struct42 [Fintype Q] [DecidableEq Q] (L : Fin 3 → (NS3 → Q) → ℚ) (e b : ℝ) : Prop where
  sum : L 0 + L 1 + L 2 = fn91 Q
  even : ∀ z, ∃ n : ℤ, L 2 z = 2 * n
  small : ∑ z, |(L 1 z : ℝ)| ≤ e
  le_one : e ≤ 1
  one_le : 1 ≤ b
  first : ∑ z, |(L 0 z : ℝ)| ≤ b
  last : ∑ z, |(L 2 z : ℝ)| ≤ b

noncomputable def toLpEqGtSubOne (s : Struct63 g) : Plane := WithLp.toLp 2 fun i => -1 + (2 * (s i : ℝ) + 1) / g

noncomputable def toLpEqGt (e : Pred58 g) : Plane :=
  WithLp.toLp 2 fun i => if i = e.1 then -1 + 2 * (e.2.1 : ℝ) / g else -1 + (2 * (e.2.2 : ℝ) + 1) / g

abbrev Pred59 (m : ℕ) := Fin 2 → Fin (4 * m + 1)

noncomputable def toLpEqGtDivSub {m : ℕ} (p : Pred59 m) : Plane := WithLp.toLp 2 fun i => (p i : ℝ) / m - 2

def fn110 (m : ℕ) (a b : Bool) : Pred59 m := fun i => if ![a, b] i then Fin.last _ else 0

def target {m : ℕ} (α : Struct63 (2 * m)) (l : NS3) : Pred59 m := fun i =>
  ⟨if i = l.1 then (if l.2 then α i + 2 * m else α i) else α i + m, by have := (α i).2; split_ifs <;> omega⟩

def eqOne2 {m : ℕ} (e : LabelledNetwork (2 * m)) : Pred59 m := fun i =>
  ⟨if i = e.1 then (if e.2.1 then 3 * m else m) else e.2.2 + m, by have := e.2.2.2; split_ifs <;> omega⟩

def fn237 {a h : ℕ} (s : Struct63 (a * h)) : Struct63 a := fun i => (s i).divNat

def oneDivNatDef {a h : ℕ} (e : LabelledNetwork (a * h)) : LabelledNetwork a := (e.1, e.2.1, e.2.2.divNat)

def NeImpLe {m : ℕ} (d : Pred59 m → Pred59 m → ℝ) : Prop :=
  ∀ p q, (∀ a b, (p, q) ≠ (fn110 m a b, fn110 m (!a) (!b))) → d p q ≤ dist (toLpEqGtDivSub p) (toLpEqGtDivSub q)

def trueFalseAdd {m : ℕ} (d : Pred59 m → Pred59 m → ℝ) : ℝ :=
  d (fn110 m true true) (fn110 m false false) + d (fn110 m true false) (fn110 m false true)

end finAddFinFinOption

end CoreLib
