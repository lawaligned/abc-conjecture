module

public import Arithmetic.CoreLib.LeSumTensorProdAllEqEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {B Z W V Z' W' V' A M P : Type} {X X' : V → Type}

@[reducible] def fn206 (X : V → Type) (Y : A → Type) : V ⊕ A → Type
  | .inl v => X v
  | .inr a => Y a

instance (X : V → Type) (Y : A → Type) [∀ v, Fintype (X v)] [∀ a, Fintype (Y a)] : ∀ p, Fintype (fn206 X Y p)
  | .inl v => inferInstanceAs (Fintype (X v))
  | .inr a => inferInstanceAs (Fintype (Y a))

abbrev fn2 (B Z W V : Type) (X : V → Type) : Type := (B → Z) → (B → W) → (∀ v, X v) → ℚ

namespace fn2

def defTensorProdEq (B : Type) (T : (∀ v, X v) → ℚ) : fn2 B Unit Unit V X := fun _ _ => T

def tensorProd (S : fn2 B Z W V X) (T : fn2 B Z' W' V X') : fn2 B (Z × Z') (W × W') V fun v => X v × X' v := fun z w =>
  CoreLib.tensorProd (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

def powerOf (n : ℕ) (T : fn2 B Z W V X) : fn2 B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x =>
  ∏ i, T (fun b => z b i) (fun b => w b i) fun v => x v i

def push (h : V → V') (T : fn2 B Z W V X) : fn2 B Z W V' fun _ => ∀ v, X v :=
  fun z w => CoreLib.push h (T z w)

def ExistsImpEq [Fintype V] [DecidableEq V] [∀ v, Fintype (X' v)] (S : fn2 B Z W V X) (T : fn2 B Z W V X') : Prop :=
  ∃ L : ∀ v, X v → X' v → ℚ, ∀ z w x, S z w x = fn15 L (T z w) x

def Pred28 [Fintype B] [DecidableEq B] [Fintype Z] (S : fn2 B Z' W' V X) (T : fn2 B Z W V X) : Prop :=
  ∃ (f : B → Z → Z') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ), ∀ z' w' x, S z' w' x = open Classical in
    ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
      (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

def fn39 [Fintype B] [DecidableEq B] [Fintype Z] (T : fn2 B Z W V X) (u : B → Z → W) (θ : B → Z → ℚ)
    (x : ∀ v, X v) : ℚ :=
  ∑ z : B → Z, (∏ b, θ b (z b)) * T z (fun b => u b (z b)) x

def sumImpSum [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] (T : fn2 B Z W V X) (node : A → B)
    (x : ∀ p, fn206 X (fun _ : A => Z × W) p) : ℚ :=
  open Classical in
  ∑ z : B → Z, ∑ w : B → W,
    if ∀ a, x (.inr a) = (z (node a), w (node a)) then T z w fun v => x (.inl v) else 0

def neImpEq (b : B) (A : Type) : fn2 B Bool Unit A fun _ => Bool := fun z _ x =>
  open Classical in if (∀ b', b' ≠ b → z b' = false) ∧ ∀ a, x a = z b then 1 else 0

def memAndInr (T : fn2 B Z W V X) (node : A → B) (arg65 : B → Finset M) :
    fn2 B (Z × M) W (V ⊕ A) (fn206 X fun _ => M) :=
  fun z w x => open Classical in
    if (∀ b, (z b).2 ∈ arg65 b) ∧ ∀ a, x (.inr a) = (z (node a)).2 then
      T (fun b => (z b).1) w fun v => x (.inl v) else 0

end fn2

def sumIsLeftImp {P₀ J : Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype J] (y : V → P₀ ⊕ J)
    (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) (x : ∀ v, X v) : ℚ :=
  open Classical in
  ∑ x' : ∀ v, X v, if ∀ v, (y v).isLeft → x' v = x v then (∏ j, φ j x') * S x' else 0

def EqInrImp {P₀ J : Type} (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) : Prop :=
  ∀ j x x', (∀ v, y v = .inr j → x v = x' v) → φ j x = φ j x'

structure ImpFintypeDecidableEq (P B : Type) [Fintype B] [DecidableEq B] (G : ℝ) where
  val : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)],
    fn2 B Z W V X → (V → P) → ℝ
  zero : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (y : V → P),
    val (0 : fn2 B Z W V X) y = 0
  res : ∀ {Z W V : Type} {X X' : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
    {S : fn2 B Z W V X} {T : fn2 B Z W V X'} (y : V → P), S.ExistsImpEq T → S ≠ 0 → val S y ≤ val T y
  step : ∀ {Z W Z' W' V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V]
    [DecidableEq V] [∀ v, Fintype (X v)]
    {S : fn2 B Z' W' V X} {T : fn2 B Z W V X} (y : V → P), S.Pred28 T → S ≠ 0 → val S y ≤ val T y
  mul : ∀ {Z W Z' W' V : Type} {X X' : V → Type} [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V]
    [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
    {S : fn2 B Z W V X} {T : fn2 B Z' W' V X'} (y : V → P), S ≠ 0 → T ≠ 0 →
    val (S.tensorProd T) y = val S y + val T y
  push : ∀ {Z W V V' : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X v)]
    (h : V → V') {T : fn2 B Z W V X} (y : V' → P), T ≠ 0 → val (T.push h) y = val T (y ∘ h)
  impFintypeDecidableEqFintypeImp : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P), (∀ u v, y u = y v) → val (fn2.defTensorProdEq B T) y = 0
  add : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)]
    {S T : fn2 B Z W V X} (y : V → P), S ≠ 0 → T ≠ 0 → S + T ≠ 0 →
    Real.exp (val (S + T) y / G) ≤ Real.exp (val S y / G) + Real.exp (val T y / G)

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G : ℝ}

namespace ImpFintypeDecidableEq
variable (ψ : ImpFintypeDecidableEq P B G)

def I (b : B) (pos : A → P) : ℝ := ψ.val (fn2.neImpEq b A) pos / Real.log 2

def ImpFintypeDecidableEqFintypeImp {P₀ Q : Type} (F : ImpZeroImp Q) (ι : P₀ → Q) (e : P₀ → P) : Prop :=
  ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P₀),
    ψ.val (fn2.defTensorProdEq B T) (e ∘ y) = F.val (defSumLogStruct T (ι ∘ y))

def pullback {P' : Type} (f : P' → P) : ImpFintypeDecidableEq P' B G where
  val T y := ψ.val T (f ∘ y)
  zero _ := ψ.zero _
  res _ := ψ.res _
  step _ := ψ.step _
  mul _ := ψ.mul _
  push h _ _ := ψ.push h _
  impFintypeDecidableEqFintypeImp T _ h := ψ.impFintypeDecidableEqFintypeImp T _ fun u v => congrArg f (h u v)
  add _ := ψ.add _

end ImpFintypeDecidableEq

def FintypeImpFinsetImpMemAnd {Q : Type} (F : ImpZeroImp Q) (T : fn2 B Z W V X) (y : V → Q) (node : A → B) (pos : A → Q) (s : ℝ)
    (r : B → ℝ) : Prop :=
  ∀ (M : Type) [Fintype M] (arg65 : B → Finset M) (u : B → Z × M → W) (θ : B → Z × M → ℚ),
    (T.memAndInr node arg65).fn39 u θ ≠ 0 →
    F.val (defSumLogStruct ((T.memAndInr node arg65).fn39 u θ) (Sum.elim y pos)) ≤ s + ∑ b, r b * Real.log (arg65 b).card

end CoreLib.Networks
