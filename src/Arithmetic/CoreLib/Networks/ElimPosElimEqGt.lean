module

public import Arithmetic.CoreLib.Networks.FintypeDecidableEqFintypeDecidableEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

structure Imp5 (D : FintypeDecidableEqFintypeDecidableEqFintype B) (Z W : Type) : Type 1 where
  fn297 : Type
  field97 : Type
  Dc : D.J → Type
  [arg64 : Fintype fn297]
  [arg10 : DecidableEq fn297]
  [arg37 : Nonempty fn297]
  [arg61 : Fintype field97]
  [arg13 : DecidableEq field97]
  [arg80 : Nonempty field97]
  [arg52 : ∀ j, Fintype (Dc j)]
  [arg32 : ∀ j, Nonempty (Dc j)]
  u : B → fn297 → Z → W
  θ : B → fn297 → Z → ℚ
  η : ∀ j, fn297 → Dc j → field97 → ℚ

attribute [instance] Imp5.arg64 Imp5.arg10 Imp5.arg37 Imp5.arg61 Imp5.arg13 Imp5.arg80 Imp5.arg52
  Imp5.arg32

namespace Imp5
variable {D : FintypeDecidableEqFintypeDecidableEqFintype B} (t : Imp5 D Z W)

def aux32 (b : B) : ℝ := Real.log (Fintype.card t.fn297) * mul6 (D.absEqNodePos b) +
  Real.log (Fintype.card t.field97) * ∑ j with D.nodeDefEq j = b, D.fn115 j

@[reducible] def eqGtEqGtDef : D.A ⊕ D.J ⊕ D.J → Type := fn206 (fun _ => t.fn297) (fn206 t.Dc fun _ => t.field97)

def impEqNoneSum (T : fn2 B Z W V X) (x : ∀ p, fn206 X t.eqGtEqGtDef p) : ℚ :=
  ∑ l : B → t.fn297, if ∀ a, D.impOption a = none → x (.inr (.inl a)) = l (D.node a) then
    (∏ j, t.η j (l (D.nodeDefEq j)) (x (.inr (.inr (.inl j)))) (x (.inr (.inr (.inr j))))) *
      T.fn39 (fun b => t.u b (l b)) (fun b => t.θ b (l b)) fun v => x (.inl v) else 0

def fn227 (i : D.C) : ℝ := Real.log (Fintype.card t.fn297) * D.sumEqDef i +
  ∑ j with D.imp5 j = i, D.fn115 j * (Real.log (Fintype.card t.field97) - Real.log (Fintype.card (t.Dc j)))

end Imp5

def FintypeDecidableEqFintypeDecidableEqFintype.elimPosElimEqGt (D : FintypeDecidableEqFintypeDecidableEqFintype B) (y : V → Plane) : V ⊕ D.A ⊕ D.J ⊕ D.J → Plane :=
  Sum.elim y (Sum.elim D.pos (Sum.elim (fun j => D.pos (D.fn267 j)) D.fn200))

end CoreLib.Networks
