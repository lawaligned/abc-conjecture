module

public import Arithmetic.CoreLib.Networks.EqGtSSupPushEq
public import Arithmetic.CoreLib.Networks.HalfPerimeterEqMulRange
public import Arithmetic.CoreLib.Networks.ZeroImpSubUnitImp

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks
open Flat (halfPerimeter)

structure Network : Type 1 where
  V : Type
  X : V → Type
  [arg8 : Fintype V]
  [arg11 : DecidableEq V]
  [arg35 : ∀ v, Fintype (X v)]
  T : (∀ v, X v) → ℚ
  y : V → Plane
  wt : ∀ v, X v → ℝ
  field7 : ℝ

attribute [instance] Network.arg8 Network.arg11 Network.arg35

def zeroSubOne (p : Plane) : Plane := !₂[p 0, -p 1]

namespace Network
def fn243 (F : Flat) (a : Network) : ℝ := (eqGtG_nonneg F.toImpZeroImp a.y).sSupAbsExistsImpZero a.T a.wt + a.field7
open Classical in
def ex (F : Flat) (G : ℝ) (a : Network) : ℝ := if a.T = 0 then 0 else Real.exp (a.fn243 F / G)
def fn149 (a : Network) (x : ∀ v, a.X v) : ℝ := ∑ v, a.wt v (x v) + a.field7

def up (a : Network) (c : ℝ) : Network := { a with field7 := a.field7 + c }
def eqDefEqField (a : Network) (T : (∀ v, a.X v) → ℚ) : Network := { a with T := T }
def eqFieldEq (a : Network) (y : a.V → Plane) (wt : ∀ v, a.X v → ℝ) (field7 : ℝ) : Network := { a with y := y, wt := wt, field7 := field7 }
def rescaleBy (a : Network) (t : ℝ) : Network := a.eqFieldEq (fun v => t • a.y v) (fun v x => t * a.wt v x) (t * a.field7)
def shift (a : Network) (c : Plane) : Network := a.eqFieldEq (fun v => a.y v + c) a.wt a.field7
def aux27 (a : Network) : Network := a.eqFieldEq (fun v => zeroSubOne (a.y v)) a.wt a.field7

def mul (a b : Network) : Network where
  V := a.V ⊕ b.V
  X := Sum.rec a.X b.X
  arg35 := Sum.rec a.arg35 b.arg35
  T z := a.T (fun v => z (.inl v)) * b.T fun v => z (.inr v)
  y := Sum.elim a.y b.y
  wt := Sum.rec a.wt b.wt
  field7 := a.field7 + b.field7

open Classical in
def twistBy {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] (y : V → Plane) : Network where
  V := V
  X _ := M
  T z := if ∀ u v, z u = z v then 1 else 0
  y := y
  wt _ _ := 0
  field7 := 0

open Classical in
def eq60 (a : Network) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V) (c : a.X v₀ → M) (q : Q → Plane) :
    Network where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  arg35 := Sum.rec a.arg35 fun _ => inferInstance
  T z := if ∀ p, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  field7 := a.field7

open Classical in
def impEqNoneSum {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    [∀ i l, Fintype (X i l)] (i : ι) (T : (∀ l, X i l) → ℚ) (z : ∀ p : Σ i, L i, Option (X p.1 p.2)) : ℚ :=
  if ∀ j l, j ≠ i → z ⟨j, l⟩ = none then ∑ x, if ∀ l, z ⟨i, l⟩ = some (x l) then T x else 0 else 0

open Classical in
def eqRecEq (a : Network) {M : Type} [Fintype M] (v₀ : a.V) (c : a.X v₀ → M) (Y : M → Network) : Network where
  V := a.V ⊕ Σ m, (Y m).V
  X := Sum.rec a.X fun p => Option ((Y p.1).X p.2)
  arg35 := Sum.rec a.arg35 fun _ => inferInstance
  T z := a.T (fun v => z (.inl v)) *
    impEqNoneSum (X := fun m => (Y m).X) (c (z (.inl v₀))) (Y _).T fun p => z (.inr p)
  y := Sum.elim a.y fun p => (Y p.1).y p.2
  wt := Sum.rec (fun v x => a.wt v x + if h : v = v₀ then (Y (c (h ▸ x))).field7 else 0)
    fun p o => o.elim 0 ((Y p.1).wt p.2)
  field7 := a.field7

open Classical in
def eqGtAddEqZero (a : Network) (v₀ : a.V) (g : a.X v₀ → ℝ) : Network :=
  a.eqFieldEq a.y (fun v x => a.wt v x + if h : v = v₀ then g (h ▸ x) else 0) a.field7
end Network

structure FintypePlaceImp (𝕜 : Type) {V V' : Type} (X : V → Type) (X' : V' → Type) (y : V → Plane) (y' : V' → Plane) : Type 1 where
  Z : Type
  [eqZModInvFun : Fintype Z]
  place : Z → Plane
  p : V → Z
  p' : V' → Z
  hp : ∀ v, y v = place (p v)
  hp' : ∀ v, y' v = place (p' v)
  A : Z → (∀ v, X v) → (∀ v, X' v) → 𝕜
  loc : ∀ z x₁ x₂ x₁' x₂', (∀ v, p v = z → x₁ v = x₂ v) → (∀ v, p' v = z → x₁' v = x₂' v) → A z x₁ x₁' = A z x₂ x₂'

attribute [instance] FintypePlaceImp.eqZModInvFun

def Network.Pred28 (a b : Network) : Prop :=
  ∃ S : FintypePlaceImp ℚ a.X b.X a.y b.y, (∀ x, a.T x = ∑ x', (∏ z, S.A z x x') * b.T x') ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.fn149 x ≤ b.fn149 x'

def Network.Eq16 : Network → Network → Prop := Relation.ReflTransGen Network.Pred28

def Network.sum3 (a b : Network) : Prop :=
  ∃ (S : FintypePlaceImp (Polynomial ℚ) a.X b.X a.y b.y) (e : ℕ),
    (∀ x, ∀ i ≤ e, (∑ x', (∏ z, S.A z x x') * Polynomial.C (b.T x')).coeff i = if i = e then a.T x else 0) ∧
    ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → a.fn149 x ≤ b.fn149 x'

structure LabelledNetwork (A : Type) : Type 1 where
  L : Type
  X : L → Type
  [arg66 : Fintype L]
  [arg59 : DecidableEq L]
  [arg35 : ∀ l, Fintype (X l)]
  T : A → (∀ l, X l) → ℚ
  d : L → Plane
  wt : ∀ l, X l → ℝ
  field7 : ℝ

attribute [instance] LabelledNetwork.arg66 LabelledNetwork.arg59 LabelledNetwork.arg35

namespace LabelledNetwork
variable {A B : Type}
def field23 (e : LabelledNetwork A) : ℝ := ⨆ l, ‖e.d l‖
def fn149 (e : LabelledNetwork A) (x : ∀ l, e.X l) : ℝ := ∑ l, e.wt l (x l) + e.field7
def up (e : LabelledNetwork A) (c : ℝ) : LabelledNetwork A := { e with field7 := e.field7 + c }
def rescaleBy (e : LabelledNetwork A) (t : ℝ) : LabelledNetwork A :=
  { e with d := fun l => t • e.d l, wt := fun l x => t * e.wt l x, field7 := t * e.field7 }
def aux27 (e : LabelledNetwork A) : LabelledNetwork A := { e with d := fun l => zeroSubOne (e.d l) }
def pullback (e : LabelledNetwork A) (f : B → A) : LabelledNetwork B := { e with T := fun b => e.T (f b) }

open Classical in
def eqEq8 (A : Type) [Fintype A] : LabelledNetwork A where
  L := Unit
  X _ := A
  T ω z := if z () = ω then 1 else 0
  d _ := 0
  wt _ _ := 0
  field7 := 0

def mul (e : LabelledNetwork A) (e' : LabelledNetwork B) : LabelledNetwork (A × B) where
  L := e.L ⊕ e'.L
  X := Sum.rec e.X e'.X
  arg35 := Sum.rec e.arg35 e'.arg35
  T ω z := e.T ω.1 (fun l => z (.inl l)) * e'.T ω.2 fun l => z (.inr l)
  d := Sum.elim e.d e'.d
  wt := Sum.rec e.wt e'.wt
  field7 := e.field7 + e'.field7

open Classical in
def piProd {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, LabelledNetwork (A p)) : LabelledNetwork (∀ p, A p) where
  L := Σ p, (e p).L
  X l := (e l.1).X l.2
  T ω z := ∏ p, (e p).T (ω p) fun l => z ⟨p, l⟩
  d l := (e l.1).d l.2
  wt l := (e l.1).wt l.2
  field7 := ∑ p, (e p).field7

open Classical in
def fn170 {ι : Type} [Fintype ι] (a : ι → LabelledNetwork A) : LabelledNetwork (ι × A) where
  L := Option (Σ i, (a i).L)
  X := Option.rec ι fun p => Option ((a p.1).X p.2)
  arg35 := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω.1 then Network.impEqNoneSum (X := fun i => (a i).X) ω.1 ((a ω.1).T ω.2) fun p => z (some p) else 0
  d := fun o => o.elim 0 fun p => (a p.1).d p.2
  wt := Option.rec (fun i => (a i).field7) fun p o => o.elim 0 ((a p.1).wt p.2)
  field7 := 0

def Pred28 (e e' : LabelledNetwork A) : Prop :=
  (∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) ∧ ∃ S : FintypePlaceImp ℚ e.X e'.X e.d e'.d, (∀ ω x, e.T ω x = ∑ x', (∏ z, S.A z x x') * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → e.fn149 x ≤ e'.fn149 x'

def Eq16 : LabelledNetwork A → LabelledNetwork A → Prop := Relation.ReflTransGen Pred28
def Eqv (e e' : LabelledNetwork A) : Prop := e.Eq16 e' ∧ e'.Eq16 e
def EqvEqEqLabelledNetwork [Fintype A] (e : LabelledNetwork A) : Prop := e.Eqv (eqEq8 A)
end LabelledNetwork

def eqEqEq {A B : Type} [Fintype A] [Fintype B] (s : ℝ) (t : LabelledNetwork B) (u : LabelledNetwork A) (k : B → A → ℚ) : Network where
  V := t.L ⊕ u.L
  X := Sum.rec t.X u.X
  arg35 := Sum.rec t.arg35 u.arg35
  T z := ∑ β, ∑ α, k β α * t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)
  y := Sum.elim (fun l => t.d l + !₂[0, s]) u.d
  wt := Sum.rec t.wt u.wt
  field7 := t.field7 + u.field7

open Classical in
def paired {A : Type} [Fintype A] (s : ℝ) (t u : LabelledNetwork A) : Network :=
  (eqEqEq s t u fun β α => if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A)))

open Classical in
def eqGt20 {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) (b : κ → LabelledNetwork A) (a : ι → LabelledNetwork A)
    (m : Matrix κ ι ℚ) : Network :=
  (eqEqEq s (LabelledNetwork.fn170 b) (LabelledNetwork.fn170 a) fun β α => if β.2 = α.2 then m β.1 α.1 else 0).up
    (-(s * Real.log (Fintype.card A)))

def LabelledNetwork.mul2 (F : Flat) {A : Type} [Fintype A] (τ : LabelledNetwork A) : ℝ := (paired 0 τ (LabelledNetwork.eqEq8 A)).fn243 F

def FintypeImpTag5 (F : Flat) {S C R : Type} (𝒰 : Filter S) {A : S → Type} [∀ σ, Fintype (A σ)] (s : ℝ)
    (u : C → ∀ σ, LabelledNetwork (A σ)) (t : R → ∀ σ, LabelledNetwork (A σ)) (r : FintypeImpTagNamespace C R) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    Tendsto (fun σ => (eqGt20 s (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m).ex F s) 𝒰 (𝓝 (r.N b a m))

def TendstoEqGt {S C : Type} (𝒰 : Filter S) {A : S → Type} (u : C → ∀ σ, LabelledNetwork (A σ)) : Prop :=
  ∀ c, Tendsto (fun σ => (u c σ).field23) 𝒰 (𝓝 0)

end CoreLib.Networks
