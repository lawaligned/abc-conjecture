module

public import Arithmetic.CoreLib.Networks.Network
public import Arithmetic.CoreLib.Networks.CMFieldProperties
public import Arithmetic.CoreLib.Networks.MoveFintypeImp

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks

open Classical in
def existsMemZeroFilter (x : VarPath BitIdx) : Finset ℝ :=
  if h : ∃ E, MemZeroLt x E then h.choose.filter fun e => ∀ E, MemZeroLt x E → e ∈ E else ∅

open Classical in
def eqOptionEqRecCMFieldProperties (I : Finset BitIdx) (j : ℕ) (x : VarPath BitIdx) (E : Finset ℝ) : LabelledNetwork (CMFieldProperties I j) where
  L := Option E
  X := Option.rec (CMFieldProperties I j) fun _ => Struct36 I j
  arg35 := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ e : E, z (some e) = ω.fn225 (x e) then 1 else 0
  d o := o.elim 0 fun e => !₂[e * logRatio j, 0]
  wt _ _ := 0
  field7 := -logRatioDivMul x I j

def eqOptionExistsMemAbbrev (I : Finset BitIdx) (j : ℕ) (x : VarPath BitIdx) : LabelledNetwork (CMFieldProperties I j) := eqOptionEqRecCMFieldProperties I j x (existsMemZeroFilter x)

abbrev hyperfilterDefFinsetBit : Ultrafilter ℕ := hyperfilter ℕ

def FinsetBitIdxFintype (F : Flat) (r : FintypeImpTagNamespace (VarPath BitIdx) (VarPath BitIdx)) : Prop :=
  ∀ (I : Finset BitIdx) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (VarPath BitIdx)) (a : ι → Tag (VarPath BitIdx))
    (m : Matrix κ ι ℚ), (∀ k, field45 I (b k).c) → (∀ i, field45 I (a i).c) →
    Tendsto (fun j => (eqGt20 1 (fun k => (eqOptionExistsMemAbbrev I j (b k).c).up (-(b k).h))
      (fun i => (eqOptionExistsMemAbbrev I j (a i).c).up (a i).h) m).ex F 1) hyperfilterDefFinsetBit (𝓝 (r.N b a m))

open Classical in
def eqOptionFin {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) : LabelledNetwork (∀ i, Fin (n i)) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  arg35 := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim 0 fun i => !₂[ξ i * logRatio j, 0]
  wt _ _ := 0
  field7 := -(logRatio j / 2 * ∑ i, ξ i * Real.log (n i))

open Classical in
def eqBoolFin {A : Type} [Fintype A] (c : LabelledNetwork A) (n : ℕ) (δ h : ℝ) : LabelledNetwork A where
  L := Bool ⊕ Fin n × c.L
  X := Sum.rec (fun b => Bool.rec (Fin (n + 1)) (Fin (n + 1) → A) b) fun p => c.X p.2
  arg35 := Sum.rec (fun b => Bool.rec inferInstance inferInstance b) fun _ => inferInstance
  T ω z :=
    let i : Fin (n + 1) := z (.inl false)
    let top : Fin (n + 1) → A := z (.inl true)
    if top i = ω then ∏ p : Fin n, c.T (top (i.succAbove p)) fun l => z (.inr (p, l)) else 0
  d := Sum.elim (fun b => if b then !₂[0, h] else 0) fun p => c.d p.2 - !₂[0, δ]
  wt := Sum.rec (fun _ _ => 0) fun p => c.wt p.2
  field7 := n * c.field7

def eqEqBoolRescaleBy (F : Flat) (I : Finset BitIdx) (x : VarPath BitIdx) (b ε : ℝ) (Ξ j : ℕ) : LabelledNetwork (CMFieldProperties I j) :=
  let τ := eqBoolFin ((eqOptionExistsMemAbbrev I j x).rescaleBy (Ξ * (1 + ε))) ⌊Real.exp (Ξ ^ 2 * field41 I x ^ 2 / 2 - Ξ * b) / Ξ⌋₊ 1 ε
  τ.up (-τ.mul2 F)

structure OneGeZero (F : Flat) (I : Finset BitIdx) (x : VarPath BitIdx) : Prop where
  one : ∀ y ≥ (0 : ℝ), Tendsto (fun j => (paired 1 (LabelledNetwork.eqEq8 _) (eqOptionExistsMemAbbrev I j (aux48 x y))).ex F 1) hyperfilterDefFinsetBit
    (𝓝 (Real.exp (y ^ 2 * field41 I x ^ 2 / 2)))
  two : ∀ y ≥ (0 : ℝ), ∀ β, Tendsto (fun j => (eqGt20 1 (fun _ : Unit => LabelledNetwork.eqEq8 _)
      (fun o : Bool => if o then (eqOptionExistsMemAbbrev I j (aux48 x y)).up β else LabelledNetwork.eqEq8 _) fun _ _ => 1).ex F 1) hyperfilterDefFinsetBit
    (𝓝 (integralExpMax (y * field41 I x) β 0))

def fn213 {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) : Ultrafilter (D × S) :=
  𝒟.bind fun m => 𝒱.map (Prod.mk m)

theorem filter_iff_filter {D S : Type} {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S} {p : D × S → Prop} :
    (∀ᶠ z in (fn213 𝒟 𝒱 : Filter (D × S)), p z) ↔ ∀ᶠ m in (𝒟 : Filter D), ∀ᶠ σ in (𝒱 : Filter S), p (m, σ) :=
  Iff.rfl

end CoreLib.Networks
