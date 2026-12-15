module

public import Arithmetic.CoreLib.DefSumLogStruct

@[expose] public section

open Finset Filter Topology

namespace CoreLib

variable {V : Type} {X : V → Type}

abbrev Plane := EuclideanSpace ℝ (Fin 2)

structure Flat extends ImpZeroImp Plane where
  eqDist : ∀ p q, toImpZeroImp.d p q = dist p q

namespace Flat
variable (F : Flat)

instance : TopologicalSpace Flat := TopologicalSpace.induced (fun F => F.val) inferInstance

def Pred35 : Prop := ∀ (x : Struct33 Plane) (t : ℝ), 0 ≤ t → F.val { x with y := fun v => t • x.y v } = t * F.val x

noncomputable def halfPerimeter {V : Type} [Fintype V] (y : V → Plane) : ℝ :=
  (∫ θ in (0 : ℝ)..2 * Real.pi, ⨆ v, (y v 0 * Real.cos θ + y v 1 * Real.sin θ)) / 2

end Flat

def ExistsFlatStruct (O : MemSetImp) : Prop := ∃ F : Flat, F.Struct19 O

abbrev ExistsFlatMemEqDef : Prop := ExistsFlatStruct MemSetImp.memEqUniv

def Flat.ExistsAtTopExistsImpFin (F : Flat) (x : Struct33 Plane) (S : Finset ℕ) (s H c : ℝ) : Prop :=
  ∃ᶠ m : ℕ in atTop, ∃ (b : ℕ → ℕ) (y : ℕ → (∀ v, Fin m → x.X v) → ℚ),
    (∀ p ∈ S, Integral (y p) ∧ (∀ z, |(y p z : ℝ)| ≤ Real.exp (H * m)) ∧
      (∀ z, ∃ n : ℤ, powerOf m x.T z - y p z = p ^ b p * n) ∧ (y p ≠ 0 → F.val (defSumLogStruct (y p) x.y) ≤ s * m)) ∧
    ∀ z, |(powerOf m x.T z : ℝ)| * Real.exp (c * m) ≤ ∏ p ∈ S, (p : ℝ) ^ b p

structure SetFlatClosed where
  K : Set Flat
  closed : IsClosed K
  fn14 : ∀ G ∈ K, G.Pred35
  F : Flat
  mem : F ∈ K
  minimal : ∀ G ∈ K, G.Pred2 F.toImpZeroImp → G = F
  liouville : ∀ (L : List (Struct33 Plane)) (δ κ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) → 0 < δ → 0 < κ → ∃ C : ℝ,
    ∀ (x : Struct33 Plane) (N v s H : ℝ) (S : Finset ℕ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
      x.ExistsFinsetNe N → (∀ p ∈ S, p.Prime) →
      (∀ G ∈ K, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.ExistsAtTopExistsImpFin x S s H (C * N) → v - κ * N ≤ max s 0

end CoreLib
