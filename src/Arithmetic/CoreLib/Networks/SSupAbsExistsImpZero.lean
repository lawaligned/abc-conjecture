module

public import Arithmetic.CoreLib.ExistsZeroLt.NonemptySetFlatImports

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def LeSumEqGt (A : ∀ v, X v → Y v → Polynomial ℤ) (e : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  LeSumProd (fun v a b => (A v a b).map (Int.castRingHom ℚ)) e S T

structure ImpFintypeImp (V : Type) [Fintype V] [DecidableEq V] where
  val : ∀ {X : V → Type} [∀ v, Fintype (X v)], ((∀ v, X v) → ℚ) → ℝ
  G : ℝ
  g : Finset V → ℝ
  g_nonneg : ∀ S, 0 ≤ g S
  le8 : ∀ S, g S ≤ G
  mono : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ},
    ExistsImpEqGtDef S T → S ≠ 0 → val S ≤ val T
  impFintypeImp : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ},
    S ≠ 0 → T ≠ 0 → val (tensorProd S T) ≤ val S + val T
  pow : ∀ {X : V → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (n : ℕ), T ≠ 0 → val (powerOf n T) = n * val T
  sum_le : ∀ {X : V → Type} {ι : Type} [∀ v, Fintype (X v)] [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ},
    (∀ i, T i ≠ 0 → val (T i) ≤ s) → ∑ i, T i ≠ 0 → val (∑ i, T i) ≤ s + G * Real.log (Fintype.card ι)
  eq54 : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ}, LeSumEqGt A e S T → S ≠ 0 → val S ≤ val T
  unit : ∀ {X : V → Type} {M : Type} [∀ v, Fintype (X v)] [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S : Finset V),
    T ≠ 0 → val (tensorProd T (allEq (A := M) S)) = val T + g S * Real.log (Fintype.card M)

def eq7 {Λ : V → Type} (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ)
    (z : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v l, #{i | c v (z v i) = l} = τ v l then powerOf n T z else 0

def sumMulNamespace {Λ : V → Type} [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) (τ : ∀ v, Λ v → ℕ) : ℝ := ∑ v, ∑ l, β v l * τ v l

namespace ImpFintypeImp
variable (φ : ImpFintypeImp V)

def sSupAbsExistsImpZero (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) : ℝ :=
  sSup {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ eq7 (fun _ a => a) T n τ ≠ 0 ∧
    r = (φ.val (eq7 (fun _ a => a) T n τ) + sumMulNamespace wt τ) / n}

end ImpFintypeImp
end CoreLib.Networks
