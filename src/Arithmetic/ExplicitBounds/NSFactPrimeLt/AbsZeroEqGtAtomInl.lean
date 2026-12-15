import Arithmetic.ExplicitBounds.NSAux.PointBounds

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSFactPrimeLt
open Arithmetic2 Arithmetic2.ConstantTuple
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.JetTheory (Term finrankSubFinrank)

class Pred13 where
  sz : ℕ → ℕ
  le24 : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
  fn167 : ℕ → ℕ → ℕ → ℕ
  leMulSection : ∀ d n M, fn167 d n M ≤ mulSectionVariable d n M

variable [Pred13]

abbrev ImpFinImpFinMul (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (Pred13.sz k)) × (Fin s → Fin (k * k * Pred13.sz k + 1)) × (Fin s → φ → Fin (k + 1)) ×
      (Fin s → φ → Bool)

def cardFin (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := Pred13.fn167 (Fintype.card ι) n
    (NSAux11.divEqZeroDef k s)
def castLESucc_le_succSection {ι : Type} [Fintype ι] {n s k : ℕ} (g : ι → Fin (cardFin ι n s k + 1))
    (m : ι) : Fin (NSAux11.cardFin ι n s k + 1) :=
  (g m).castLE (Nat.succ_le_succ (Pred13.leMulSection _ _ _))

section eqStructEq
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

structure LePosZero : Prop where
  le : s ≤ k
  pos : 0 < NSAux11.eqZeroOneMul k s
  count : NSAux11.powDivMul k s s / Pred13.sz k < (NSAux11.eqZeroOneMul k s / 2) ^ Fintype.card (VarT
      (NSAux11.absInrInl ι κ φ n s))
  theta : 3 ≤ NSAux11.eqZeroOneMul k s * Pred13.sz k
  fn167 : cardFin ι n s k < Pred13.sz k
  log : (k + 1 : ℝ) * Real.log ((NSAux11.fn259 (Fintype.card ι) n k s + 2) *
      (k + 1)) + 2 ≤ NSAux11.oneDivMul2 k / k * Pred13.sz k
  fn129 : (k + 2) ^ s * ((1 + (cardFin ι n s k + 1) ^ Fintype.card ι) + 4) ≤ Pred13.sz k

variable {ι κ φ s k}
def maxOneGe (x : ImpFinImpFinMul ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) /
    (Pred13.sz k : ℝ≥0)
def fn96 (x : ImpFinImpFinMul ι φ s k) : NSAux11.Struct16 ι κ φ s → ℝ≥0
  | .inl l => maxOneGe x l
  | .inr (.inr (.inr (.inl (_, l)))) => maxOneGe x l
  | _ => 1
def oneDivVariable (x : ImpFinImpFinMul ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (Pred13.sz k : ℝ)

variable (κ)
open Classical in
def foldrSupAtomInrEqGt (i : Fin s) : Term (Constraint (NSAux11.Struct16 ι κ φ s) (NSAux11.PointBounds ι s
    (NSAux11.cardFin ι n s k))) :=
  .foldrSupDef (.atom (.t (.inr (.inr (i,
      fun _ => 0))) (NSAux11.filterEqGtAbsInr κ i) (2 * NSAux11.eqZeroOneMul k s)))
    ((Finset.univ : Finset (ι → Fin (cardFin ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, castLESucc_le_succSection g))) (NSAux11.filterEqGtAbsInr κ i) (2 * NSAux11.eqZeroOneMul
          k s)))

open Classical in
def memFilterEqZero (x : ImpFinImpFinMul ι φ s k) (i : Fin s) : NSAux11.Struct16 ι κ φ s → ℝ≥0 := fun l =>
    if l ∈ NSAux11.filterEqGtAbsInr κ i then fn96 x l else 0

open Classical in
def eqInrInl (x : ImpFinImpFinMul ι φ s k) (i : Fin s) (Pre : Term (Constraint (NSAux11.Struct16 ι κ φ s)
    (NSAux11.PointBounds ι s
    (NSAux11.cardFin ι n s k)))) :
    Rule (NSAux11.Struct16 ι κ φ s) (NSAux11.PointBounds ι s (NSAux11.cardFin ι n s k)) where
  z := .inr (.inl i)
  T := NSAux11.filterEqGtAbsInr κ i
  θ := NSAux11.eqZeroOneMul k s
  ω := memFilterEqZero κ x i
  γ := NSAux11.eqZeroMulAdd k s (i + 1) (oneDivVariable x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := NSAux11.def5 k s (i + 1) (x.2.2.1 i f), P :=
        Pre ⊓ foldrSupAtomInrEqGt κ n i ⊓ NSAux11.atomInlFilterEq κ n }

def absZeroEqGtAtomInl (x : ImpFinImpFinMul ι φ s k) : ℕ → Term (Constraint (NSAux11.Struct16 ι κ φ s)
    (NSAux11.PointBounds ι s (NSAux11.cardFin ι n s k)))
  | 0 => NSAux11.atomInlFilterEq κ n
  | j + 1 => if h : j < s then absZeroEqGtAtomInl x j ⊓ (eqInrInl κ n x ⟨j, h⟩ (absZeroEqGtAtomInl x j)).K (.inl
      ()) else absZeroEqGtAtomInl x j

def eqInrAbsZeroInl (x : ImpFinImpFinMul ι φ s k) (i : Fin s) : Term (Constraint (NSAux11.Struct16 ι κ φ s)
    (NSAux11.PointBounds ι s
    (NSAux11.cardFin ι n s k))) :=
  (eqInrInl κ n x i (absZeroEqGtAtomInl κ n x i)).K (.inl ())

variable (ι φ s k)
open Classical in
def eqStructEq (x : ImpFinImpFinMul ι φ s k) : Problem where
  ι := NSAux11.Struct16 ι κ φ s
  V := NSAux11.PointBounds ι s (NSAux11.cardFin ι n s k)
  fin := inferInstance
  dec := NSAux11.decidableEqStructInst ι κ φ s
  k := Pred13.sz k
  n := n
  dep := NSAux11.absInrInl ι κ φ n s
  τ := fn96 x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => eqInrInl κ n x i (absZeroEqGtAtomInl κ n x i)
end eqStructEq

end ExplicitBounds2.NSFactPrimeLt
