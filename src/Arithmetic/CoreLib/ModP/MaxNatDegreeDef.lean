module

public import Arithmetic.CoreLib.ConvexityImports

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP

section FactPrimeNeZero31
variable {k : Type} [Field k] {ι : Type}
def maxNatDegreeDef (f g : k[X]) : ℕ := max f.natDegree g.natDegree
def elimEqGtSubMul (l : OnePoint k) (f g : k[X]) : k[X] := l.elim f fun v => g - C v * f
def elimSubNatDegree (b : OnePoint k) (D : ℕ) (q : k[X]) : ℕ := b.elim (D - q.natDegree) fun v => rootMultiplicity v q
open Classical in
def mulAdd_sub_one (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℤ :=
  if elimEqGtSubMul l f g = 0 then a else min (a : ℤ) (2 * elimSubNatDegree b (maxNatDegreeDef f g) (elimEqGtSubMul l f g) - a)
def mul5 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℤ :=
  ∑ v ∈ N, mulAdd_sub_one (a v) (b v) (l v) f g - 2 * maxNatDegreeDef f g
def defOnePointEq (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : ℤ := mul5 a N id id f g
open Classical in
def div2 (x y : k) : OnePoint k := if x = 0 then OnePoint.infty else ((y / x : k) : OnePoint k)
def elimDivCoeff (f g : k[X]) (s : OnePoint k) : OnePoint k :=
  s.elim (div2 (f.coeff (maxNatDegreeDef f g)) (g.coeff (maxNatDegreeDef f g))) fun v => div2 (f.eval v) (g.eval v)
def IsCoprimeAndIsCoprime (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : Prop :=
  IsCoprime f g ∧ ∀ f' g', IsCoprime f' g' → defOnePointEq a N f' g' ≤ defOnePointEq a N f g
end FactPrimeNeZero31

section Split
variable {k : Type} [Field k] {ι : Type}
def NatDegreeLeAndNatDegreeLe (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop :=
  x.natDegree ≤ D ∧ y.natDegree ≤ D ∧ ∀ v ∈ N, elimEqGtSubMul (l v) x y = 0 ∨ 2 * n v ≤ elimSubNatDegree (b v) D (elimEqGtSubMul (l v) x y)
def prodMemElim (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] :=
  ∏ v ∈ N, (b v).elim 1 fun c => (X - C c) ^ (2 * n v)
end Split
def wt (p : ℕ) (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) : ℕ := 2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊
def zeroFinsetZMod (p : ℕ) : Finset (OnePoint (ZMod p)) :=
  ({0, 2, 3} : Finset (ZMod p)).map ⟨(↑), OnePoint.coe_injective⟩
end CoreLib.ModP
