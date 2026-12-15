module

public import Arithmetic.CoreLib.Counting.ZModDefExistsFin

@[expose] public section

open Finset

namespace CoreLib.Counting
noncomputable section

abbrev fn292 := ℕ →₀ ℤ
abbrev GroupRing := AddMonoidAlgebra ℤ fn292

def mono (i : ℕ) (p : SignType × ℤ) : GroupRing := AddMonoidAlgebra.single (Finsupp.single i p.2) (p.1 : ℤ)
def fn200 (e : fn292) : GroupRing := AddMonoidAlgebra.single e 1

def fn149 (e : fn292) : ℤ := e.sum fun _ a => a
def fn115 (e : fn292) : ℕ := e.sum fun _ a => a.natAbs

def nrm (D : ℕ) (w : GroupRing) : ℝ := w.coeff.sum fun e a => |(a : ℝ)| * 2 ^ ((fn115 e : ℝ) / D)

def SupportedBetween (lo hi : ℕ) (w : GroupRing) : Prop := ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, lo ≤ j ∧ j < hi

open Classical in
def sumEqGtMulPow (P : fn292 → Prop) (w : GroupRing) : ℚ := w.coeff.sum fun e a => if P e then a * (2 : ℚ) ^ (-fn149 e) else 0
def ev (w : GroupRing) : ℚ := sumEqGtMulPow (fun _ => True) w

def LtZeroLt (H : ℕ → ℕ) (i : ℕ) (e : fn292) : Prop :=
  ∀ j < i, 0 < ∑ k ∈ range (j + 1), e k ∧ ∑ k ∈ range (j + 1), e k ≤ H j
def aux25 (H : ℕ → ℕ) (i : ℕ) (w : GroupRing) : ℚ := sumEqGtMulPow (LtZeroLt H i) w

def ExistsAbsSub (ε a b : ℚ) : Prop := ∃ z : ℤ, |a - b - z| ≤ ε

def ImpAddSingle (i : ℕ) (g' g : GroupRing) : Prop :=
  ∀ P : fn292 → Prop, (∀ e h, P (e + Finsupp.single i h) ↔ P e) → ∀ L, sumEqGtMulPow P (L * g') = sumEqGtMulPow P (L * g)

def ExistsEqPow (k : ℤ) (q : ℚ) : Prop := ∃ z : ℤ, q = 2 ^ k * z

structure AbbrevTriEq where
  e : ℕ
  b : ℕ
  ζ : ℕ
  m : ℕ

abbrev Tri := Option Bool

open Classical in
structure Struct6 (D i : ℕ) (p : AbbrevTriEq) (I : Prop) (g : Tri → GroupRing) : Prop where
  f670928 : ∀ s, SupportedBetween i (i + 1) (g s)
  sum : ∑ s, ev (g s) = if I then 1 else 0
  small : |ev (g (some false))| ≤ 1 / 2 ^ p.e
  pole : ExistsEqPow (-p.b) (ev (g (some false)))
  div : ExistsEqPow p.ζ (ev (g (some true)))
  norm : ∀ s, nrm D (g s) ≤ 2 ^ p.m

structure Frame where
  H : ℕ → ℕ
  D : ℕ
  s : ℕ
  Δ : ℕ
  zeroLt10 : 0 < D

def Frame.Flat (Struct60 : Frame) (i i' h : ℕ) : Prop :=
  1 ≤ i ∧ Struct60.H (i - 1) ≤ h ∧ ∀ j, i ≤ j → j < i' → Struct60.H j = h
lemma Frame.Flat.aux36 {Struct60 : Frame} {i i' h j j' : ℕ} (H : Struct60.Flat i i' h) (h1 : i ≤ j) (h2 : j ≤ i') (h3 : j' ≤ i') :
    Struct60.Flat j j' h := by
  obtain ⟨a, b, c⟩ := H
  refine ⟨by omega, ?_, fun k p q => c k (by omega) (by omega)⟩
  rcases h1.eq_or_lt with rfl | l
  exacts [b, (c _ (by omega) (by omega)).le]

def AbbrevTriEq.Struct11 (p : AbbrevTriEq) (h u σ : ℕ) : Prop := h + 2 * u ≤ p.e * σ ∧ h + p.b * u ≤ p.ζ * σ

def ExistsFintypeImp2 {X Y : Type} (n : ℝ) (T : X → Y → GroupRing) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (A : M → X → GroupRing) (B : M → Y → GroupRing), (Fintype.card M : ℝ) ≤ n ∧
    ∀ x y, T x y = ∑ m, A m x * B m y

end
end CoreLib.Counting
