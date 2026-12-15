module

public import Arithmetic.CoreLib.ConvexityImports

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

def AntiAntitoneStep.unit2 {L : Type*} [ValLattice L] {f : ℝ → L} (h : AntiAntitoneStep f) : RFiltration L := RFiltration.ofData f h
@[simp] theorem AntiAntitoneStep.step_eq_step13 {L : Type*} [ValLattice L] {f : ℝ → L} (h : AntiAntitoneStep f) (a : ℝ) : h.unit2.step a = f a := rfl

namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

open Classical in
def boxProd {J : Type} [Fintype J] (A : J → M.Sub Unit) : M.Sub J :=
  ⨅ j, (A j).pullback fun (_ : Unit) i => if i = j then 1 else 0
def IntegralIn (z : M.F) (R : ℕ) : Prop :=
  (∀ a, z.step a = z.step (⌈a⌉ : ℤ)) ∧ z.step (-R) = ⊤ ∧ z.step (R + 1) = ⊥
def fn54 (R : ℕ) (z : M.F) : M.F := (z.aux11 R).aux26 1 0 one_pos

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
def linFactor (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : A[X] := C (g i 0) * X + C (g i 1)
def linFactorZeroPow (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : Matrix (Fin e) (Fin e) A := fun i j =>
  (linFactor g 0 ^ (j : ℕ) * linFactor g 1 ^ (e - 1 - j)).coeff i
def binaryMonomials (p : A × A) (e : ℕ) : Matrix Unit (Fin e) A := fun _ i => p.1 ^ (i : ℕ) * p.2 ^ (e - 1 - i)
def mulMatrix (q : A[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) A := fun r i => (q * X ^ (i : ℕ)).coeff r
def eqAddOne (α β : A) (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) A := fun i j =>
  (if (i : ℕ) = j + 1 then α else 0) + if (i : ℕ) = j then β else 0
def trunc (A : Type) [CommRing A] (q e : ℕ) : Matrix (Fin q) (Fin e) A := fun i j => if (i : ℕ) = j then 1 else 0
def coordOf (A : Type) [CommRing A] (e i : ℕ) : Matrix Unit (Fin e) A := fun _ j => if (j : ℕ) = i then 1 else 0
end Ring
def subZeroOne (g : Matrix (Fin 2) (Fin 2) K) : K × K := (-g 0 1, g 0 0)
def ptMatrix (s : OnePoint K) : Matrix (Fin 2) (Fin 2) K := s.elim !![0, 1; -1, 0] fun a => !![1, -a; 0, 1]
def pointOf (s : OnePoint K) : K × K := s.elim (1, 0) fun a => (a, 1)

def truncMulInv (g : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin e) K := trunc K q e * (linFactorZeroPow g e)⁻¹

structure Struct34 (K : Type) [Field K] where
  q : ℕ
  q_pos : 0 < q
  φ : K ≃+* K
  eqPow : ∀ x, φ x = x ^ q
  poly : ∀ s, (X - C s) ^ q = X ^ q - C (φ s)
namespace Struct34
def one_one (K : Type) [Field K] : Struct34 K := ⟨1, one_pos, RingEquiv.refl K, by simp, by simp⟩
def frobIter (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] : Struct34 K :=
  ⟨p, (Fact.out : p.Prime).pos, frobeniusEquiv K p, fun _ => rfl, fun s => by
    rw [sub_pow_char, ← C_pow]; rfl⟩
variable (Λ : Struct34 K)
def Q (f : ℕ) : ℝ≥0 := (Λ.q ^ f : ℕ)
def up (f : ℕ) : OnePoint K → OnePoint K := OnePoint.map Λ.φ^[f]
def fn21 (f : ℕ) : OnePoint K → OnePoint K := OnePoint.map Λ.φ.symm^[f]
theorem zero_lt26 (f : ℕ) : 0 < Λ.Q f := by
  unfold Q; exact_mod_cast pow_pos Λ.q_pos f
@[simp] theorem oneOne_eq_one (f : ℕ) : (one_one K).Q f = 1 := by simp [Q, one_one]
end Struct34

end ProjLine
end CoreLib
