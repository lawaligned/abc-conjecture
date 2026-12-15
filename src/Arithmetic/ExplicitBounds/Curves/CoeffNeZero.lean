import Arithmetic.ExplicitBounds.Curves.DefFieldFact

noncomputable section
namespace ExplicitBounds2.Curves
open Polynomial

section
variable {K : Type} [Field K]

def CoeffNeZero (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop :=
  ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n

def sumEqGtMonomialDerivative (u : K[X][X]) : K[X][X] := u.sum fun i c => monomial i (derivative c)

def sub_mul_mul_sub (G u : K[X][X]) : K[X][X] := derivative G * sumEqGtMonomialDerivative u - sumEqGtMonomialDerivative G * derivative u

abbrev powSubOneStructureOneLe (p : ℕ) : K[X][X] := C (X ^ (p - 1))

structure One_leOneLe (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  one_le : 1 ≤ a
  two_le : 2 ≤ N
  monic : G.Monic
  natDegree_eq : G.natDegree = N
  coeffNeMul : CoeffNeZero a (a * N) G
  irreducible : Irreducible G
  eqNormDerivative : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  natDegreeEqMul : Δ.natDegree = a * N * (N - 1)
  coeffNeMulSub : CoeffNeZero a (a * (N - 1) * (N - 1)) b
  dvdSubMul : G ∣ C Δ - b * derivative G
  coeffNeMul2 : CoeffNeZero a (p * a * N) c
  derivativeEqDerivative : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  sumEqEqSumEq : sumEqGtMonomialDerivative c = sumEqGtMonomialDerivative G ^ p * powSubOneStructureOneLe p - G ^ (p - 1) * sumEqGtMonomialDerivative G
  dvdImp : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ →
    h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * sumEqGtMonomialDerivative G)) →
    h.natDegree + 2 * N < a * N * (N - 1)

def Pred52 (p : ℕ) (G b c : K[X][X]) (Δ : K[X]) (q qs k1 R R' : K[X][X]) : Prop :=
  G ∣ C (Δ ^ p) * q - b ^ p * c * qs - R ∧ G ∣ C (Δ ^ p) * k1 - b ^ p * sumEqGtMonomialDerivative G ^ p * qs - R'

def CoeffNeMulSub (p a N : ℕ) (k : ℤ) (R R' : K[X][X]) : Prop :=
  CoeffNeZero a ((p * (a * N * (N - 1)) : ℕ) - k) R ∧
    CoeffNeZero a ((p * (a * N * (N - 1)) : ℕ) - k - 2 * p) R'

def evalDefEq (u : K[X][X]) (t0 s0 : K) : K := (u.eval (C s0)).eval t0

end

def addMulSub (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)

def mulAddDef (p a N : ℕ) : ℕ := p * (a * N + 2)

def FieldCoeffNeImp : Prop := ∀ (K : Type) [Field K] (a : ℕ),
  (∀ (n m : ℤ) (u v : K[X][X]), CoeffNeZero a n u → CoeffNeZero a m v → CoeffNeZero a (n + m) (u * v)) ∧
  (∀ (n : ℤ) (u v : K[X][X]), CoeffNeZero a n u → CoeffNeZero a n v →
    CoeffNeZero a n (u + v) ∧ CoeffNeZero a n (u - v)) ∧
  (∀ (n m : ℤ) (u : K[X][X]), n ≤ m → CoeffNeZero a n u → CoeffNeZero a m u) ∧
  (∀ (n : ℤ) (u : K[X][X]), CoeffNeZero a n u → CoeffNeZero a (n - 1) (sumEqGtMonomialDerivative u)) ∧
  (∀ (n : ℤ) (u : K[X][X]), CoeffNeZero a n u → CoeffNeZero a (n - a) (derivative u)) ∧
  (∀ (N : ℕ) (n : ℤ) (G u : K[X][X]), G.Monic → G.natDegree = N → CoeffNeZero a (a * N) G →
    CoeffNeZero a n u → CoeffNeZero a n (u %ₘ G) ∧ CoeffNeZero a (n - a * N) (u /ₘ G)) ∧
  (∀ (n : ℤ) (h : K[X]) (u : K[X][X]), h ≠ 0 →
    (CoeffNeZero a (n + h.natDegree) (C h * u) ↔ CoeffNeZero a n u)) ∧
  (∀ (j : ℕ) (e : ℕ), CoeffNeZero a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]))

def FieldEqMul : Prop := ∀ (K : Type) [Field K] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
  G₁.Monic → G₂.Monic → G.natDegree = N → CoeffNeZero a (a * N : ℕ) G →
  CoeffNeZero a (a * G₁.natDegree : ℕ) G₁ ∧ CoeffNeZero a (a * G₂.natDegree : ℕ) G₂

def FieldIsAlgClosedFact : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
  (a N : ℕ) (G b c : K[X][X]) (Δ : K[X]), One_leOneLe p a N G b c Δ → 12 * a * N ^ 2 < p →
  p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)})
      (AdjoinRoot.mk G (sumEqGtMonomialDerivative G ^ p)))))

end ExplicitBounds2.Curves
