import Arithmetic.ExplicitBounds.Curves.CoeffNeZero

noncomputable section
namespace ExplicitBounds2.Curves
open Polynomial

abbrev mvPolynomialFinDefEqGtCommRing (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K

def eqGtEqZeroEq (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (mvPolynomialFinDefEqGtCommRing K) :=
  fun j => WittVector.mk p fun i =>
    if i = 0 then MvPolynomial.X (j, 0) else if i = 1 then MvPolynomial.X (j, 1) else 0

def fn146 (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] mvPolynomialFinDefEqGtCommRing K :=
  MvPolynomial.rename fun j => (j, 0)

def oneDefEqZero (a : ℕ) : Fin 3 → ℕ := ![1, a, 1]

def eqZeroOneMulOne (a p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p)
    * oneDefEqZero a v.1

def fn53 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial (Fin 3) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom (MvPolynomial.X 1)

section
variable {K : Type} [Field K]

def aevalOneDefEqMap (Δ : Arithmetic2.D.mvPolynomialFinSection K) : K[X] := MvPolynomial.aeval ![(1 : K[X]),
    (Polynomial.X : K[X])] Δ

def aevalOne (G : (Arithmetic2.D.mvPolynomialFinSection K)[X]) : K[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom

def aevalOneDef (C0 : MvPolynomial (Fin 3) K) : K[X][X] :=
  MvPolynomial.aeval ![(1 : K[X][X]), (Polynomial.X : K[X][X]), Polynomial.C
    (Polynomial.X : K[X])] C0

def sumEqGtSumEq (a e : ℕ) (u : K[X][X]) : mvPolynomialFinDefEqGtCommRing K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : mvPolynomialFinDefEqGtCommRing K) *
    MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (e - j - a * i) *
    MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ j * MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i

def zeroPowMul (p : ℕ) : mvPolynomialFinDefEqGtCommRing K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (2, 1) -
    MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (0, 1)

def zeroPowMulOneSub (p a : ℕ) : mvPolynomialFinDefEqGtCommRing K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (1, 1) -
    (a : mvPolynomialFinDefEqGtCommRing K) * MvPolynomial.X (1, 0) ^ p * MvPolynomial.X (0, 1)

def sumEqMulAddAdd (p a N : ℕ) (q qs k1 : K[X][X]) : mvPolynomialFinDefEqGtCommRing K :=
  sumEqGtSumEq a (mulAddDef p a N) q +
    sumEqGtSumEq a (mulAddDef p a N - (a + 1) * p) qs * zeroPowMulOneSub p a +
    sumEqGtSumEq a (mulAddDef p a N - 2 * p) k1 * zeroPowMul p

end

def absZeroEq23 {B : Type} [CommRing B] (f3 : B → B) (g u : B) : ℕ → B
  | 0 => u
  | 1 => f3 u
  | j + 2 => g * f3 (absZeroEq23 f3 g u (j + 1)) -
      ((2 * j + 1 : ℕ) : B) * (f3 g * absZeroEq23 f3 g u (j + 1))

def powMulAddSumMem (p : ℕ) {K B : Type} [Field K] [CommRing B] [Algebra K B] (f3 : Derivation K B B)
    (g field7 u : B) : B :=
  g ^ (2 * p) * u + ∑ j ∈ Finset.Ico 1 p,
    (-field7) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j)
      * absZeroEq23 f3 g u j

def pderivOneFin (p : ℕ) (K : Type) [CommRing K] : Derivation K (mvPolynomialFinDefEqGtCommRing K) (mvPolynomialFinDefEqGtCommRing K) :=
  (MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) : Derivation K (mvPolynomialFinDefEqGtCommRing K)
    (mvPolynomialFinDefEqGtCommRing K)) -
    (MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) : mvPolynomialFinDefEqGtCommRing K) ^ (p - 1) •
      (MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) : Derivation K (mvPolynomialFinDefEqGtCommRing K)
        (mvPolynomialFinDefEqGtCommRing K))

structure MonicNatExistsLam (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ)
    (fn299 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) : Prop where
  monicNat : MonicNatDegree_eqNatDegree a N fn299
  existsLamMvPolynomial : ∃ (α β : K) (lam : Arithmetic2.D.mvPolynomialFinSection K),
    Struct31 a N (fn299.map (MvPolynomial.map field10)) α β lam
  evalZeroOne : MvPolynomial.eval ![0, 1] (Arithmetic2.D.eq52 (fn299.map
    (MvPolynomial.map field10))
    (derivative (fn299.map (MvPolynomial.map field10)))) ≠ 0
  isWeightedHomogeneous : C0.IsWeightedHomogeneous (oneDefEqZero a) (p * (a * N))
  eval₂MapEqGt2 : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (eqGtEqZeroEq p K)
      (fn53 fn299)).coeff 1 =
    ∑ j, fn146 K (MvPolynomial.pderiv j
        (MvPolynomial.map field10 (fn53 fn299)) ^ p) * MvPolynomial.X (j, 1) +
      fn146 K C0
  pderivEq : ∀ j, MvPolynomial.pderiv j C0 =
    MvPolynomial.pderiv j (MvPolynomial.map field10 (fn53 fn299)) ^ p *
      MvPolynomial.X j ^ (p - 1) - MvPolynomial.map field10 (fn53 fn299) ^ (p - 1) *
        MvPolynomial.pderiv j (MvPolynomial.map field10 (fn53 fn299))

def FactPrimeFieldIsAlgClosedCharP : Prop := ∀ (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
  (a N : ℕ) (fn299 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K)
  (b : K[X][X]), MonicNatExistsLam p K a N fn299 C0 → 12 * a * N ^ 2 < p →
  One_leOneLe p a N (aevalOne (fn299.map (MvPolynomial.map field10))) b (aevalOneDef C0)
    (aevalOneDefEqMap (Arithmetic2.D.eq52 (fn299.map (MvPolynomial.map field10))
      (derivative (fn299.map (MvPolynomial.map field10))))) →
  ∀ q qs k1 R R' : K[X][X],
    Pred52 p (aevalOne (fn299.map (MvPolynomial.map field10))) b
      (aevalOneDef C0)
      (aevalOneDefEqMap (Arithmetic2.D.eq52 (fn299.map (MvPolynomial.map field10))
        (derivative (fn299.map (MvPolynomial.map field10))))) q qs k1 R R' →
    CoeffNeMulSub p a N (addMulSub p N : ℤ) R R' →
    CoeffNeZero a (mulAddDef p a N : ℕ) q →
    CoeffNeZero a ((mulAddDef p a N : ℤ) - (a + 1) * p) qs →
    CoeffNeZero a ((mulAddDef p a N : ℤ) - 2 * p) k1 →
    (sumEqMulAddAdd p a N q qs k1).IsWeightedHomogeneous (eqZeroOneMulOne a p)
      (mulAddDef p a N) ∧
    fn146 K (MvPolynomial.rename ![(0 : Fin 3), 2]
        (Arithmetic2.D.eq52 (fn299.map (MvPolynomial.map field10))
          (derivative (fn299.map (MvPolynomial.map field10))))) ^ p *
        sumEqMulAddAdd p a N q qs k1 ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (mulAddDef p a N + addMulSub p N),
        fn146 K (fn53 (fn299.map (MvPolynomial.map field10))),
        (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (eqGtEqZeroEq p K)
          (fn53 fn299)).coeff 1} ∧
    ∀ ξ : Fin 3 × Fin 2 → K,
      MvPolynomial.eval ξ (fn146 K (fn53 (fn299.map
        (MvPolynomial.map field10)))) = 0 →
      MvPolynomial.eval ξ ((MvPolynomial.eval₂ (WittVector.map MvPolynomial.C)
        (eqGtEqZeroEq p K) (fn53 fn299)).coeff 1) = 0 →
      ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (Arithmetic2.D.eq52 (fn299.map
        (MvPolynomial.map field10))
        (derivative (fn299.map (MvPolynomial.map field10)))) ≠ 0 →
      evalDefEq R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        evalDefEq R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
          (MvPolynomial.eval ξ (zeroPowMul p) / ξ (0, 0) ^ (2 * p)) ≠ 0 →
      MvPolynomial.eval ξ (sumEqMulAddAdd p a N q qs k1) ≠ 0

end ExplicitBounds2.Curves
