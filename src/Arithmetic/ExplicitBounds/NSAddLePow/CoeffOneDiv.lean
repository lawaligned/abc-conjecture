import Arithmetic.ExplicitBounds.NSAddLePow.PowMulAddFactorialPow

section

noncomputable section
namespace ExplicitBounds2.NS393.NSAddLePow
open Polynomial

section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]

def eqGtOneAddOne (n : ℕ) (g : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.1 + 1 = n then -g.coeff i else if i.1 = j.1 + 1 then 1 else 0

def addOneInv (n : ℕ) (g : R[X]) : R[X] := ((n + 1 : ℚ)⁻¹) • derivative g

def aevalEqGtAddOne (n k : ℕ) (g : R[X]) : R[X] :=
  (aeval (eqGtOneAddOne n (addOneInv n g)) (hasseDeriv k g)).charpoly

def fn111 : ℕ → R[X] → List R
  | 0, _ => []
  | n + 1, g => (List.range (n + 1)).map g.coeff ++ fn111 n (addOneInv n g) ++
      (List.range (n + 1)).flatMap fun k => fn111 n (aevalEqGtAddOne n k g)

def powAddSum {d : ℕ} (t : Fin d → R) : R[X] := X ^ d + ∑ i, C (t i) * X ^ (i : ℕ)

def addSubOne {d : ℕ} (t : Fin d → R) : List R :=
  fn111 d (powAddSum t) ++ fn111 d ((-1) ^ d * (powAddSum t).comp (1 - X))
end Symbols

def CommRingAlgebraCommRing : Prop := (∀ (R S : Type) [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (d : ℕ) (t : Fin d → R), addSubOne (φ ∘ t) = (addSubOne t).map φ) ∧
  ∀ d : ℕ, let 𝒮 := addSubOne (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
    𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, NSEq.Pred11 2 (addFactorialPow d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f

def FieldCharZeroIsAlgClosedAbsoluteValue : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (w : AbsoluteValue L ℝ) (G : L[X]) (n k : ℕ), G.natDegree ≤ n → G.eval 1 = 0 →
    (∀ b, (derivative G).eval b = 0 → 1 ≤ w (b - 1)) → w (G.coeff k) ≤
      4 ^ n * max 1 (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1) ∧
          (IsNonarchimedean w → w (G.coeff k) ≤ (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1))

def coeffOneDiv {L : Type} [Field L] (y : PowerSeries L) : L :=
  PowerSeries.coeff 1 y / PowerSeries.coeff 0 y

def CommRingIsDomainAlgebra : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] (n : ℕ)
  (a : Fin n → R) (h : R[X]), (aeval (eqGtOneAddOne n (∏ i, (X - C (a i)))) h).charpoly = ∏ i,
      (X - C (h.eval (a i)))

def FieldCharZeroIsAlgClosedPowerSeriesMonic : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ)
  (g : (PowerSeries L)[X]), g.Monic → g.natDegree = n →
    (∀ s ∈ fn111 n g, PowerSeries.coeff 0 s = 0 → s = 0) → ∃ a : Fin n → PowerSeries L, g = ∏ i,
      (X - C (a i)) ∧ (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧ ∀ i j,
          PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j

def FieldCharZeroIsAlgClosed2 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x =
      0 → x ≠ 0 →
  (∀ s ∈ fn111 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (coeffOneDiv s) ≤ 1) →
    w (coeffOneDiv x) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n ∧
    ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w q = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      (∀ s ∈ fn111 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
          w (coeffOneDiv s - ρ * e) < 1) →
      ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧
          w (coeffOneDiv x - ρ * e) < 1

def FieldCharZeroIsAlgClosed : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 →
  IsNonarchimedean w → w (d.factorial : L) = 1 →
  (∀ s ∈ fn111 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (coeffOneDiv s) ≤ 1) → w (coeffOneDiv x) ≤ 1

def FieldPolynomialImpCommRing : Prop := FieldPolynomialPowerSeries → CommRingIsDomainAlgebra → FieldCharZeroIsAlgClosedPowerSeriesMonic
def CommRingImpFieldChar : Prop := CommRingIsDomainAlgebra → FieldCharZeroIsAlgClosedPowerSeriesMonic → FieldCharZeroIsAlgClosedAbsoluteValue → FieldCharZeroIsAlgClosed2 ∧
    FieldCharZeroIsAlgClosed

end ExplicitBounds2.NS393.NSAddLePow
