import Arithmetic.ExplicitBounds.NSAddLePow.CoeffOneDiv

section

noncomputable section
namespace ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
open Polynomial NS393.NSAddLePow

section Defs
variable {L : Type} [Field L] [CharZero L]

def MemCoeffZero (w : AbsoluteValue L ℝ) (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ NSAddLePow.fn111 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (coeffOneDiv s) ≤ 1

def MemNeZero (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ)
    (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ NSAddLePow.fn111 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
      w (coeffOneDiv s - ρ * e) < 1

def PowerSeriesMonicImpNatDegreeEq (w : AbsoluteValue L ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → MemCoeffZero w n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → w (coeffOneDiv x) ≤ B

def PowerSeriesMonicImp (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → MemCoeffZero w n g →
    MemNeZero w q ρ n g → ∀ x, g.eval x = 0 → x ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧ w (coeffOneDiv x - ρ * e) < 1

end Defs

def FieldPowerSeriesEval : Prop := ∀ (L : Type) [Field L] (g : (PowerSeries L)[X]) (a y : PowerSeries L),
  g.eval (a + y) = 0 → PowerSeries.coeff 0 y ≠ 0 →
  (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) →
  (∑ k ∈ Finset.range (g.natDegree + 1),
    PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k = 0) ∧
        (∑ k ∈ Finset.range (g.natDegree + 1), (k : L) * (PowerSeries.coeff 0
            ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)) * coeffOneDiv y +
      ∑ k ∈ Finset.range (g.natDegree + 1),
        PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k * coeffOneDiv
            ((hasseDeriv k g).eval a) = 0

def FieldPowerSeriesMonic : Prop := ∀ (L : Type) [Field L] (P : (PowerSeries L)[X]) (y : PowerSeries L),
  P.Monic → (∀ k, PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0) → P.eval y = 0 → y ≠ 0 →
      PowerSeries.coeff 0 y ≠ 0

def FieldAbsoluteValueEval : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (g : L[X]) (x a : L),
  g.eval x = 0 → a ≠ x → (∀ b, (derivative g).eval b = 0 → w (x - a) ≤ w (x - b)) →
  (g.comp (C a + C (x - a) * X)).eval 1 = 0 ∧
    (derivative (g.comp (C a + C (x - a) * X))).eval 1 = (x - a) * (derivative g).eval x ∧
    (derivative g).eval x ≠ 0 ∧ (∀ b, (derivative (g.comp (C a + C (x - a) * X))).eval b = 0 → 1 ≤
        w (b - 1)) ∧
    ∀ k, (g.comp (C a + C (x - a) * X)).coeff k = (hasseDeriv k g).eval a * (x - a) ^ k

def FieldCharZeroIsAlgClosed4 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), g.Monic → g.natDegree = n + 1 →
  (∀ s ∈ NSAddLePow.fn111 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) → g.eval x = 0 →
  ∃ a : PowerSeries L, (a = 0 ∨ (addOneInv n g).eval a = 0) ∧
    (x - a = 0 ∨ PowerSeries.coeff 0 (x - a) ≠ 0) ∧
    w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x) ∧
    (∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x - b)) ∧
    (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) ∧
    (a ≠ 0 → ∀ k ≤ n, (aevalEqGtAddOne n k g).eval ((hasseDeriv k g).eval a) = 0)

def FieldCharZeroAbsoluteValueLeImp : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ)
  (m d : ℕ), m ≤ d → max 1 (w (m.factorial : L))⁻¹ ≤ max 1 (w (d.factorial : L))⁻¹

def FieldAbsoluteValueImp : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q N : ℕ) (c : ℕ → L)
  (e : ℕ → ℚ) (y : L), q.Prime → N < q → IsNonarchimedean w → y ≠ 0 → c N ≠ 0 →
      ∑ k ∈ Finset.range (N + 1), c k * y ^ k = 0 →
  (∀ k ≤ N, c k ≠ 0 → ¬ q ∣ (e k).den ∧ w (c k) = (q : ℝ) ^ (-(e k : ℝ))) →
  ∃ f : ℚ, ¬ q ∣ f.den ∧ w y = (q : ℝ) ^ (-(f : ℝ))

def FieldCharZeroAbsoluteValue : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (q N : ℕ)
    (ρ j : L) (z f3 : ℕ → L)
  (e : ℕ → ℚ) (f : ℚ), q.Prime → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      ¬ q ∣ f.den →
  ∑ i ∈ Finset.range (N + 1), z i = 0 → ∑ i ∈ Finset.range (N + 1), (i : L) * z i ≠ 0 →
  (∀ k ≤ N, w (z k) ≤ w (∑ i ∈ Finset.range (N + 1), (i : L) * z i)) →
  (∀ k ≤ N, z k ≠ 0 → ¬ q ∣ (e k).den ∧ w (z k) = (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧
    w (f3 k - ρ * (e k : L)) < 1) →
  (∑ i ∈ Finset.range (N + 1), (i : L) * z i) * j + ∑ i ∈ Finset.range (N + 1), z i * f3 i = 0 →
  w (j - ρ * (f : L)) < 1

def FieldCharZeroIsAlgClosed3 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (d n : ℕ), n + 1 ≤ d → PowerSeriesMonicImpNatDegreeEq w n ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n) →
    PowerSeriesMonicImpNatDegreeEq w (n + 1) ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ (n + 1))

def FieldCharZeroIsAlgClosedAbsoluteValueAdd : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (d n : ℕ), n + 1 ≤ d → IsNonarchimedean w → w (d.factorial : L) = 1 → PowerSeriesMonicImpNatDegreeEq w n 1 →
      PowerSeriesMonicImpNatDegreeEq w (n + 1) 1

def FieldCharZeroIsAlgClosedAbsoluteValuePrime : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (q n : ℕ) (ρ : L), q.Prime → n + 1 < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
    PowerSeriesMonicImp w q ρ n → PowerSeriesMonicImp w q ρ (n + 1)

def FieldCharImpCommRingImpFieldPower : Prop := FieldCharZeroIsAlgClosedPowerSeriesMonic → CommRingIsDomainAlgebra → FieldPowerSeriesMonic → FieldCharZeroIsAlgClosed4
def FieldCharImpFieldPower2 : Prop := FieldCharZeroIsAlgClosedAbsoluteValue → FieldPowerSeriesMonic → FieldPowerSeriesEval → FieldAbsoluteValueEval → FieldCharZeroIsAlgClosed4 →
    FieldCharZeroAbsoluteValueLeImp → FieldCharZeroIsAlgClosed3
def FieldCharImpFieldPowerImpFieldPower : Prop := FieldCharZeroIsAlgClosedAbsoluteValue → FieldPowerSeriesMonic → FieldPowerSeriesEval → FieldAbsoluteValueEval → FieldCharZeroIsAlgClosed4 →
    FieldCharZeroIsAlgClosedAbsoluteValueAdd
def FieldCharImpFieldPower : Prop :=
  FieldCharZeroIsAlgClosedAbsoluteValue → FieldPowerSeriesMonic → FieldPowerSeriesEval → FieldAbsoluteValueEval → FieldCharZeroIsAlgClosed4 → FieldAbsoluteValueImp → FieldCharZeroAbsoluteValue →
      FieldCharZeroIsAlgClosedAbsoluteValuePrime

section ImpFieldNumberImp
variable {L : Type} [Field L] [CharZero L]

private theorem powerSeries_zero (w : AbsoluteValue L ℝ) (B : ℝ) : PowerSeriesMonicImpNatDegreeEq w 0 B := by
  intro g hg hd _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

private theorem powerSeries_zero2 (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) :
    PowerSeriesMonicImp w q ρ 0 := by
  intro g hg hd _ _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

end ImpFieldNumberImp

theorem commRing2 (h₁ : FieldPowerSeriesEval) (h₂ : FieldPowerSeriesMonic) (h₃ : FieldAbsoluteValueEval)
    (h₄ : FieldCharImpCommRingImpFieldPower)
    (h₅ : FieldCharZeroAbsoluteValueLeImp) (h₆ : FieldAbsoluteValueImp) (h₇ : FieldCharZeroAbsoluteValue) (h₈ : FieldCharImpFieldPower2) (h₉ : FieldCharImpFieldPowerImpFieldPower)
    (h₁₀ : FieldCharImpFieldPower) :
    CommRingImpFieldChar := by
  intro hC hS hB
  have cp := h₄ hS hC h₂
  have bs := h₈ hB h₂ h₁ h₃ cp h₅
  have h6 := h₉ hB h₂ h₁ h₃ cp
  have cs := h₁₀ hB h₂ h₁ h₃ cp h₆ h₇
  refine ⟨?_, ?_⟩
  · intro L _ _ _ w d n g x hn hg h8 hx hx0 hsym
    have bound : ∀ m ≤ d, PowerSeriesMonicImpNatDegreeEq w m
        ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ m) := by
      intro m
      induction m with
      | zero => intro _; exact powerSeries_zero w _
      | succ m ih => intro hm; exact bs L w d m hm (ih (by omega))
    have h9 : ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ →
        w ρ ≤ 1 → ∀ m ≤ d, PowerSeriesMonicImp w q ρ m := by
      intro q ρ hq h10 hna hwq hρ m
      induction m with
      | zero => intro _; exact powerSeries_zero2 w q ρ
      | succ m ih => intro hm; exact cs L w q m ρ hq (by omega) hna hwq hρ (ih (by omega))
    refine ⟨bound n hn g hg h8 hsym x hx hx0, ?_⟩
    intro q ρ hq h10 hna hwq hρ hcong
    exact h9 q ρ hq h10 hna hwq hρ n hn g hg h8 hsym hcong x hx hx0
  · intro L _ _ _ w d n g x hn hg h8 hx hna hd hsym
    have struct2 : ∀ m ≤ d, PowerSeriesMonicImpNatDegreeEq w m 1 := by
      intro m
      induction m with
      | zero => intro _; exact powerSeries_zero w _
      | succ m ih => intro hm; exact h6 L w d m hm hna hd (ih (by omega))
    by_cases hx0 : x = 0
    · subst hx0; simp [coeffOneDiv]
    · exact struct2 n hn g hg h8 hsym x hx hx0

end ExplicitBounds2.NS393.ExistsFinImpMvPolynomialFin
