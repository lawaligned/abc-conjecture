import Arithmetic.Criterion
import Arithmetic.AbcStatement.Radical
import Arithmetic.CoreLib.JetTheory.NeZeroAndIsHomogeneousOfExistsFact
import Arithmetic.CoreLib.JetTheory.LogRadicalMulEq

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.NSFactPrimeField
open CoreLib CoreLib.JetTheory.Jet MvPolynomial NumberField
open CoreLib.JetTheory.NSCoprime (ex)

abbrev FinPowAddOneNamespace (r : ℕ) : Type := Fin 11 ⊕ Fin 3 ⊕ Fin 3 × Fin (r ^ 2 + 1)
namespace FinPowAddOneNamespace
variable {r : ℕ}
abbrev inlZeroAbbrev : FinPowAddOneNamespace r := .inl 0
abbrev inlOneAbbrev : FinPowAddOneNamespace r := .inl 1
abbrev inlAbbrevInlAbbrev : FinPowAddOneNamespace r := .inl 2
abbrev inlAbbrevFinPow : FinPowAddOneNamespace r := .inl 3
abbrev a : FinPowAddOneNamespace r := .inl 4
abbrev b : FinPowAddOneNamespace r := .inl 5
abbrev c : FinPowAddOneNamespace r := .inl 6
abbrev m : FinPowAddOneNamespace r := .inl 7
abbrev s : FinPowAddOneNamespace r := .inl 8
abbrev t : FinPowAddOneNamespace r := .inl 9
abbrev fn235 : FinPowAddOneNamespace r := .inl 10
abbrev q (i : Fin 3) : FinPowAddOneNamespace r := .inr (.inl i)
abbrev u (v : Fin 3) (j : Fin (r ^ 2 + 1)) : FinPowAddOneNamespace r := .inr (.inr (v, j))
end FinPowAddOneNamespace

def powerOf (r : ℕ) (v : Fin 3) : MvPolynomial (FinPowAddOneNamespace r) ℤ := ∏ j, X (FinPowAddOneNamespace.u v j) ^ ex r j
def mul2 (r : ℕ) : MvPolynomial (FinPowAddOneNamespace r) ℤ := ∏ v, ∏ j, X (FinPowAddOneNamespace.u v j) ^ (ex r j - 1)
def rel (r : ℕ) : Fin 7 → MvPolynomial (FinPowAddOneNamespace r) ℤ :=
  ![X FinPowAddOneNamespace.inlAbbrevInlAbbrev - powerOf r 0 * (powerOf r 2 * X (FinPowAddOneNamespace.q 1) + X FinPowAddOneNamespace.inlOneAbbrev ^ r * powerOf r 1 * X (FinPowAddOneNamespace.q 2)),
    X FinPowAddOneNamespace.inlAbbrevFinPow - powerOf r 1 * (powerOf r 2 * X (FinPowAddOneNamespace.q 0) - X FinPowAddOneNamespace.inlZeroAbbrev ^ r * powerOf r 0 * X (FinPowAddOneNamespace.q 2)),
    X FinPowAddOneNamespace.a - X FinPowAddOneNamespace.inlZeroAbbrev ^ r * X FinPowAddOneNamespace.inlAbbrevInlAbbrev,
    X FinPowAddOneNamespace.b - X FinPowAddOneNamespace.inlOneAbbrev ^ r * X FinPowAddOneNamespace.inlAbbrevFinPow,
    X FinPowAddOneNamespace.c - (X FinPowAddOneNamespace.a + X FinPowAddOneNamespace.b),
    X FinPowAddOneNamespace.m - (X FinPowAddOneNamespace.s * X FinPowAddOneNamespace.b + X FinPowAddOneNamespace.t * X FinPowAddOneNamespace.a),
    X FinPowAddOneNamespace.fn235 - mul2 r]
def field20 (r : ℕ) : ℕ → FinPowAddOneNamespace r
  | 0 => FinPowAddOneNamespace.fn235
  | _ + 1 => FinPowAddOneNamespace.c

def mulAddOne4 (m : ℕ) : ℕ := 8 * (m + 1) ^ 2
def RenamingGroup (d κ j : ℕ) : ℕ := (8 * d) ^ j * (κ + 1)
def absZeroEq26 (d s l m κ : ℕ) : ℕ → ℕ
  | 0 => mulAddOne4 m * (l - (2 * s + 1))
  | j + 1 => RenamingGroup d κ (j + 1)
def fn231 (d r s l m κ : ℕ) (τ : FinPowAddOneNamespace r → ℝ) : ℕ → ℝ
  | 0 => d * mulAddOne4 m * ((τ FinPowAddOneNamespace.inlAbbrevInlAbbrev + τ FinPowAddOneNamespace.inlAbbrevFinPow) * (l + s) + (τ FinPowAddOneNamespace.inlZeroAbbrev + τ FinPowAddOneNamespace.inlOneAbbrev) * (l + 2 * s * r))
  | j + 1 => d * κ * max (τ FinPowAddOneNamespace.a) (max (τ FinPowAddOneNamespace.b) (τ FinPowAddOneNamespace.c)) +
      ((d - 1) * τ FinPowAddOneNamespace.c + τ FinPowAddOneNamespace.m) * ∑ i ∈ Finset.range (j + 1), (RenamingGroup d κ (i + 1) : ℝ)
def mulPowMulAddOne (d r s l m κ : ℕ) : ℕ := 100 * d * r ^ 4 * (mulAddOne4 m * (l + s + 1) + RenamingGroup d κ (d + 1))

def FactPrimeFieldInfiniteCharP (s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      inclOf p _ K h ∈ spanAbsExistsMemExists p K m r l (8 * (m + 1) ^ 2 : ℕ) s δ

def nullEqFin (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ) (τ : FinPowAddOneNamespace r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (Alg K fun _ : FinPowAddOneNamespace r × Fin d => m + 1) :=
  null (κ := Fin 7 × Fin d) (φ := Unit) p K (m + 1) k
    (fun x => aeval (fun y => genPt p (fun _ : FinPowAddOneNamespace r × Fin d => m + 1) K (y, x.2)) (rel r x.1)) (fun x => τ x.1) γ
    fun j _ => (∏ i, inclOf p _ K (X (field20 r j, i))) ^ g j

def FactPrimeImpOne : Prop :=
  ∀ s l m κ d r k : ℕ, FactPrimeFieldInfiniteCharP s l m κ → 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → mulPowMulAddOne d r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ τ : FinPowAddOneNamespace r → ℝ, (∀ x, 0 ≤ τ x) → ∃ e e' : Fin d → ℕ,
      inclOf p _ (ModP.Fbar p) (∏ i, X (FinPowAddOneNamespace.c, i) ^ e i * X (FinPowAddOneNamespace.m, i) ^ e' i) ∈
        nullEqFin p (ModP.Fbar p) d r m k τ (fn231 d r s l m κ τ) (absZeroEq26 d s l m κ) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]
def logMaxOne (x : 𝓞 F) : ℝ := Real.log (max 1 (house (x : F)))
def oneAddLog4 (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

structure RelAevalRel (d r : ℕ) (δ h o : ℝ) (z : FinPowAddOneNamespace r → 𝓞 F) : Prop where
  rel : ∀ i, aeval z (rel r i) = 0
  ne : z FinPowAddOneNamespace.c ≠ 0 ∧ z FinPowAddOneNamespace.m ≠ 0
  all : ∀ x, logMaxOne (z x) ≤ 10 * d * h
  le24 : ∀ x ∈ ({FinPowAddOneNamespace.inlAbbrevInlAbbrev, FinPowAddOneNamespace.inlAbbrevFinPow, FinPowAddOneNamespace.a, FinPowAddOneNamespace.b, FinPowAddOneNamespace.c} : Set (FinPowAddOneNamespace r)), logMaxOne (z x) ≤ h + o
  unit : logMaxOne (z FinPowAddOneNamespace.inlZeroAbbrev) ≤ h / r + o ∧ logMaxOne (z FinPowAddOneNamespace.inlOneAbbrev) ≤ h / r + o
  small : logMaxOne (z FinPowAddOneNamespace.m) ≤ o
  field82 : d * (h - o) ≤ logPlus (Algebra.norm ℤ (z FinPowAddOneNamespace.c))
  lo : d * (logMaxOne (z FinPowAddOneNamespace.inlAbbrevInlAbbrev) + logMaxOne (z FinPowAddOneNamespace.inlAbbrevFinPow) + h * (δ - 6 / r) - o) ≤ logPlus (Algebra.norm ℤ (z FinPowAddOneNamespace.fn235))
  hi : logPlus (Algebra.norm ℤ (z FinPowAddOneNamespace.fn235)) ≤ 10 * d * h
end Field

def FieldNumberField (cF : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d r : ℕ), Module.finrank ℚ F = d → 2 ≤ r →
    ∀ (δ : ℝ) (x : F), 0 < δ → δ ≤ 1 → x ≠ 0 → x ≠ 1 → AbcStatement2.logarithmicRadical x ≤ (1 - δ) * AbcStatement2.ht x →
      cF d r * oneAddLog4 F ≤ AbcStatement2.ht x →
      ∃ (h : ℝ) (z : FinPowAddOneNamespace r → 𝓞 F), AbcStatement2.ht x ≤ h ∧ RelAevalRel d r (δ / 2 ^ (d + 2)) h (cF d r * oneAddLog4 F) z

def mulAddMulPowAdd (d t : ℕ) : ℕ := 22 * (t + 2) * 2 ^ (d + 2)
def eq24 (s d t : ℕ) : ℕ := 40 * (s + 1) * (t + 2) * 2 ^ (d + 2)
def mulAddMulMulAdd (cF : ℕ → ℕ → ℕ) (d t J₀ Q : ℕ) : ℕ := mulAddMulPowAdd d t * cF d (mulAddMulPowAdd d t) + J₀ + Q + 1

def ImpFieldNumberImp : Prop :=
  ∀ (cF : ℕ → ℕ → ℕ), FieldNumberField cF → FactPrimeImpOne → ∀ s m κ d t J₀ Q : ℕ, 1 ≤ d → FactPrimeFieldInfiniteCharP s (eq24 s d t) m κ →
    FieldCriterion d (FinPowAddOneNamespace (mulAddMulPowAdd d t)) (Fin 7) (m + 1) (d + 1) (mulPowMulAddOne d (mulAddMulPowAdd d t) s (eq24 s d t) m κ) J₀ Q →
    AbcStatement2.Pred7 d (1 / (t + 1)) (mulAddMulMulAdd cF d t J₀ Q)

end Arithmetic2.NSFactPrimeField
