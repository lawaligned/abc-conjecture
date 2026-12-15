import Arithmetic.ExplicitBounds.NSEq.AlgEqGt

open scoped BigOperators
noncomputable section
namespace ExplicitBounds2.NSEq
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

def absOneNone {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1

def FactPrimeFieldWittPtImp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι κ φ : Type) (n k k' : ℕ)
    (r : WittPt p κ (AlgEqGt K n ι)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (v a g h t w ℓ : AlgEqGt K n ι) (u : φ → AlgEqGt K n ι)
    (𝒳 : Submodule K (AlgEqGt K n ι)), 2 * k + 2 ≤ k' → 1 ≤ k →
    v - (1 + a * g) ∈ Arithmetic2.relSpan p K n k r * wtLE p _ K 1 k → a ∈ wtLE p _ K 1 1 →
    g ∈ wtLE p _ K 1 k → t ∈ wtLE p _ K 1 1 → w ∈ wtLE p _ K 1 1 → h ∈ wtLE p _ K 1 k →
    ℓ ∈ wtLE p _ K 1 1 → ℓ ∈ wtLE p _ K τ (γ 2) → 𝒳 ≤ wtLE p _ K 1 k → 𝒳 ≤ wtLE p _ K τ (γ 1) →
    (∀ f, ∀ X ∈ 𝒳, ∃ B ∈ wtLE p _ K 1 k, X - u f * B ∈ wtLE p _ K 1 k ∧
      X - u f * B ∈ wtLE p _ K τ (γ 0) ∧
      g * (X - u f * B) ∈ Arithmetic2.relSpan p K n k r * wtLE p _ K 1 k) →
    g * h ∈ (𝒳 ⊔ Arithmetic2.relSpan p K n k r) * wtLE p _ K 1 k → ℓ - (t * h + v * w) ∈
        Arithmetic2.relSpan p K n k r →
    ℓ ∈ Arithmetic2.null p K n k' r τ γ (absOneNone v u) 3

def FactPrimeField8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] (n : ℕ),
    0 < n →
    (∀ F : MvPolynomial ι ℤ, inclOf p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) F) =
      (aeval (genPt p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1)) ∧
    (∀ (κ : Type) (r : WittPt p κ (AlgEqGt K n ι)) (k : ℕ) (i : κ), 1 ≤ k →
      (r i).coeff 0 ^ p ^ (n - 1) ∈ Arithmetic2.relSpan p K n k r) ∧
    (∀ (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ), 0 ≤ t₀ → (∀ l ∈ F.vars, τ l ≤ t₀) →
      inclOf p (fun _ : ι => n) K F ∈ wtLE p _ K τ (t₀ * F.totalDegree)) ∧
    ∀ (F : MvPolynomial ι K) (z : ι → ℤ),
      ev K _ (intPt p K z) (inclOf p (fun _ : ι => n) K F) = eval (fun l => (z l : K)) F

def NeZeroImpZeroLe : Prop := ∀ (d : ℤ) (E : ℕ) (X : ℝ), d ≠ 0 → 0 ≤ X →
  ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ Arithmetic2.logPlus (1 + a * d ^ E) ∧
    Arithmetic2.logPlus (1 + a * d ^ E) ≤ X + E * Arithmetic2.logPlus d + 2 ∧ Arithmetic2.logPlus a ≤ X + 1

def FintypeMvPolynomialImpTotalDegreeLe : Prop :=
  ∀ (ι : Type) [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) (k : ℕ) (A B : ℝ),
    F.totalDegree ≤ k → 0 ≤ A → 0 ≤ B → (∀ a, Arithmetic2.logPlus (F.coeff a) ≤ A) → (∀ l, Arithmetic2.logPlus (z l) ≤ B) →
      Arithmetic2.logPlus (eval z F) ≤ A + k * B + k * Fintype.card ι

abbrev ImpDivDegreeEqAbbrev (σ : Type) (κ : ℕ) : Type := {a : σ →₀ ℕ // a.degree = κ}

abbrev FinImpDivAbbrev (α β σ : Type) (κ : ℕ) : Type :=
  (α ⊕ β) ⊕ (Fin 3 ⊕ ImpDivDegreeEqAbbrev σ κ ⊕ ImpDivDegreeEqAbbrev σ κ × ImpDivDegreeEqAbbrev σ κ ⊕
    ImpDivDegreeEqAbbrev σ κ × ImpDivDegreeEqAbbrev σ κ)

abbrev FinDefAddOne (β σ : Type) (κ : ℕ) : Type :=
  β ⊕ (Fin 2 ⊕ ImpDivDegreeEqAbbrev σ κ × ImpDivDegreeEqAbbrev σ κ)

def addOneMulAddOne (k κ E k' m C a : ℕ) : ℕ :=
  (C + 1) * (k + 1) ^ 2 * (k * k' + κ * k + E * (k ^ 2 + 2) + k + 4) + 4 * m +
    2 * (k' + E + κ + 1) + a + 2

def sumMem {ι : Type} (k : ℕ) (F : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ a ∈ F.support, monomial (a.mapDomain some + Finsupp.single none (k - a.degree)) (F.coeff a)

def FintypeImpLogHeight₁ : Prop :=
  ∀ (ι : Type) [Fintype ι] (t : ι → ℚ) (B : ℝ), (∀ l, Height.logHeight₁ (t l) ≤ B) → 0 ≤ B →
    ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ Arithmetic2.logPlus N ≤ Fintype.card ι * B ∧
      (∀ l, Arithmetic2.logPlus (x l) ≤ Fintype.card ι * B) ∧
      ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N

def FintypeClsPrimes : Prop :=
  ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 →
    (∀ f, a f ≠ 0 ∧ d f ≠ 0) → (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
    ∃ u A B lam mu : φ → ℤ,
      (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧ lam f * B f * d f + mu f * u f = 1 ∧
        Arithmetic2.logPlus (u f) ≤ Arithmetic2.logPlus (a f) ∧ Arithmetic2.logPlus (A f) ≤ Arithmetic2.logPlus (a f) ∧ Arithmetic2.logPlus (B f) ≤ Arithmetic2.logPlus b ∧
            Arithmetic2.logPlus (lam f) ≤ Arithmetic2.logPlus (a f) ∧
        Arithmetic2.logPlus (mu f) ≤ Arithmetic2.logPlus b + Arithmetic2.logPlus (d f) + 1) ∧
      Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
      ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
        ∑ f, Arithmetic2.logPlus (u f)

def FintypeClsPrimesImpNe : Prop :=
  ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (x : φ → ℚ) (y : ℚ), (∀ f, x f ≠ 0) → y ≠ 0 →
    ∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
      (∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)) +
        Real.log |(y : ℝ)|

abbrev OptionFinAbbrev (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3

abbrev OptionFinSection (ζ φ : Type) : Type := Option φ × ζ ⊕ φ × Fin 2

section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)

def inlNoneMul (σ ν : Type) (T : Finset φ) : MvPolynomial (OptionFinAbbrev σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))

def inlSomeInr (σ : Type) (f : Option φ) : MvPolynomial (OptionFinAbbrev σ ν φ) ℤ :=
  X (.inl (some (.inr (bi f))))

def renameInlSumMem : MvPolynomial (OptionFinAbbrev σ ν φ) ℤ :=
  rename .inl (sumMem k D) * (inlSomeInr bi σ none * inlNoneMul σ ν Finset.univ)

def absInlEq21 : OptionFinSection ζ φ → MvPolynomial (OptionFinAbbrev σ ν φ) ℤ
  | .inl (f, w) => rename .inl (sumMem k (b f w)) * (X (.inr (.inl f)) *
      inlSomeInr bi σ none * inlNoneMul σ ν Finset.univ)
  | .inr (f, i) => rename .inl (sumMem k D) * (inlNoneMul σ ν (Finset.univ.erase f) *
      if i = 0 then X (.inr (.inr (f, 1))) * inlSomeInr bi σ (some f) * X (.inr (.inl none)) ^ a
      else inlSomeInr bi σ none * (1 - X (.inr (.inr (f, 2))) * X (.inr (.inr (f, 1))) *
          X (.inr (.inl (some f))) ^ a))

end

def mulAddMul6 (n k k' n2 n3 n4 n5 : ℕ) : ℕ :=
  8 * (n * k + 2) * (n4 + 1) * (n2 + n3 + 2) ^ 2 * (k + 1) ^ 3 + k' + 2 * k + 2 * n5 + n * k + 3

end ExplicitBounds2.NSEq
