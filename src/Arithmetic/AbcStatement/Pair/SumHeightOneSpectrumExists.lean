import Arithmetic.AbcStatement.Radical

section

namespace AbcStatement2

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def LeImpGt : Prop := ∀ n : ℕ, 3 ≤ n → ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ) (C : ℝ),
  G.IsHomogeneous e ∧ ¬ (∑ i, X i) ∣ G ∧
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) → eval a G ≠ 0 →
    ∀ i, |(a i : ℝ)| ≤ C * (naturalRadical2 (∏ j, a j).natAbs : ℝ) ^ (1 + ε)

def FieldNumberFieldMvPolynomial : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → n < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) →
  ∃ G : MvPolynomial (Fin n) K, ¬ F ∣ G ∧ ∀ x : Fin n → K, eval x F = 0 → eval x G = 0

structure Pair : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  adjoinRangeEq : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  n : ℕ
  field2 : Basis (Fin n) K (Derivation ℚ K K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (M + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  proper : ∃ j, aeval x (g j) ≠ 0

attribute [instance] Pair.field Pair.charZero

namespace Pair
variable (P : Pair)

def fn282 (b : Fin (P.M + 1)) : Subalgebra ℚ P.K := Algebra.adjoin ℚ (Set.range fun i => P.x i / P.x b)

def ExistsNot_memAsIdeal (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.fn282 b)) (y : P.K) : Prop :=
  ∃ s : P.fn282 b, s ∉ q.asIdeal ∧ (s : P.K) * y ∈ P.fn282 b

def NeZeroAnd (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.fn282 b)) (u : P.K) : Prop :=
  u ≠ 0 ∧ ∀ j, ∃ N : ℕ, P.ExistsNot_memAsIdeal b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u) ∧
    P.ExistsNot_memAsIdeal b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u⁻¹)

noncomputable def eqGtDivDet (u : Fin P.n → P.K) : P.K := (Matrix.of fun i j => P.field2 j (u i) / u i).det

def ExistsFinImp4 (m k : ℕ) (f : P.K) : Prop :=
  ∀ b q, ∃ (t : ℕ) (c : Fin t → P.K) (u : Fin t → Fin m → Fin P.n → P.K),
    (∀ a, P.ExistsNot_memAsIdeal b q (c a)) ∧ (∀ a e i, P.NeZeroAnd b q (u a e i)) ∧
      f / P.x b ^ k = ∑ a, c a * ∏ e, P.eqGtDivDet (u a e)

noncomputable def sumHeightOneSpectrumExists {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : ∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j),
      log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

structure SubalgebraMemDef {N : ℕ} (f : Fin N → P.K) where
  A : Subalgebra ℚ P.K
  fg : A.FG
  mem4 : ∀ i, P.x i ∈ A
  mem2 : ∀ i, f i ∈ A

def FieldNumberFieldFinrank28 (m k : ℕ) {N : ℕ} {f : Fin N → P.K} (U : P.SubalgebraMemDef f) (d : ℕ) (ε : ℝ) (err : ℝ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ φ : U.A →ₐ[ℚ] F,
    logHeight (fun i => φ ⟨f i, U.mem2 i⟩) / d ≤ m * P.sumHeightOneSpectrumExists (fun i => φ ⟨P.x i, U.mem4 i⟩) +
      (k + ε) * (logHeight (fun i => φ ⟨P.x i, U.mem4 i⟩) / d) + err (log |(discr F : ℝ)|)
end Pair

def PairFinImpExistsFinImp : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.ExistsFinImp4 m k (f i)) →
  ∀ d, ∀ ε > 0, ∃ (U : P.SubalgebraMemDef f) (C : ℝ), P.FieldNumberFieldFinrank28 m k U d ε fun L => C * (1 + L)

def PairFinImp2 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.ExistsFinImp4 m k (f i)) →
  ∀ ε > 0, ∃ U : P.SubalgebraMemDef f, ∀ d, ∃ C : ℝ, P.FieldNumberFieldFinrank28 m k U d ε fun L => C * (1 + L)

def PairFinImp7 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.ExistsFinImp4 m k (f i)) →
  ∀ d, ∀ ε > 0, ∃ (U : P.SubalgebraMemDef f) (C : ℝ), P.FieldNumberFieldFinrank28 m k U d ε fun L => m * (L / d) + C

def PairFinAdd : Prop := ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.ExistsFinImp4 m 0 (f i)) →
  AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (B : ℝ), ∃ U : P.SubalgebraMemDef f,
    ∀ φ : U.A →ₐ[ℚ] F, B < P.sumHeightOneSpectrumExists fun i => φ ⟨P.x i, U.mem4 i⟩

end AbcStatement2
