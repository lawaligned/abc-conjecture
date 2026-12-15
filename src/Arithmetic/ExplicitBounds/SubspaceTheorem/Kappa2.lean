import Arithmetic.ExplicitBounds.SubspaceTheorem.OneAddLogAbsDiscr
import Arithmetic.Roth.Subspace.MaxOneISup
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Matrix

def FieldNumberFieldFin3 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (f3 : InfinitePlace K → Fin n → Fin R)
    (f4 : FinitePlace K → Fin n → Fin R), Frames2 L T f3 f4 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ),
      ∃ (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentAndMem (ImpImp4.eqInfEq L T f3 f4) a b x lam

def MatrixFinImp : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ), ∃ π : Equiv.Perm (Fin n),
    ∀ (k : ℕ) (t : Fin n → ℂ), (∀ i : Fin n, k ≤ i.val → t i = 0) →
      ∀ j : Fin n, k ≤ j.val → ‖(M *ᵥ ∑ i, t i • x i) (π j)‖ ≤
        2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ ∑ l, t l • x l) (π i)‖ else 0

def FieldNumberFieldFinrank21 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsIntegralAndLe L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (f3 : InfinitePlace K → Fin n → Fin R)
      (f4 : FinitePlace K → Fin n → Fin R), Frames2 L T f3 f4 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentAndMem (ImpImp4.eqInfEq L T f3 f4) a b x lam →
      |(d : ℝ) * Real.log (∏ j, lam j) + sumInfinitePlaceMultMulSum (ImpImp4.eqInfEq L T f3 f4) a b| ≤ C n R d * oneAddLogAbsDiscr K h₁

def FieldNumberFieldFinrank2 (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ a : K, IsIntegral ℤ a ∧
        ∀ w, ‖ξ w - w.embedding a‖ ≤ Real.exp (C d * (1 + Real.log |(discr K : ℝ)|))

def FieldNumberFieldFinrank15 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsIntegralAndLe L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (f3 : InfinitePlace K → Fin n → Fin R)
      (f4 : FinitePlace K → Fin n → Fin R), Frames2 L T f3 f4 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentAndMem (ImpImp4.eqInfEq L T f3 f4) a b x lam →
      ∃ (g : Fin n → Fin n → K) (π : InfinitePlace K → Equiv.Perm (Fin n)),
        (∀ j, g j ∈ fn226 (ImpImp4.eqInfEq L T f3 f4) a) ∧
        (∀ j, ∃ t : Fin n → K, (∀ i, IsIntegral ℤ (t i)) ∧ (∀ i, j ≤ i → t i = 0) ∧
          g j = x j + ∑ i, t i • x i) ∧
        ∀ w i j, Real.exp (-b w (π w i)) * w (((ImpImp4.eqInfEq L T f3 f4).inf w *ᵥ g j) (π w i)) ≤
          Real.exp (C n R d * oneAddLogAbsDiscr K h₁) * min (lam i) (lam j)

def CommRingMatrixFin : Prop :=
  ∀ (A : Type) [CommRing A] (n s : ℕ) (M N : Matrix (Fin n) (Fin n) A),
    submatrixDetDef s (M * N) = submatrixDetDef s M * submatrixDetDef s N ∧ submatrixDetDef s (1 : Matrix (Fin n) (Fin n)
        A) = 1 ∧
    ∀ u : Fin s → Fin n → A, fn44 (fun b => M *ᵥ u b) = submatrixDetDef s M *ᵥ fn44 u

def FieldAbsoluteValueMatrix2 : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ) (s : ℕ) (P : Matrix (Fin s) (Fin s) A)
    (α a b : Fin s → ℝ) (E : ℝ), 0 ≤ E → (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
    (∀ i j, v (P i j) ≤ E * α i * min (a i) (b j)) →
    v P.det ≤ (Nat.factorial s : ℝ) * E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j)

def FieldAbsoluteValueAdd : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ), (∀ p q : A, v (p + q) ≤ max (v p) (v q)) →
    ∀ (s : ℕ) (P : Matrix (Fin s) (Fin s) A) (β : Fin s → ℝ), (∀ i j, v (P i j) ≤ β i) →
      v P.det ≤ ∏ i, β i

def FieldNumberFieldLt : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n k : ℕ) (hk : k < n)
    (u : Fin n → Fin n → K), LinearIndependent K u →
    ∃ (ξ : Fin (n.choose (n - k)) → K) (y : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) →
        K),
      ξ ≠ 0 ∧ affineHeight2 ξ = affineHeight2 (fn44 (castLEAbbrevEq u k hk.le)) ∧ LinearIndependent K y ∧
      (∀ c, ξ ⬝ᵥ y c = 0) ∧
      ∀ c, ∃ J : Finset (Fin n), ∃ tendstoAtTop : J.card = n - k, (∃ i ∈ J, i.val < k) ∧
        y c = fn44 (fun a : Fin (n - k) => u (J.orderEmbOfFin tendstoAtTop a))

def LeImpField19 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsIntegralAndLe L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (f3 : InfinitePlace K → Fin n → Fin R)
      (f4 : FinitePlace K → Fin n → Fin R), Frames2 L T f3 f4 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentAndMem (ImpImp4.eqInfEq L T f3 f4) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -sumInfinitePlaceMultMulSum (ImpImp4.eqInfEq L T f3 f4) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (oneAddLogAbsDiscr K h₁ + Real.log (prodMemAbsNorm T) + S₀) ≤ h →
      affineHeight2 (fn44 (castLEAbbrevEq x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def kappa37 (f5 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ f6 : ℕ → ℕ → ℕ → ℕ) (n R d s u : ℕ) : ℕ :=
  (C₃ n R d + f6 n R d + 1) * (n + R + 2) ^ 2 * (d + 1) * (n.factorial + 1) * (s + 1) *
    (1 + ∑ k ∈ Finset.range n, f5 (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u)

def ImpLeImpImp3 : Prop :=
  ∀ (f5 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ f6 : ℕ → ℕ → ℕ → ℕ), LeImpField3 f5 → FieldNumberFieldFinrank21 C₃ →
    FieldNumberFieldFinrank15 f6 → CommRingMatrixFin → FieldAbsoluteValueMatrix2 → FieldAbsoluteValueAdd →
        FieldNumberFieldLt → LeImpField19 (kappa37 f5 C₃ f6)

def FieldNumberFieldFinrank13 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsIntegralAndLe L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (f3 : InfinitePlace K → Fin n → Fin R)
      (f4 : FinitePlace K → Fin n → Fin R), Frames2 L T f3 f4 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentAndMem (ImpImp4.eqInfEq L T f3 f4) a b x lam →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      (R : ℝ) ^ n * affineHeight2 (fn44 (castLEAbbrevEq x k hk.le)) + C n R d * oneAddLogAbsDiscr K h₁ <
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      carrierEqAbsFinImp L (fn44 (castLEAbbrevEq x k hk.le)) = Submodule.span K {fn44 (castLEAbbrevEq x k hk.le)}

def FieldNumberFieldFin9 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K) (h₁ : ℝ),
    IsIntegralAndLe L h₁ → 0 ≤ h₁ → ∀ T : Submodule K (Fin n → K), NeBotAnd L T →
      affineHeight2FinBasisDef T ≤ (4 : ℝ) ^ n * n * (h₁ + n)

def FieldNumberFieldSubmoduleFinImp : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)), T ≠ ⊤ →
    ∃ y : Fin n → K, y ≠ 0 ∧ (∀ z ∈ T, y ⬝ᵥ z = 0) ∧ affineHeight2 y ≤ affineHeight2FinBasisDef T

def FieldNumberFieldFinrank6 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin R → Fin n → K, ∃ m : Fin R → ℕ, (∀ r, 0 < m r) ∧
      IsIntegralAndLe (fun r j => (m r : K) * L r j) (C n R d * (1 + listHeight2 L)) ∧
      ∀ r, Real.log (m r) ≤ C n R d * (1 + listHeight2 L)

def FieldNumberFieldFinrank11 (C : ℕ → ℕ) : Prop :=
  ∀ (n d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin n → K, x ≠ 0 → ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧
      (∀ w : InfinitePlace K, infiniteNorm2 w (μ • x) ≤ Real.exp (affineHeight2 x + C d * (1 + Real.log |(discr K :
          ℝ)|))) ∧
      Real.exp (-(C d * (1 + Real.log |(discr K : ℝ)|))) ≤ ∏ᶠ v : FinitePlace K, finiteNorm2 v (μ • x)

def kappa38 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (f7 : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  8 * n ^ 2 * (t + 1) *
      ((C₃ n R d + C₇ n R d + f7 d + 1) * (Cₛ n R d + 1) * (n + R + 1) * (d + 1) * (R ^ n + 1)) *
      (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) +
    4 ^ n * n * (2 * Cₛ n R d + n + 1)

def ImpFieldNumberImp3 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (f7 : ℕ → ℕ), FieldNumberFieldFin3 →
    FieldNumberFieldFinrank21 C₃ → FieldNumberFieldFinrank13 C₇ → FieldNumberFieldFin9 → FieldNumberFieldSubmoduleFinImp →
        FieldNumberFieldFinrank6 Cₛ → FieldNumberFieldFinrank11 f7 →
    LeImpField19 G → LeImpFieldNumber2 (kappa38 G C₃ C₇ Cₛ f7)

def FieldNumberFieldFinrank5 (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ σ : F →+* ℂ,
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsGalois ℚ M) (ι : F →+* M)
      (τ : M →+* ℂ), τ.comp ι = σ ∧ Module.finrank ℚ M ≤ d.factorial ∧
      Real.log |(discr M : ℝ)| ≤ C d * (1 + Real.log |(discr F : ℝ)|)

def FieldNumberFieldFieldNumberFieldRingHom : Prop :=
  ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (ι : F →+* M) (n : ℕ)
    (x : Fin n → F), affineHeight2 (fun i => ι (x i)) = affineHeight2 x

def FieldNumberFieldEquiv : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (g : M ≃+* M) (n : ℕ) (x : Fin n → M),
    affineHeight2 (fun i => g (x i)) = affineHeight2 x

def FieldNumberFieldFinImpFin : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (n : ℕ) (x : Fin n → ℤ) (y : Fin n → M), y ≠ 0 →
    y ⬝ᵥ (fun i => (x i : M)) = 0 →
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ z ⬝ᵥ x = 0 ∧
      Real.log (iSupFinAbs z) ≤ (Module.finrank ℚ M : ℝ) * affineHeight2 y + Real.log (Module.finrank ℚ M)

def factorialMulAdd (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  d.factorial * (C d + 1) * (∑ e ∈ Finset.range (d.factorial + 1), A n (R * e) e
      t) + d.factorial + 1

def ImpLeImpImpFieldNumberImp : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ →
      ℕ), LeImpFieldNumber2 A → FieldNumberFieldFinrank5 C → FieldNumberFieldFieldNumberFieldRingHom →
    FieldNumberFieldEquiv → FieldNumberFieldFinImpFin → LeImpFieldNumber5 (factorialMulAdd A C)

end ExplicitBounds2.SubspaceTheorem2
