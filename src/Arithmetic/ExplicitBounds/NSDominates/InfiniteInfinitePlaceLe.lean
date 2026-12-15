import Arithmetic.ExplicitBounds.SumInfinitePlaceMult

section

noncomputable section

namespace ExplicitBounds2.NSDominates

open AbcStatement2 NumberField Height Real Module MvPolynomial

def eq43 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure _root_.Arithmetic2.V.NS414.FinImpFin (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  eqGt21 : ℕ
  eq33 : ℕ
  fn282 : Fin eqGt21 → Fin (P.M + 1)
  s : Fin eqGt21 → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin eqGt21 → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  zeroLtDen : 0 < den
  partition : ∀ b, ∑ t with fn282 t = b, eq43 P b (r t * s t) = den
  c : Fin eqGt21 → Fin N → Fin eq33 → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin eqGt21 → Fin eq33 → Fin m → Fin P.n → P.K
  expand : ∀ t i, eq43 P (fn282 t) (s t) * (f i / P.x (fn282 t) ^ k) =
    ∑ a, eq43 P (fn282 t) (c t i a) * ∏ l, P.eqGtDivDet (u t a l)
  neZeroAnd : ∀ t a l i, u t a l i ≠ 0 ∧
    ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
      eq43 P (fn282 t) (s t * P.g j ^ n) * u t a l i = eq43 P (fn282 t) p ∧
      eq43 P (fn282 t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = eq43 P (fn282 t) p'

def _root_.Arithmetic2.V.NS414.logNorm {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

def _root_.Arithmetic2.V.NS414.ExistsAevalLt (P : Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∀ j, ∃ b, w (aeval y (P.g j)) < w (y b) ^ P.deg j

structure _root_.Arithmetic2.V.NS414.InfiniteInfinitePlaceLe {F B ι κ μ : Type} [Field F] [NumberField F] {m : ℕ}
    (k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F) (U : B → ι → F) (fn136 : FinitePlace F → Prop)
    (f3 : Fin m → InfinitePlace F → B) (f4 : Fin m → FinitePlace F → B) : Prop where
  infinite : ∀ (w : InfinitePlace F) i,
    w (y i) ≤ R * (⨆ b, w (x b)) ^ k * ∏ l, w (J (f3 l w))
  finite : ∀ (w : FinitePlace F) i,
    w (R : F) * w (y i) ≤ (⨆ b, w (x b)) ^ k * ∏ l, w (J (f4 l w))
  unit : ∀ w : FinitePlace F, w (R : F) = 1 → ¬ fn136 w → ∀ l i, w (U (f4 l w) i) = 1

def FieldNumberFieldFintypeImpFinitePlace : Prop := ∀ (F B ι κ μ : Type) [Field F] [NumberField F] [Fintype B]
  [Fintype ι] [Fintype κ] [Fintype μ] (m k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F)
  (U : B → ι → F) (fn136 : FinitePlace F → Prop) (f3 : Fin m → InfinitePlace F → B)
  (f4 : Fin m → FinitePlace F → B), 0 < R → y ≠ 0 → x ≠ 0 → (∀ a, J a ≠ 0) →
  (∀ a i, U a i ≠ 0) → {w | fn136 w}.Finite →
  Arithmetic2.V.NS414.InfiniteInfinitePlaceLe k R y x J U fn136 f3 f4 →
  logHeight y ≤ k * logHeight x + ∑ l, Arithmetic2.V.sumInfinitePlaceMult J U (f3 l) (f4 l) +
    m * (∑ᶠ (w) (_ : fn136 w), Arithmetic2.V.NS414.logNorm w) + (m + 2) * finrank ℚ F * log R

def PairFieldNumberField : Prop := ∀ (P : Pair) (F : Type) [Field F] [NumberField F]
  (y : Fin (P.M + 1) → F),
  P.sumHeightOneSpectrumExists y = (∑ᶠ (w) (_ : Arithmetic2.V.NS414.ExistsAevalLt P y w), Arithmetic2.V.NS414.logNorm w) /
      finrank ℚ F ∧
    0 ≤ P.sumHeightOneSpectrumExists y ∧
    ((∃ j, aeval y (P.g j) ≠ 0) → {w | Arithmetic2.V.NS414.ExistsAevalLt P y w}.Finite)

end ExplicitBounds2.NSDominates
