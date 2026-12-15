import Arithmetic.Roth.Subspace.FiniteNorm
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

structure ImpImp4 (K : Type) [Field K] [NumberField K] (n : ℕ) where
  T : Finset (FinitePlace K)
  inf : InfinitePlace K → Matrix (Fin n) (Fin n) K
  fin : FinitePlace K → Matrix (Fin n) (Fin n) K

def ImpImp4.eqInfEq {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (f3 : InfinitePlace K → Fin n → Fin R) (f4 : FinitePlace K → Fin n → Fin R) : ImpImp4 K n where
  T := T
  inf w := Matrix.of fun i j => L (f3 w i) j
  fin v := Matrix.of fun i j => L (f4 v i) j

def IsIntegralAndLe {R : ℕ} (L : Fin R → Fin n → K) (h₁ : ℝ) : Prop :=
  ∀ r j, IsIntegral ℤ (L r j) ∧ house (L r j) ≤ Real.exp h₁

def oneAddLogAbsDiscr (K : Type) [Field K] [NumberField K] (h₁ : ℝ) : ℝ := 1 + h₁ + Real.log |(discr K : ℝ)|

def absNormAsIdealDef (v : FinitePlace K) : ℝ := (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def fn226 (A : ImpImp4 K n) (a : FinitePlace K → Fin n → ℕ) : Set (Fin n → K) :=
  {z | (∀ j, IsIntegral ℤ (z j)) ∧
    ∀ v ∈ A.T, ∀ i, v ((A.fin v *ᵥ z) i) ≤ absNormAsIdealDef v ^ (-(a v i : ℤ))}

def iSupInfinitePlaceISup (A : ImpImp4 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) : ℝ :=
  ⨆ w : InfinitePlace K, ⨆ i : Fin n, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)

def sumInfinitePlaceMultMulSum (A : ImpImp4 K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ) : ℝ :=
  (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ A.T, ∑ i, (a v i : ℝ) * Real.log (absNormAsIdealDef v)

def fn236 (x : Fin n → Fin n → K) (k : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K (x '' {j | j.val < k})

def LinearIndependentAndMem (A : ImpImp4 K n) (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
    (x : Fin n → Fin n → K) (lam : Fin n → ℝ) : Prop :=
  LinearIndependent K x ∧ ∀ k, x k ∈ fn226 A a ∧ lam k = iSupInfinitePlaceISup A b (x k) ∧
    ∀ z ∈ fn226 A a, z ∉ fn236 x k.val → lam k ≤ iSupInfinitePlaceISup A b z

def castLEAbbrevEq (x : Fin n → Fin n → K) (k : ℕ) (hk : k ≤ n) : Fin k → Fin n → K :=
  fun a => x (Fin.castLE hk a)

abbrev finsetFinDiv (n s : ℕ) := {I : Finset (Fin n) // I.card = s}

def equivFinOfCardEqCard_finset_lenCard_fin (n s : ℕ) : finsetFinDiv n s ≃ Fin (n.choose s) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin])

def fn207 (n s : ℕ) (I : Fin (n.choose s)) : Fin s → Fin n :=
  ((equivFinOfCardEqCard_finset_lenCard_fin n s).symm I).1.orderEmbOfFin ((equivFinOfCardEqCard_finset_lenCard_fin n s).symm I).2

def submatrixDetDef {R : Type} [CommRing R] (s : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n.choose s)) (Fin (n.choose s)) R :=
  fun I J => (M.submatrix (fn207 n s I) (fn207 n s J)).det

def fn44 {R : Type} [CommRing R] {s : ℕ} (u : Fin s → Fin n → R) : Fin (n.choose s) → R :=
  fun I => (Matrix.of fun a b => u b (fn207 n s I a)).det

def finBasisOfFinrankEqFinImp (U : Submodule K (Fin n → K)) : Fin (Module.finrank K U) → Fin n → K :=
  fun j => ((Module.finBasisOfFinrankEq K U rfl j : U) : Fin n → K)

def affineHeight2FinBasisDef (U : Submodule K (Fin n → K)) : ℝ := affineHeight2 (fn44 (finBasisOfFinrankEqFinImp U))

def eqGtDefFinImp {R k : ℕ} (L : Fin R → Fin n → K) (J : Fin k → Fin R) : Fin (n.choose k) → K :=
  fn44 fun a => L (J a)

def carrierEqAbsFinImp {R k : ℕ} (L : Fin R → Fin n → K) (om : Fin (n.choose k) → K) :
    Submodule K (Fin (n.choose k) → K) where
  carrier := {f3 | ∀ J : Fin k → Fin R, eqGtDefFinImp L J ⬝ᵥ om = 0 → eqGtDefFinImp L J ⬝ᵥ f3 = 0}
  add_mem' := by
    intro p q hp hq J tendstoAtTop
    simp [dotProduct_add, hp J tendstoAtTop, hq J tendstoAtTop]
  zero_mem' := by
    intro J _
    simp
  smul_mem' := by
    intro t p hp J tendstoAtTop
    simp [dotProduct_smul, hp J tendstoAtTop]

def NeBotAnd {R : ℕ} (L : Fin R → Fin n → K) (T : Submodule K (Fin n → K)) : Prop :=
  T ≠ ⊥ ∧ T ≠ ⊤ ∧ carrierEqAbsFinImp L (fn44 (finBasisOfFinrankEqFinImp T)) = Submodule.span K {fn44 (finBasisOfFinrankEqFinImp T)}

end ExplicitBounds2.SubspaceTheorem2
