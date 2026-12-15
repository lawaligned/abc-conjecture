module
public import Arithmetic.CoreLib.JetTheory.Jet.Basic

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet
open MvPolynomial

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def oneAddOne (dep : ι → ℕ) : VarT dep → ℕ := fun β => β.1.2 + 1

def weightEqGt (ω : ι → ℝ) (a : Mon dep) : ℝ := Finsupp.weight (fun β => ω β.1.1 / (p : ℝ) ^ β.1.2) a

def affineHeight2 (a : Mon dep) : ℝ := Finsupp.weight (fun β => (β.1.2 : ℝ) / (p : ℝ) ^ β.1.2) a

section
variable (dep) (K : Type) [CommRing K]
def restrictSupportAbsWeightEqLeDef (ω : ι → ℝ) (γ : ℝ) : Submodule K (Alg K dep) := restrictSupport K {a | weightEqGt p ω a ≤ γ}
def restrictSupportAbsWeightEq (ω : ι → ℝ) (γ : ℝ) : Submodule K (Alg K dep) := restrictSupport K {a | weightEqGt p ω a < γ}
def fn100 (ω : ι → ℝ) (γ : ℝ) : Submodule K (Alg K dep) := restrictSupport K {a | γ ≤ weightEqGt p ω a}
end

variable {p} [Fact p.Prime] {K : Type} [Field K] {E : Type} [Ring E] [Algebra K E]

def val (t : Mon dep →₀ E) (ε : WittPt p ι K) : E := t.sum fun I x => ev K dep ε (monomial I 1) • x

variable (p K) in
structure ZeroEqOneAddWittPt (t : Mon dep →₀ E) : Prop where
  zero : t 0 = 1
  add : ∀ ε ε' : WittPt p ι K, val t (ε + ε') = val t ε * val t ε'

variable [DecidableEq ι]

variable (p K) in
def fn256 (t : Mon dep →₀ E) (S : (ι → ℕ) → Prop) : Submodule K E :=
  Submodule.span K {x | ∃ I, S (pdeg p I) ∧ x = t I}

variable (p K) in
def eqGtEqPowMul (D : ℕ) (t : Mon (oneAddOne dep) →₀ E) (s : Mon dep) : Submodule K E :=
  fn256 p K t fun w => ∀ β, w β = p ^ D * s β

variable (p K dep) in
structure SurjLeImp [Fintype ι] (π : ∀ N : ℝ, Alg K dep →ₗ[K] TruncDual p dep K N) (e : (ι → ℤ) → Alg K dep) : Prop where
  surj : ∀ N : ℝ, N ≤ p → Function.Surjective (π N)
  ker : ∀ N : ℝ, N ≤ p → LinearMap.ker (π N) = fn100 p dep K 1 N
  constantCoeffEqOne : ∀ z, constantCoeff (e z) = 1
  leImpFinset : ∀ N : ℝ, N ≤ p → ∀ z (T : Finset ι) (θ : ℝ),
    ((restrictSupportAbsWeightEqLeDef p dep K (indWt T) θ).map (LinearMap.mulLeft K (e z))).map (π N) =
      annih p dep K N (vanishAt dep K (intPt p K z) (indWt T) θ)
  field35 : ∀ N : ℝ, N ≤ p → ∀ τ : ι → ℝ, (∀ l, 0 ≤ τ l) → ∀ γ : ℝ,
    (fn100 p dep K τ γ).map (π N) = annih p dep K N (wtLT p dep K τ γ)

variable (p K) in
structure Lift [Fintype ι] (D : ℕ) (t : Mon (oneAddOne dep) →₀ E) (e : (ι → ℤ) → Alg K dep)
    (ϱ : Alg K dep →ₐ[K] E) (ν : VarT dep → E) : Prop where
  mem6 : ∀ β, ν β ∈ eqGtEqPowMul p K D t (Finsupp.single β 1)
  lead : ∀ a : Mon dep, ∀ L : List (VarT dep), L.Nodup → (∀ β, β ∈ L) →
    ϱ (monomial a 1) - (L.map fun β => ν β ^ a β).prod ∈
      ⨆ s ∈ {s : Mon dep | (∀ l, weightEqGt p (indWt {l}) s = weightEqGt p (indWt {l}) a) ∧ affineHeight2 p a < affineHeight2 p s}, eqGtEqPowMul p K D t s
  point : ∀ z : ι → ℤ, ∃ J ∈ fn256 p K t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ (e z) - val t (intPt p K fun β : VarT dep => z β.1.1) * J ∈
      fn256 p K t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
  top : ∀ β : VarT dep, ∃ J ∈ fn256 p K t fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0,
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧
      val t (intPt p K (Pi.single β ((p : ℤ) ^ β.1.2))) * J = Polynomial.aeval (ν β ^ p ^ β.1.2) f

end CoreLib.JetTheory.Jet
