import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
import Arithmetic.ExplicitBounds.NSAddVerschiebungPow.WittVectorEqProdSub
import Arithmetic.ExplicitBounds.MemAevalEq

section

noncomputable section

namespace ExplicitBounds2.NSCommRingFin

open CoreLib CoreLib.JetTheory.Jet Polynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def wtLEEqGt {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (k : ℝ) :
    Submodule K S :=
  (wtLE p (fun _ : η => n) K 1 k).map (ev K _ x).toLinearMap

def LtCoeffMem {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (c : ℝ)
    (a : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j ∈ wtLEEqGt p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n)

end

def FactPrimeField17 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S),
    Monotone (wtLEEqGt p K n x) ∧ (1 : S) ∈ wtLEEqGt p K n x 0 ∧
    (∀ a b y z, y ∈ wtLEEqGt p K n x a → z ∈ wtLEEqGt p K n x b → y * z ∈ wtLEEqGt p K n x (a + b)) ∧
    (∀ l, LtCoeffMem p K n x 1 (x l)) ∧ (∀ m : ℤ, LtCoeffMem p K n x 0 m) ∧
    (∀ (c : ℕ) a b, LtCoeffMem p K n x c a → LtCoeffMem p K n x c b →
      LtCoeffMem p K n x c (a + b) ∧ LtCoeffMem p K n x c (-a)) ∧
    (∀ (c c' : ℕ) a b, LtCoeffMem p K n x c a → LtCoeffMem p K n x c' b →
      LtCoeffMem p K n x (c + c' : ℕ) (a * b)) ∧
    ∀ (η' : Type) (y : η' → WittVector p S) (c : ℕ) (k : ℝ), (∀ l, LtCoeffMem p K n x c (y l)) →
      wtLEEqGt p K n y k ≤ wtLEEqGt p K n x (c * k)

def ExistsFactPrime : Prop := ∀ G c n : ℕ, ∃ c' : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
      [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
      (u : S),
    g.natDegree ≤ G → (∀ k, LtCoeffMem p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 →
    LtCoeffMem p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    LtCoeffMem p K n x c (WittVector.teichmuller p u) → LtCoeffMem p K n x c' θ

def FactPrimeField11 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (v u : S) (c k : ℕ),
    0 < n → v * u = 1 →
    LtCoeffMem p K n x c (WittVector.teichmuller p v) →
    ∀ y ∈ wtLEEqGt p K n (fun o : Option η => o.elim (WittVector.teichmuller p u) x) k,
      v ^ (k * p ^ (n - 1)) * y ∈ wtLEEqGt p K n x ((c + 1) * k : ℕ)

def derivativeProdSub {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (i : Fin N) : S :=
  (derivative (∏ j, (X - C (ε j)))).eval (ε i) * ε i

def FactPrimeFieldCharPIsAlgClosed : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  (W : (WittVector p Ω)[X]), W.Monic → (W.map WittVector.constantCoeff).Separable →
    ∃ Θ : Fin W.natDegree → WittVector p Ω, W = ∏ i, (X - C (Θ i)) ∧
      Function.Injective fun i => (Θ i).coeff 0

theorem factPrime106 : FactPrimeFieldCharPIsAlgClosed := fun _ _ _ _ _ _ W hW hs =>
  ExplicitBounds2.NSAddVerschiebungPow.wittVector_eq_prod_sub W hW hs

def MvPolynomialFactPrime : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ) (p : ℕ)
  [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ModP.Fbar p)) (f : φ)
  (Q₀ : Alg (ModP.Fbar p) fun _ : σ => n) (k : ℝ), 0 < n → 𝒜.W = X →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (ModP.Fbar p) Ω] (x : WittPt p (σ ⊕ ν) Ω)
      (β : WittVector p Ω) (Z : WittPt p ζ Ω),
      let c' := fun g => WittVector.map (algebraMap (ModP.Fbar p) Ω) (c g)
      Function.Injective (ev (ModP.Fbar p) (fun _ : σ ⊕ ν => n) x) →
      (field3 c' x 𝒜.D).coeff 0 ≠ 0 →
      (∀ i, field3 c' x 𝒜.D * Z i = field8 c' x 0 (𝒜.z f i)) →
      field3 c' x 𝒜.D * β = field8 c' x 0 (𝒜.β f) →
      ∃ y ∈ wtLEEqGt p (ModP.Fbar p) n Z k,
        ev (ModP.Fbar p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * y) →
    ∃ R ∈ wtLE p _ (ModP.Fbar p) 1 k, 𝒜.FieldIsAlgClosedAlgebra p n c f Q₀ R

abbrev FinOptionFin (N M : ℕ) (ζ : Type) : Type := Fin N ⊕ Option ζ × Fin (M + 1) ⊕ Unit

structure TrivialEqValues {γ σ ν ζ φ : Type} (𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
    (ℬ : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ Option ν) (FinOptionFin 𝒜.W.natDegree M ζ) φ) : Prop where
  trivial : ℬ.W = X
  values : ∀ (S : Type) [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S), IsUnit (field3 c x
      ℬ.D) →
    let χ := field3 c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    ∃ u : S, u * (derivative (𝒜.W.map χ)).eval ϑ = 1 ∧ IsUnit (χ 𝒜.D) ∧ ∀ f,
        IsUnit (((𝒜.β f).map χ).eval ϑ) ∧
      let η := (𝒜.W.map χ).eval ϑ * u
      (∀ β, field3 c x ℬ.D * β = field8 c x 0 (ℬ.β f) → χ 𝒜.D * β = ((𝒜.β f).map
          χ).eval ϑ) ∧
      ∀ Z : FinOptionFin 𝒜.W.natDegree M ζ → S,
          (∀ w, field3 c x ℬ.D * Z w = field8 c x 0 (ℬ.z f w)) →
        (∀ j, Z (.inl j) = (-1) ^ (𝒜.W.natDegree - j) *
          (hasseDeriv (𝒜.W.natDegree - j) (𝒜.W.map χ)).eval ϑ * η ^ (𝒜.W.natDegree - j - 1) * u) ∧
        (∀ i j, χ 𝒜.D * Z (.inr (.inl (some i, j))) =
          (hasseDeriv j ((𝒜.z f i).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        (∀ j, ((𝒜.β f).map χ).eval ϑ * Z (.inr (.inl (none, j))) =
          (hasseDeriv j ((𝒜.β f).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        MvPolynomial.aeval (fun j => Z (.inl j)) τ * Z (.inr (.inr ())) = 1
  ne_zero : ∀ (F : Type) [Field F] (c : γ → F) (x : σ ⊕ Option ν → F),
    let χ := field3 c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    χ 𝒜.D ≠ 0 → (𝒜.W.map χ).eval ϑ = 0 → (derivative (𝒜.W.map χ)).eval ϑ ≠ 0 →
      (∀ f, ((𝒜.β f).map χ).eval ϑ ≠ 0) →
      MvPolynomial.aeval (fun j : Fin 𝒜.W.natDegree =>
          if (j : ℕ) + 1 = 𝒜.W.natDegree then (-1 : F) else 0) τ ≠ 0 →
      field3 c x ℬ.D ≠ 0

def CommRingFinImp {N : ℕ} (E : ℕ) (τ : MvPolynomial (Fin N) ℤ) : Prop :=
  ∀ (S : Type) [CommRing S] (ε : Fin N → S),
    MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, derivativeProdSub ε i ^ E

def FieldIsAlgClosedAlgebraFbarWittPt {γ σ ν ζ φ : Type} (𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k :
    ℕ)
    (c : γ → WittVector p (ModP.Fbar p)) (f : φ)
    (Q₀ : Alg (ModP.Fbar p) fun _ : σ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ModP.Fbar p) S] (x : WittPt p (σ ⊕ ν) S),
    let c' := fun g => WittVector.map (algebraMap (ModP.Fbar p) S) (c g)
    (field3 c' x 𝒜.D).coeff 0 ≠ 0 → ∃ R ∈ wtLE p (fun _ : ζ => n) (ModP.Fbar p) 1 k,
      ∀ (Θ β : WittVector p S) (Z : WittPt p ζ S), field8 c' x Θ 𝒜.W = 0 →
        (∀ i, field3 c' x 𝒜.D * Z i = field8 c' x Θ (𝒜.z f i)) →
        field3 c' x 𝒜.D * β = field8 c' x Θ (𝒜.β f) →
        ev (ModP.Fbar p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * ev
            (ModP.Fbar p) _ Z R

end ExplicitBounds2.NSCommRingFin
