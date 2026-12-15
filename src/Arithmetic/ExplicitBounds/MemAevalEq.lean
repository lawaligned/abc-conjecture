import Arithmetic.ExplicitBounds.SumInfinitePlaceMult
import Arithmetic.ExplicitBounds.NSEq.LiesOver

noncomputable section

namespace ExplicitBounds2

open CoreLib CoreLib.JetTheory.Jet MvPolynomial NumberField Module NSEq
open _root_.AbcStatement2 (ht)

def field3 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) :
    MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)

def field8 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (field3 c x) Θ

def MemAevalEq {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) :
    Prop :=
  ∀ g ∈ I, aeval c g = 0

def ExistsMvPolynomialNeZeroAnd {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧
    eval t H = 0

def subSumInfinitePlace {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) : ℝ :=
  -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) +
    ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))))

structure MvPolynomialPolynomialMvPolynomial (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic

namespace MvPolynomialPolynomialMvPolynomial

variable {γ σ ν ζ φ : Type} (𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ)

def FieldImpMemAeval (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S), MemAevalEq I c →
    field3 c x 𝒜.D ≠ 0 → field8 c x Θ 𝒜.W = 0 →
    field8 c x Θ (Polynomial.derivative 𝒜.W) ≠ 0

def FieldIsAlgClosedAlgebra (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ModP.Fbar p)) (f : φ)
    (Q₀ : Alg (ModP.Fbar p) fun _ : σ => n) (R : Alg (ModP.Fbar p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ModP.Fbar p) S] (x : WittPt p (σ ⊕ ν) S)
    (Θ β : WittVector p S) (Z : WittPt p ζ S),
    let c' := fun g => WittVector.map (algebraMap (ModP.Fbar p) S) (c g)
    (field3 c' x 𝒜.D).coeff 0 ≠ 0 → field8 c' x Θ 𝒜.W = 0 →
    (∀ i, field3 c' x 𝒜.D * Z i = field8 c' x Θ (𝒜.z f i)) →
    field3 c' x 𝒜.D * β = field8 c' x Θ (𝒜.β f) →
    ev (ModP.Fbar p) _ (fun l => x (.inl l)) Q₀ =
      β.coeff 0 ^ p ^ (n - 1) * ev (ModP.Fbar p) _ Z R

def FactPrimeLtImpWittVector (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (ModP.Fbar p),
    MemAevalEq I c →
    ∃ (m : ℕ) (Q A : Fin m → Alg (ModP.Fbar p) fun _ : σ => n)
      (R : Fin m → φ → Alg (ModP.Fbar p) fun _ : ζ => n) (h : MvPolynomial σ (ModP.Fbar p)),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ inclOf p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ wtLE p _ _ 1 k ∧ ∀ f, R i f ∈ wtLE p _ _ 1 k ∧ 𝒜.FieldIsAlgClosedAlgebra p n c f (Q i) (R i f)

def GtZeroExists (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C : ℝ) : Prop :=
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → MemAevalEq I c →
      (∀ g, ht (c g) ≤ ρ * J) →
      (∀ l, ht (t l) ≤ C * J) → ht ϑ ≤ C * J → field3 c t 𝒜.D ≠ 0 →
      field8 c t ϑ 𝒜.W = 0 → (∀ f, field8 c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i,
        w (field8 c t ϑ (𝒜.z (b w) i) / field3 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i,
        v (field8 c t ϑ (𝒜.z (a v) i) / field3 c t 𝒜.D) ≤ 1) →
      δ * J ≤ subSumInfinitePlace (fun f => field8 c t ϑ (𝒜.β f) / field3 c t 𝒜.D) a b →
      ExistsMvPolynomialNeZeroAnd e (r * J) fun l => t (.inl l)

end MvPolynomialPolynomialMvPolynomial

def FintypeMvPolynomialIdeal (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ),
    q 𝒜.W.natDegree → 0 < n → 𝒜.FieldImpMemAeval I → 𝒜.FactPrimeLtImpWittVector I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.GtZeroExists I d e δ C

def CommRingImpFin {γ Φ B : Type} {s : ℕ} (𝓜 : MvPolynomialFinPolynomial γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
    MemAevalEq I c →
    IsUnit (field3 c T 𝓜.dl) → field8 c T Θ 𝓜.W = 0 →
    (∀ f, field3 c T 𝓜.dl * v f = field8 c T Θ (𝓜.el f)) →
    IsUnit (field8 c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.field27 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, field3 c (𝓜.elimParPos v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * field3 c (𝓜.elimParPos v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) *
          field3 c (𝓜.elimParPos v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.field27 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.field27 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def ExistsCommRingImp {γ Φ B : Type} {s : ℕ} (𝓜 : MvPolynomialFinPolynomial γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
    MemAevalEq I c → IsUnit (field3 c T 𝓜.dl) → field8 c T Θ 𝓜.W = 0 →
    (∀ f, field3 c T 𝓜.dl * v f = field8 c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * field3 c T 𝓜.dl = 1 ∧
      v e * field8 c T Θ (Polynomial.derivative 𝓜.W) = 1

def FintypeMvPolynomialIdealMvPolynomialZero (𝒟 : Set ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : MvPolynomialFinPolynomial γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)), 0 < s → CommRingImpFin 𝓜 I → ExistsCommRingImp 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → MemAevalEq I c →
          (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) →
          field3 c t 𝓜.dl ≠ 0 → field8 c t ϑ 𝓜.W = 0 →
          (∀ f, field3 c t 𝓜.dl * v f = field8 c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤
              Arithmetic2.V.sumInfinitePlaceMult (fun β => (v (𝓜.field27 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            ExistsMvPolynomialNeZeroAnd e (r * J) t

def ImpFieldCharExplicitBounds2 : Prop := ∀ 𝒟, FintypeMvPolynomialIdealMvPolynomialZero 𝒟 → FieldCharZeroLt 𝒟

end ExplicitBounds2
