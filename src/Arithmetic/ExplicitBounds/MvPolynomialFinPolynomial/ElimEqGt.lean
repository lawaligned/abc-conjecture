import Arithmetic.ExplicitBounds.ImpFinImpFinImp.EqGtLtDet
import Arithmetic.ExplicitBounds.MemAevalEq


section

noncomputable section

namespace ExplicitBounds2.MvPolynomialFinPolynomial

open MvPolynomial

def kerAevalMvPolynomial {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def elimEqGt {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) :
    (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def DegreeLtDegree {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → field8 c x ϑ a = 0 → ∀ k, field3 c x (a.coeff k) =
      0

def MulFieldDerivative {γ Φ B S : Type} [CommRing S] {s : ℕ} (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) (e : Φ) (c :
    γ → S)
    (T : Fin s → S) (Θ : S) (v : Φ → S) : Prop :=
  v e * field8 c T Θ (Polynomial.derivative 𝓜.W) = 1 ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.field27 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, field3 c (𝓜.elimParPos v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * field3 c (𝓜.elimParPos v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * field3 c (𝓜.elimParPos v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) =
          1 ∧
      v (𝓜.field27 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.field27 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def FieldCharZeroIntermediateFieldImpMem : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (γ ι : Type) (c : γ → K)
    (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x →
    ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S), MemAevalEq (kerAevalMvPolynomial c) c' →
      ∀ f, field3 c x f = 0 → field3 c' x' f = 0

def CommRingMvPolynomialPolynomial : Prop :=
  ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S] (dl : MvPolynomial (γ ⊕ ι) ℤ)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
    (c : γ → K) (x : ι → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S),
    W.Monic → DegreeLtDegree c x ϑ W → field8 c x ϑ W = 0 →
    (∀ f, field3 c x dl * v f = field8 c x ϑ (el f)) →
    (∀ f, field3 c x f = 0 → field3 c' x' f = 0) → IsUnit (field3 c' x' dl)
        →
    field8 c' x' Θ W = 0 → (∀ f, field3 c' x' dl * v' f = field8 c'
        x' Θ (el f)) →
    MemAevalEq (kerAevalMvPolynomial (elimEqGt c x ϑ v)) (elimEqGt c' x' Θ v')

def CommRingMvPolynomialImp : Prop :=
  ∀ (K S γ Φ B : Type) [CommRing K] [CommRing S] (s : ℕ) (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) (e : Φ)
    (c : γ → K) (T : Fin s → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (T' : Fin s → S) (Θ : S)
    (v' : Φ → S),
    MemAevalEq (kerAevalMvPolynomial (elimEqGt c T ϑ v)) (elimEqGt c' T' Θ v') →
    MulFieldDerivative 𝓜 e c T ϑ v → MulFieldDerivative 𝓜 e c' T' Θ v'

def FieldMatrixFin : Prop :=
  ∀ (K : Type) [Field K] (s : ℕ) (M N : Matrix (Fin s) (Fin s) K), M.det ≠ 0 → N.det ≠ 0 →
    ∃ π : Equiv.Perm (Fin s),
      ∀ k : ℕ, (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0

theorem fieldMatrix2 : FieldMatrixFin := fun _ _ _ M N hM hN =>
  ExplicitBounds2.ImpFinImpFinImp.eq_gt_lt_det M N hM hN

end ExplicitBounds2.MvPolynomialFinPolynomial
