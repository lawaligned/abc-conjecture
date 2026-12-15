import Arithmetic.ExplicitBounds.NSAddCardAdd.Bounded2AndNatDegree
import Arithmetic.ExplicitBounds.NSCommRingFin.LtCoeffMem
import Arithmetic.ExplicitBounds.NSAlgAlgEq.IsUnitFieldAnd

noncomputable section
namespace ExplicitBounds2.NSAddCardAdd

open CoreLib CoreLib.JetTheory.Jet NumberField Module _root_.AbcStatement2
open Fintype (card)
open NSCommRingFin NSEq NSDominates NSAlgAlgEq
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def ExistsLeAdd : Prop :=
  ∀ N c n : ℕ, ∃ c' ≤ G (N + c + n),
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
      (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S)
      (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
      g.natDegree ≤ N → (∀ k, LtCoeffMem p K n x c (g.coeff k)) → g.eval θ = 0 →
      u * ((derivative g).eval θ).coeff 0 = 1 →
      LtCoeffMem p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
      LtCoeffMem p K n x c (WittVector.teichmuller p u) → LtCoeffMem p K n x c' θ

def ZeroLtImp : Prop :=
  ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
      (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : Alg K fun _ : ζ => n)
      (y : Ω),
      (∀ i, (derivativeProdSub ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ wtLE p _ K 1 k →
      (∀ i, y = ev K _ (Z i) R) →
      (∑ i, derivativeProdSub ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ wtLEEqGt p K n x k'

def ExistsMvPolynomialFinBounded2Add : Prop :=
  ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, Arithmetic2.V.EffectiveForm.Bounded2 (G (N + E)) τ ∧ CommRingFinImp E τ

def FintypeMvPolynomialFin : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ) (M g : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g →
    Bounded2AndNatDegree g 𝒜 → Arithmetic2.V.EffectiveForm.Bounded2 g τ →
    ∃ ℬ, Bounded2AndNatDegree (G g) ℬ ∧ TrivialEqValues 𝒜 M τ ℬ

def ZeroLtImpExistsAdd : Prop :=
  ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧ k ≤ k' ∧
    ∀ (γ σ ν ζ φ : Type) (𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ,
      𝒜.W.natDegree = N → (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) →
      𝒜.FieldImpMemAeval I → CommRingFinImp E τ → TrivialEqValues 𝒜 M τ ℬ →
      ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (ModP.Fbar p)) f Q₀,
        MemAevalEq I c →
        FieldIsAlgClosedAlgebraFbarWittPt 𝒜 p n k c f Q₀ →
          ∃ R' ∈ wtLE p _ (ModP.Fbar p) 1 k', ℬ.FieldIsAlgClosedAlgebra p n c f Q₀ R'

def MvPolynomialIdealMvPolynomial : Prop :=
  ∀ (γ σ ν ζ φ : Type) (𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
    (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.FieldImpMemAeval I → CommRingFinImp E τ →
        TrivialEqValues 𝒜 M τ ℬ →
    FieldNumberFieldFinrank4 ℬ I d e δ C r ρ → FieldNumberFieldFinrank4 𝒜 I d e δ C r ρ

end Covers

open MvPolynomial

def FintypeMvPolynomialIdealMvPolynomialImp : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : MvPolynomialFinPolynomial γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), CommRingImpFin 𝓜 I → ExistsCommRingImp 𝓜 I →
    AddCardAdd g 𝓜 → ∃ N ≤ G g,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ) (c : γ → WittVector p K),
      0 < n → MemAevalEq I c →
      ∃ ρ : WittPt p Φ (Alg (AlgEqGt K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ wtLE p _ K 1 (N * wdeg p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : WittPt p (Fin s) A) (Θ : WittVector p A)
        (v : WittPt p Φ A),
        IsUnitFieldAnd 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : Mon fun _ : Fin s => n, t ≤ wdeg p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (field60 : WittVector p A) (v' : WittPt p Φ A),
          IsUnitFieldAnd 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) field60 v' ∧
          ∀ f, LtCoeffEq n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def FintypeMvPolynomialIdeal6 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : MvPolynomialFinPolynomial γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), CommRingImpFin 𝓜 I → ExistsCommRingImp 𝓜 I →
    AddCardAdd g 𝓜 → ∀ n t : ℕ, 0 < n → ∃ D' ≤ G (g + n + t),
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (ModP.Fbar p)), MemAevalEq I c →
      ∀ (κ : Fin3 Φ B s) (l E k : ℕ) Q R, R ∈ wtLE p _ _ 1 k → κ.Covec 𝓜 l E p n c Q R →
      ∀ J, wdeg p 1 J ≤ t →
        ∃ R', R' ∈ wtLE p _ _ 1 (k + D' : ℕ) ∧ κ.Covec 𝓜 l (E + D') p n c (D p _ J Q) R'

def ZeroLtImp4 : Prop :=
  ∀ s n k : ℕ, 0 < n → ∃ e ≤ G (s + n + k), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : AlgEqGt K n (Fin s)), Q ≠ 0 →
    Q ∈ wtLE p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → Mon fun _ : Fin s => n) (A : Fin m → AlgEqGt K n (Fin s))
      (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ inclOf p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, wdeg p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ wtLE p _ K 1 e

def FintypeMvPolynomialIdeal4 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : MvPolynomialFinPolynomial γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), CommRingImpFin 𝓜 I → ExistsCommRingImp 𝓜 I →
    AddCardAdd g 𝓜 → ∀ n : ℕ, 0 < n →
    ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ c : γ → WittVector p (ModP.Fbar p), MemAevalEq I c →
      ∀ Q₀ : AlgEqGt (ModP.Fbar p) n (Fin s), Q₀ ≠ 0 → Q₀ ∈ wtLE p _ _ 1 k →
      ∃ (m : ℕ) (Q A : Fin m → AlgEqGt (ModP.Fbar p) n (Fin s))
        (h : MvPolynomial (Fin s) (ModP.Fbar p)),
        h ≠ 0 ∧ h.totalDegree ≤ e ∧ inclOf p _ _ h = ∑ i, A i * Q i ∧
        ∀ i, A i ∈ wtLE p _ _ 1 e ∧
          ∀ (κ : Fin3 Φ B s) (l E : ℕ) R₀, R₀ ∈ wtLE p _ _ 1 k → κ.Covec 𝓜 l E p n c Q₀ R₀ →
            ∃ R, R ∈ wtLE p _ _ 1 e ∧
              Fin3.Covec 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def FintypeMvPolynomialImp : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : MvPolynomialFinPolynomial γ s Φ B)
      (g₀ : ℕ),
    AddCardAdd g₀ 𝓜 → ∃ g ρ : ℕ, g + ρ ≤ G g₀ ∧
    ∀ I : Ideal (MvPolynomial γ ℤ), CommRingImpFin 𝓜 I →
    ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), MemAevalEq I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : GenImpFin Λ 𝒜 s g ρ Φ B),
      EqAndRoot 𝓜 c M

def NatAbsLeAnd (g : ℕ) {Φ B : Type} {s : ℕ} (κ : Fin3 Φ B s) : Prop :=
  (∀ i, (κ.e i).natAbs ≤ g) ∧ κ.ε + κ.N ≤ g

def FintypeMvPolynomialFintype : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : MvPolynomialFinPolynomial γ s Φ B)
    (φ : Type) [Fintype φ] (κ : φ → Fin3 Φ B s) (l D g : ℕ), AddCardAdd g 𝓜 →
    l + D + card φ ≤ g → (∀ f, NatAbsLeAnd g (κ f)) →
    ∃ 𝒜 : MvPolynomialPolynomialMvPolynomial γ (Fin s ⊕ Bool) (TowerConstants2 Φ s) φ, Bounded2AndNatDegree (G g) 𝒜 ∧
      (∀ I, CommRingImpFin 𝓜 I → 𝒜.FieldImpMemAeval I) ∧
      (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ModP.Fbar p)) (f : φ) Q R,
        (κ f).Covec 𝓜 l D p n c Q R → 𝒜.FieldIsAlgClosedAlgebra p n c f Q R) ∧
      ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
        field3 c t 𝓜.dl ≠ 0 → field8 c t ϑ 𝓜.W = 0 →
        (∀ f, field3 c t 𝓜.dl * v f = field8 c t ϑ (𝓜.el f)) →
        let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
        field3 c x 𝒜.D ≠ 0 ∧ field8 c x ϑ 𝒜.W = 0 ∧
          (∀ f i, field8 c x ϑ (𝒜.z f i) / field3 c x 𝒜.D =
              (κ f).tower2 𝓜 v u i) ∧
          ∀ f, field8 c x ϑ (𝒜.β f) / field3 c x 𝒜.D = (κ f).mul2 𝓜 l D v u

def FintypeAddCard2 : Prop :=
  ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ), s + card Φ + card B ≤ g →
    {κ : Fin3 Φ B s | NatAbsLeAnd g κ}.Finite ∧
      {κ : Fin3 Φ B s | NatAbsLeAnd g κ}.ncard ≤ G g

def FintypeMvPolynomialZeroLtImp : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : MvPolynomialFinPolynomial γ s Φ B) (g : ℕ),
    0 < s → AddCardAdd g 𝓜 →
    ∃ D c : ℕ, D + c ≤ G g ∧ ∀ l : ℕ, ∃ n W k : ℕ, n + W + k ≤ G (g + l) ∧ 0 < n ∧
      ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), CommRingImpFin 𝓜 I →
        FactPrimeLt2 𝓜 I {κ | κ.Pred6 l c W A} l D n k (max k A)

def FintypeMvPolynomialIdeal5 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : MvPolynomialFinPolynomial γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (n k g : ℕ) (C : ℝ), CommRingImpFin 𝓜 I →
    ExistsCommRingImp 𝓜 I → AddCardAdd g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (Fin3 Φ B s)) (l D p₀ d g' : ℕ) (C' r : ℝ),
      g + l + D + p₀ + d ≤ g' → C' ≤ g' → 1 ≤ g' * r → (∀ κ ∈ 𝒞, NatAbsLeAnd g' κ) →
      FactPrimeLt2 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
        (a : InfinitePlace F → Fin3 Φ B s) (b : FinitePlace F → Fin3 Φ B s),
        1 + Real.log |(discr F : ℝ)| ≤ ρ * J → MemAevalEq I c → (∀ g, ht (c g) ≤ ρ * J) →
        ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) →
        field3 c t 𝓜.dl ≠ 0 → field8 c t ϑ 𝓜.W = 0 →
        (∀ f, field3 c t 𝓜.dl * v f = field8 c t ϑ (𝓜.el f)) →
        (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower2 𝓜 v u i) ≤ 1) →
        (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower2 𝓜 v u i) ≤ 1) →
        d * J ≤ ExplicitBounds2.subSumInfinitePlace
            (fun κ : Fin3 Φ B s => κ.mul2 𝓜 l D v u) a b → ExplicitBounds2.ExistsMvPolynomialNeZeroAnd e (r * J) t

def AndJumpOneImpExistsLeDef : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.AndJumpPow 1 G G' → ExistsLeAdd G'

def LiftImpExistsLe : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → ExistsLeAdd G → ZeroLtImp G'

def AndJumpOneImpExistsMvDef : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.AndJumpPow 1 G G' → ExistsMvPolynomialFinBounded2Add G'

def LiftImpFintypeMv2 : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → FintypeMvPolynomialFin G'

def MvPolynomialImpLiftImpZeroLt : Prop :=
  MvPolynomialFactPrime → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → ZeroLtImp G → ZeroLtImpExistsAdd G'

def MvPolynomialImpLiftImpExistsMv : Prop :=
  MvPolynomialIdealMvPolynomial → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → ExistsMvPolynomialFinBounded2Add G → FintypeMvPolynomialFin G →
    ZeroLtImpExistsAdd G → Arithmetic2.V.EffectiveForm.FinFintypeSub.FintypeMvPolynomialIdealMvPolynomial G (· = 1) →
      Arithmetic2.V.EffectiveForm.FinFintypeSub.FintypeMvPolynomialIdealMvPolynomial G' fun _ => True

def FactPrimeImpFactPrimeImpLift : Prop :=
  FactPrimeCommRingFintypeDecidableEq → FactPrimeCommRingCharPPolynomial → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → FintypeMvPolynomialIdealMvPolynomialImp G'

def FactPrimeImpLift : Prop :=
  FactPrimeField28 → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → FintypeMvPolynomialIdealMvPolynomialImp G → FintypeMvPolynomialIdeal6 G'

def FactPrimeImpAndJump : Prop :=
  FactPrimeField28 → ∀ G G', Arithmetic2.V.EffectiveForm.AndJumpPow 1 G G' → ZeroLtImp4 G'

def LiftImpFintypeMvImpZeroLt : Prop :=
  ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → FintypeMvPolynomialIdeal6 G → ZeroLtImp4 G → FintypeMvPolynomialIdeal4 G'

def LiftImpFintypeMvDefLiftImp : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → FintypeMvPolynomialImp G'

def LiftImpFintypeMv : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → FintypeMvPolynomialFintype G'

def LiftImpFintypeAdd : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → FintypeAddCard2 G'

def FintypeMvImpFact : Prop :=
  FintypeMvPolynomialIdeal8 → (∀ (p : ℕ) [Fact p.Prime], CommRingAlgebraFintype p (ModP.Fbar p)) →
    ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → FintypeMvPolynomialImp G → FintypeMvPolynomialZeroLtImp G'

def LiftImpFintypeMvImpFintypeMv : Prop :=
  ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → FintypeMvPolynomialIdeal4 G → FintypeMvPolynomialFintype G → FintypeAddCard2 G →
    (Arithmetic2.V.EffectiveForm.FinFintypeSub.FintypeMvPolynomialIdealMvPolynomial G fun _ => True) → FintypeMvPolynomialIdeal5 G'

def FintypeMvImpLift : Prop :=
  FintypeMvPolynomialZero → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → FintypeMvPolynomialZeroLtImp G → FintypeMvPolynomialIdeal5 G →
      Arithmetic2.V.EffectiveForm.FintypeMvPolynomialIdeal7 G'

end ExplicitBounds2.NSAddCardAdd
