import Arithmetic.ExplicitBounds.Zero.HeightResidueShort

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open CoreLib CoreLib.JetTheory.Jet MvPolynomial NumberField Module _root_.AbcStatement2
open CoreLib.ModP (Fbar)
open Fintype (card)

structure ImpOptionImp (Φ η ψ ζ : Type) where
  β : ψ → Φ × (η → ℤ)
  z : ψ → ζ → Option (Φ × (η → ℤ))

def oneMulProd {Φ η S : Type} [Fintype η] [CommRing S] (v : Φ → S) (u : η → Sˣ)
    (μ : Φ × (η → ℤ)) : S :=
  v μ.1 * (∏ j, u j ^ μ.2 j : Sˣ)

namespace ImpOptionImp
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : ImpOptionImp Φ η ψ ζ)

def mul2 {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) : S := oneMulProd v u (𝒞.β f)

def fn22 {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) (i : ζ) : S :=
  (𝒞.z f i).elim 0 (oneMulProd v u)

def Pred13 [Fintype ψ] [Fintype ζ] (g : ℕ) : Prop := card η + card ψ + card ζ ≤ g ∧
  ∀ f j, ((𝒞.β f).2 j).natAbs ≤ g ∧ ∀ i μ, 𝒞.z f i = some μ → (μ.2 j).natAbs ≤ g

def mulOnePow {S : Type} [CommRing S] (b D : ℕ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) : S :=
  𝒞.mul2 v u f.1 ^ b * v f.2 ^ D

def elimOneEqGtElim {S : Type} [CommRing S] (inv : Φ → Φ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) :
    ζ ⊕ Option Φ → S :=
  Sum.elim (𝒞.fn22 v u f.1) fun o => o.elim 1 v * v (inv f.2)
end ImpOptionImp

section AtPrime
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ Unit) (𝒞 : ImpOptionImp Φ
    η ψ ζ) (p : ℕ)
  [Fact p.Prime]
  (n : ℕ) (c : γ → WittVector p (Fbar p))

def Struct2 {S : Type} [CommRing S] [Algebra (Fbar p) S] (T : WittPt p (Fin s) S) (Θ : WittVector p S)
    (v : WittPt p Φ S) :
    Prop := NSAlgAlgEq.IsUnitFieldAnd 𝓜
        (fun g => WittVector.map (algebraMap (Fbar p) S) (c g)) T Θ v

def FieldAlgebraFbarWittPtStruct (k : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra (Fbar p) Ω] T Θ (v : WittPt p Φ Ω),
  Struct2 𝓜 p c T Θ v → Function.Injective (ev (Fbar p) (fun _ : Fin s => n) T) →
    ∃ Q ∈ wtLE p (fun _ : Φ => n) (Fbar p) 1 k, ev (Fbar p) _ v Q ≠ 0 ∧ ∀ f,
      ∃ R ∈ wtLE p (fun _ : ζ => n) (Fbar p) 1 k,
          ∀ (Ω' : Type) [Field Ω'] [Algebra (Fbar p) Ω'] [Algebra Ω Ω'] [IsScalarTower (Fbar p) Ω Ω']
        (u : η → (WittVector p Ω')ˣ), algebraMap Ω Ω' (ev (Fbar p) _ v Q) =
          fn80 (𝒞.mul2 (WittPt.map (algebraMap Ω Ω') v) u f) R
              (𝒞.fn22 (WittPt.map (algebraMap Ω Ω') v) u f)

def ExistsMemWtLEOptionEq (b D k : ℕ) (P : NSEq.AlgEqGt (Fbar p) n Φ) : Prop :=
  ∀ f, ∃ R ∈ wtLE p (fun _ : ζ ⊕ Option Φ => n) (Fbar p) 1 k,
      ∀ (S : Type) [CommRing S] [Algebra (Fbar p) S] T Θ
    (v : WittPt p Φ S) (u : η → (WittVector p S)ˣ), Struct2 𝓜 p c T Θ v →
      ev (Fbar p) _ v P = fn80 (𝒞.mulOnePow b D v u f) R (𝒞.elimOneEqGtElim 𝓜.inv v u f)

def FieldAlgebraFbar (P : NSEq.AlgEqGt (Fbar p) n Φ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra (Fbar p) Ω] T Θ (v : WittPt p Φ Ω),
  Struct2 𝓜 p c T Θ v → Function.Injective (ev (Fbar p) (fun _ : Fin s => n) T) →
      ev (Fbar p) _ v P ≠ 0

def ExistsFinImpFbarFin (b D e : ℕ) : Prop :=
  ∃ (m : ℕ) (A : Fin m → NSEq.AlgEqGt (Fbar p) n (Fin s)) (P : Fin m →
      NSEq.AlgEqGt (Fbar p) n Φ)
    (h : MvPolynomial (Fin s) (Fbar p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ wtLE p _ _ 1 e ∧ ExistsMemWtLEOptionEq 𝓜 𝒞 p n c b D e (P i)) ∧
    ∀ (S : Type) [CommRing S] [Algebra (Fbar p) S] T Θ (v : WittPt p Φ S), Struct2 𝓜 p c T Θ v →
      ev (Fbar p) _ T (inclOf p (fun _ : Fin s => n) _ h) = ∑ i,
          ev (Fbar p) _ T (A i) * ev (Fbar p) _ v (P i)
end AtPrime

def AndAnd (g : ℕ) {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ Unit)
    (I : Ideal (MvPolynomial γ ℤ)) :
    Prop := CommRingImpFin 𝓜 I ∧ ExistsCommRingImp 𝓜 I ∧ NSAddCardAdd.AddCardAdd g 𝓜

variable (a : ℕ) (G : ℕ → ℕ)

def FintypeMvPolynomialUnitImpZero : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 :
    NSEq.MvPolynomialFinPolynomial γ s Φ Unit) I
  (n g : ℕ), AndAnd g 𝓜 I → 0 < n → n ≤ a → ∃ E ≤ G g,
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (Fbar p)), MemAevalEq I c →
      ∀ P ∈ wtLE p
          (fun _ : Φ => n) (Fbar p) 1 g, ∃ A : Fin 𝓜.W.natDegree →
              NSEq.AlgEqGt (Fbar p) n (Fin s),
          (∀ j, A j ∈ wtLE p _ _ 1 (G g)) ∧
              ∀ (S : Type) [CommRing S] [Algebra (Fbar p) S] T Θ (v : WittPt p Φ S),
        Struct2 𝓜 p c T Θ v →
        (field3 (fun g => WittVector.map (algebraMap (Fbar p) S) (c g)) T 𝓜.dl).coeff
          0 ^ (E * p ^ (n - 1)) * ev (Fbar p) _ v P = ∑ j, ev (Fbar p) _ T (A j) * Θ.coeff 0 ^ (j : ℕ)

def FintypeMvPolynomialUnitCommRingImp : Prop := ∀ (γ Φ η : Type) [Fintype η] (s : ℕ) (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ
    Unit) I,
  CommRingImpFin 𝓜 I → ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (Fbar p))
    (P : NSEq.AlgEqGt (Fbar p) n (Φ ⊕ η ⊕ η)), MemAevalEq I c → 0 < n → (∀ (Ω :
        Type) [Field Ω]
      [Algebra (Fbar p) Ω] T Θ (v : WittPt p Φ Ω) (u : η → (WittVector p Ω)ˣ), Struct2 𝓜 p c T Θ v →
      Function.Injective (ev (Fbar p) (fun _ : Fin s => n) T) → ev (Fbar p) _
      (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0) →
    ∀ (S : Type) [CommRing S] [Algebra (Fbar p) S] T Θ (v : WittPt p Φ S) (u : η → (WittVector p S)ˣ),
      Struct2 𝓜 p c T Θ v → ev (Fbar p) _
          (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p S)ˣ))) P = 0

def Imp9 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : NSEq.MvPolynomialFinPolynomial γ
    s Φ Unit) I
  (n g : ℕ), AndAnd g 𝓜 I → 0 < n → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (Fbar p)),
    MemAevalEq I c → ∃ (m : ℕ) (Ω : Fin m → Type) (_ : ∀ i, Field (Ω i))
        (_ : ∀ i, Algebra (Fbar p) (Ω i)) (T : ∀ i, WittPt p (Fin s) (Ω i))
      (Θ : ∀ i, WittVector p (Ω i)) (v : ∀ i, WittPt p Φ (Ω i)) (Γ : Fin m → MvPolynomial Φ (Fbar p)),
      (∀ i, Struct2 𝓜 p c (T i) (Θ i) (v i) ∧
        Function.Injective (ev (Fbar p) (fun _ : Fin s => n) (T i)) ∧ (Γ i).totalDegree ≤ 2 * g ∧ ∀ j,
        aeval (fun f => (v j f).coeff 0) (Γ i) ≠ 0 ↔ i = j) ∧
      ∀ (Ω' : Type) [Field Ω'] [Algebra (Fbar p) Ω'] T' field60 (v' : WittPt p Φ Ω'),
        Struct2 𝓜 p c T' field60 v' → Function.Injective (ev (Fbar p) (fun _ : Fin s => n) T') →
        ∃ (i : Fin m) (χ : Ω i →ₐ[Fbar p] Ω'), ∀ f, ∀ j < n, χ ((v i f).coeff j) = (v' f).coeff j

def FintypeMvPolynomialUnit2 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] (s : ℕ)
    (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ Unit) I
  (𝒞 : ImpOptionImp Φ η ψ ζ) (n g k b : ℕ), AndAnd g 𝓜 I → 0 < n →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (Fbar p)), MemAevalEq I c →
      FieldAlgebraFbarWittPtStruct 𝓜 𝒞 p n c k → ∃ P ∈ wtLE p (fun _ : Φ => n) (Fbar p) 1 (b * k + 2 * g : ℕ),
          FieldAlgebraFbar 𝓜 p n c P ∧ ExistsMemWtLEOptionEq 𝓜 𝒞 p n c b (2 * g) (b * k + 2 * g) P

def FintypeMvPolynomialUnit3 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ
    Unit) I
  (n g : ℕ), AndAnd g 𝓜 I → 0 < n → n ≤ a → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (Fbar p)),
    MemAevalEq I c → ∀ P ∈ wtLE p (fun _ : Φ => n) (Fbar p) 1 g, FieldAlgebraFbar 𝓜 p n c P →
      ∃ N ∈ wtLE p (fun _ : Fin s => n) (Fbar p) 1 (G g),
        ∃ P' ∈ wtLE p (fun _ : Φ => n) (Fbar p) 1 (G g), N ≠ 0 ∧
          ∀ (S : Type) [CommRing S] [Algebra (Fbar p) S] T Θ (v : WittPt p Φ S), Struct2 𝓜 p c T Θ v →
              ev (Fbar p) _ T N = ev (Fbar p) _ v P * ev (Fbar p) _ v P'

def FintypeMvPolynomialUnit : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : NSEq.MvPolynomialFinPolynomial
    γ s Φ Unit) I
  (n t g : ℕ), AndAnd g 𝓜 I → 0 < n → ∃ D' ≤ G (g + n + t),
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (Fbar p)), MemAevalEq I c → ∃ Δ :
      (Mon fun _ : Fin s => n) → NSEq.AlgEqGt (Fbar p) n Φ →
          NSEq.AlgEqGt (Fbar p) n Φ, ∀ J, wdeg p 1 J ≤ t →
          (∀ (k : ℕ) P, P ∈ wtLE p _ _ 1 k → Δ J P ∈ wtLE p _ _ 1 (k + D' : ℕ)) ∧
      (∀ (η ψ ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : ImpOptionImp Φ η ψ ζ) (b E k : ℕ) P,
        ExistsMemWtLEOptionEq 𝓜 𝒞 p n c b E k P → ExistsMemWtLEOptionEq 𝓜 𝒞 p n c b (E + D') (k + D') (Δ J P)) ∧
      ∀ (N : NSEq.AlgEqGt (Fbar p) n (Fin s)) P P',
          (∀ (S : Type) [CommRing S] [Algebra (Fbar p) S] T Θ (v : WittPt p Φ S), Struct2 𝓜 p c T Θ v →
              ev (Fbar p) _ T N = ev (Fbar p) _ v P * ev (Fbar p) _ v P') →
        ∀ (S : Type) [CommRing S] [Algebra (Fbar p) S] T Θ (v : WittPt p Φ S), Struct2 𝓜 p c T Θ v →
          ev (Fbar p) _ T (D p _ J N) =
            ∑ q ∈ Finset.HasAntidiagonal.antidiagonal J,
                ev (Fbar p) _ v (Δ q.1 P) * ev (Fbar p) _ v (Δ q.2 P')

def FintypeMvPolynomialUnitImpOptionImp : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η]
    [Fintype ζ] (s : ℕ)
  (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ Unit) I (𝒞 : ImpOptionImp Φ η ψ ζ) (n g : ℕ), AndAnd g 𝓜 I → 0 < n → n +
      s ≤ a → ∃ D ≤
    G g, ∀ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], G (g + b) < p → ∀ c : γ → WittVector p (Fbar p),
      MemAevalEq I c → FieldAlgebraFbarWittPtStruct 𝓜 𝒞 p n c g → ExistsFinImpFbarFin 𝓜 𝒞 p n c b D (G (g + b))

def FintypeMvPolynomialUnit4 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ]
    [Fintype ζ] (s : ℕ)
  (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ Unit) (𝒞 : ImpOptionImp Φ η ψ ζ) (b D g : ℕ),
      NSAddCardAdd.AddCardAdd g 𝓜 → 𝒞.Pred13 g →
      b + D ≤ g →
  ∃ 𝒜 : MvPolynomialPolynomialMvPolynomial γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ), NSAddCardAdd.Bounded2AndNatDegree
      (G g) 𝒜 ∧
    (∀ I, CommRingImpFin 𝓜 I → 𝒜.FieldImpMemAeval I) ∧ (∀ (p : ℕ) [Fact p.Prime] (n e : ℕ)
      (c : γ → WittVector p (Fbar p)), ExistsFinImpFbarFin 𝓜 𝒞 p n c b D e → ExistsFinImpAlgFbar 𝒜 p n e e c) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : η → Fˣ),
      NSAlgAlgEq.IsUnitFieldAnd 𝓜 c t ϑ v → let x : Fin s ⊕ η → F := Sum.elim t fun j => u j
      field3 c x 𝒜.D ≠ 0 ∧ field8 c x ϑ 𝒜.W = 0 ∧
        (∀ f i, field8 c x ϑ (𝒜.z f i) / field3 c x 𝒜.D = 𝒞.elimOneEqGtElim 𝓜.inv v u f
            i) ∧
        ∀ f, field8 c x ϑ (𝒜.β f) / field3 c x 𝒜.D = 𝒞.mulOnePow b D v u f

def FintypeMvPolynomialUnit5 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ]
    [Fintype ζ] (s : ℕ)
  (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ Unit) I (𝒞 : ImpOptionImp Φ η ψ ζ) (n g Q : ℕ), AndAnd g 𝓜 I → 𝒞.Pred13 g
      →
      0 < s → 0 < n →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, MemAevalEq I c → FieldAlgebraFbarWittPtStruct 𝓜 𝒞 p n c g) →
  ∀ (F : Type) [Field F] [NumberField F], n + s + finrank ℚ F ≤ a →
      ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (v : Φ → F) (u : η → Fˣ) (f₀ : InfinitePlace F → ψ) (f₁ : FinitePlace F → ψ),
    (Q + 2) ^ G g * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, (Q + 2) ^ G g * ht (c j) ≤ J) →
        MemAevalEq I c →
    NSAlgAlgEq.IsUnitFieldAnd 𝓜 c t ϑ v → (∀ f, ht (v f) ≤ g * J) → (∀ j, ht (u j : F) ≤ g *
        J) →
    (∀ (w : InfinitePlace F) i, w (𝒞.fn22 v u (f₀ w) i) ≤ 1) →
    (∀ (w : FinitePlace F) i, w (𝒞.fn22 v u (f₁ w) i) ≤ 1) →
    J ≤ g * ExplicitBounds2.subSumInfinitePlace (𝒞.mul2 v u) f₀ f₁ → ExistsMvPolynomialNeZeroAnd (G g) (J / (Q + 1)) t

def PredImpLeImpImpFintypeMv : Prop := ∀ a G G', Pred28 a G G' → LeImpExistsLeAdd a G → FintypeMvPolynomialUnitImpZero a G'
def ImpFintypeMvImp : Prop := Imp9 → FintypeMvPolynomialUnitCommRingImp → FintypeMvPolynomialUnit2
def PredImpFintypeMvImpFintypeMv : Prop := ∀ a G G', Pred28 a G G' → FintypeMvPolynomialUnitImpZero a G → FintypeMvPolynomialUnit3 a G'
def FactPrimeImpPred : Prop := NSAlgAlgEq.FactPrimeField28 → ∀ a G G', Pred28 a G G' →
    NSAddCardAdd.FintypeMvPolynomialIdealMvPolynomialImp G →
    FintypeMvPolynomialUnit G'
def FintypeMvImpPred : Prop := FintypeMvPolynomialUnit2 → ∀ a G G', Pred28 a G G' → FintypeMvPolynomialUnitImpZero a G →
  FintypeMvPolynomialUnit3 a G → FintypeMvPolynomialUnit G → AddLeImp a G → FintypeMvPolynomialUnitImpOptionImp a G'
def PredImpFintypeMv : Prop := ∀ a G G', Pred28 a G G' → FintypeMvPolynomialUnitImpOptionImp a G →
  FintypeMvPolynomialUnit4 G → (FintypeMvPolynomialIdeal2 a G fun _ => True) → FintypeMvPolynomialUnit5 a G'

end ExplicitBounds2.NS393.Zero4
