import Arithmetic.ExplicitBounds.NSEq.AlgEqGt
import Arithmetic.ExplicitBounds.NSDominates.FactPrimeLt

noncomputable section

namespace ExplicitBounds2.NSAlgAlgEq
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

def IsUnitFieldAnd {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) (c : γ →
    S)
    (T : Fin s → S) (Θ : S) (v : Φ → S) : Prop :=
  IsUnit (field3 c T 𝓜.dl) ∧ field8 c T Θ 𝓜.W = 0 ∧
    ∀ f, field3 c T 𝓜.dl * v f = field8 c T Θ (𝓜.el f)

def FactPrimeCommRingFintypeDecidableEq : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν] [Fintype κ] [DecidableEq κ]
    (Φ : NSAux32.RFiltration S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
    (∀ i a, NSAux32.LeCoeffMemMulPow Φ c m ((N i).coeff a)) →
    (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
      ∃ η : WittPt p ν (Alg S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
        (η i).coeff j ∈ wtGE p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
        (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (pdeg p J k : ℤ))) ∧
        (η i - eval₂ (WittVector.map C) (Sum.elim η (genPt p _ S)) (N i)).coeff j ∈ wtGE p _ S 1 t

def FactPrimeCommRingCharPPolynomial : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
    (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → NSEq.LtCoeffEq n (g.eval θ) 0
        →
    IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ NSEq.LtCoeffEq n
        θ' θ

def FactPrimeField28 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ] (n k : ℕ)
    (R : NSEq.AlgEqGt K n ζ), 0 < n → R ∈ wtLE p _ K 1 k → ∃ R' : NSEq.AlgEqGt K
        n (Option ζ),
      R' ∈ wtEq p _ K 1 (n * k : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : WittPt p ζ S),
        ev K _ (fun o : Option ζ => o.elim 1 y * x) R' =
          (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def FintypeMvPolynomialIdeal3 : Prop :=
  ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) (I : Ideal (MvPolynomial γ
      ℤ)),
    CommRingImpFin 𝓜 I → ExistsCommRingImp 𝓜 I → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type)
        [Field K]
      [CharP K p] (n t : ℕ) (c : γ → WittVector p K), 0 < n → MemAevalEq I c →
      ∃ ρ : WittPt p Φ (Alg (NSEq.AlgEqGt K n Φ) fun _ : Fin s => n),
        (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
          ∀ J, ((ρ f).coeff j).coeff J ∈ wtLE p _ K 1 (N * wdeg p 1 J)) ∧
        ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : WittPt p (Fin s) A) (Θ : WittVector p A)
          (v : WittPt p Φ A),
          IsUnitFieldAnd 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
          (∀ J : Mon fun _ : Fin s => n, t ≤ wdeg p 1 J → ev K _ ε (monomial J 1) = 0) →
          ∃ (field60 : WittVector p A) (v' : WittPt p Φ A),
            IsUnitFieldAnd 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) field60 v' ∧
            ∀ f, NSEq.LtCoeffEq n (v' f) (v f *
              (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2)
                (ρ f)))

def Imp6 : Prop :=
  ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) (I : Ideal (MvPolynomial γ
      ℤ)),
    CommRingImpFin 𝓜 I → ExistsCommRingImp 𝓜 I → ∀ n : ℕ, 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ c : γ → WittVector p (ModP.Fbar p), MemAevalEq I c →
      ∀ Q₀ : NSEq.AlgEqGt (ModP.Fbar p) n (Fin s), Q₀ ≠ 0 → Q₀ ∈ wtLE p _ _ 1 k →
        ∃ (m : ℕ) (Q A : Fin m → NSEq.AlgEqGt (ModP.Fbar p) n (Fin s))
          (h : MvPolynomial (Fin s) (ModP.Fbar p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
          inclOf p _ _ h = ∑ i, A i * Q i ∧
          ∀ i, A i ∈ wtLE p _ _ 1 e ∧ ∀ (κ : NSDominates.Fin3 Φ B s) (l E : ℕ) R₀, R₀ ∈ wtLE p _ _ 1 k
              →
            κ.Covec 𝓜 l E p n c Q₀ R₀ →
            ∃ R, R ∈ wtLE p _ _ 1 e ∧
              NSDominates.Fin3.Covec 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

end ExplicitBounds2.NSAlgAlgEq
