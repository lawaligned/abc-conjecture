import Arithmetic.AuxPoly.MemSupportWeight
import Arithmetic.AuxPoly.Defs

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.AuxPoly
open CoreLib.JetTheory.Jet

def MemVarTConstDep {r n : ℕ} (S : Set (VarT (constDep r n))) : Prop :=
  ∀ v ∈ S, ∀ u : VarT (constDep r n), u.1.1 = v.1.1 → u.1.2 ≤ v.1.2 → u ∈ S

def ExistsMemNe {K : Type} [Field K] {r n : ℕ} (J : Ideal (Alg K (constDep r n))) (S : Set (VarT (constDep r n))) : Prop :=
  ∃ R ∈ J, R ≠ 0 ∧ R ∈ supported K S

def WdegOneLe (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} (q : Ideal (Alg K (constDep r n))) (θ : ℝ)
    (F : Alg K (constDep r n)) : Prop := ∀ I, wdeg p 1 I ≤ θ → D p K I F ∈ q

def FactPrimeFieldSetVarT : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (VarT (constDep r n))), MemVarTConstDep S →
    ∀ I, ∀ F ∈ supported K S, D p K I F ∈ supported K S

def FactPrimeField34 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (VarT (constDep r n))), MemVarTConstDep S →
    ∃ τ : Alg K (constDep r n) →ₐ[K] MvPolynomial {v // v ∉ S} (Alg K (constDep r n)),
      Struct5 (fun v => p ^ v.1.2) (Function.Embedding.subtype (· ∉ S)) τ ∧
      ∀ Q β, (τ Q).coeff β = D p K (β.mapDomain Subtype.val) Q

def FactPrimeFieldInfiniteSet : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (r m : ℕ) (S : Set (VarT (constDep r (m + 1))))
    (Q : Alg K (constDep r (m + 1))) (c : ℝ) (γ δ e : ℕ), MemVarTConstDep S → Q ∈ wtLE p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
    ExistsMemNe (spanAbsExistsMonDep p c Q) S → ∃ (ρ : ℕ) (R : Alg K (constDep r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K S ∧
      R ∈ spanAbsExistsMonDep p (c + δ) Q ^ ρ ∧ R ∈ wtLE p _ K 1 (γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * ρ : ℕ)

def FactPrimeFieldIdealAlg : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (q : Ideal (Alg K (constDep r n))) (Q R : Alg K (constDep r n))
    (c δ : ℝ) (ρ : ℕ), 0 < ρ → spanAbsExistsMonDep p (c + δ) Q ≤ q → R ∈ spanAbsExistsMonDep p c Q ^ ρ → WdegOneLe p q (ρ * δ) R

def CommRingIsDomainImp : Prop :=
  ∀ (σ A : Type) [CommRing A] [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A), ∀ a ∈ F.support, ∀ b ∈ G.support,
    (∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b) ∧
      ∃ c ∈ (F * G).support, weight w a + weight w b ≤ weight w c

def FactPrimeField31 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (q : Ideal (Alg K (constDep r n))) (R : Alg K (constDep r n)) (θ : ℝ),
    q.IsPrime → R ≠ 0 → R ∈ wtLE p _ K 1 (p * θ) → WdegOneLe p q θ R →
    ∃ F, Irreducible F ∧ F ∣ R ∧ ∀ a ∈ F.support, WdegOneLe p q (wdeg p 1 a / p) F

def FactPrimeField24 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r n : ℕ) (F : Alg K (constDep r n)),
    Irreducible F → ∃ v : VarT (constDep r n), v.1.2 = 0 ∧ D p K (single v 1) F ≠ 0

def FactPrimeField32 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ)
    (S : Set (VarT (constDep r (m + 1)))) (y : VarT (constDep r (m + 1))) (Q : Alg K (constDep r (m + 1))) (c : ℝ) (γ δ e : ℕ),
    MemVarTConstDep S → y.1.2 ≠ 0 → Q ∈ wtLE p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
    Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p → ExistsMemNe (spanAbsExistsMonDep p c Q) S → ExistsMemNe (spanAbsExistsMonDep p (c + 2 * δ) Q) (S \ {y})

def FactPrimeField21 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ) (Q : Alg K (constDep r (m + 1)))
    (γ δ e : ℕ), Q ≠ 0 → Q ∈ wtLE p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ → (r * m).factorial * e ^ (r * m) ≤ p →
    ∃ (ρ : ℕ) (R : Alg K (constDep r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K {v | v.1.2 = 0} ∧
      R ∈ spanAbsExistsMonDep p ((2 * (r * m) + 1) * δ) Q ^ ρ ∧ R ∈ wtLE p _ K 1 (γ * (r * m).factorial * e ^ (r * m) * ρ : ℕ)

def Field2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ) (G : Alg K (constDep r (m + 1))) (γ : ℝ), G ≠ 0 →
    G ∈ supported K {v | v.1.2 = 0} → G ∈ wtEq p _ K 1 γ →
    ∃ (I : Mon (constDep r (m + 1))) (h : MvPolynomial (Fin r) K) (δ : ℕ), wdeg p 1 I ≤ r ∧ h ≠ 0 ∧ h.IsHomogeneous δ ∧
      (δ : ℝ) ≤ γ ∧ inclOf p _ K h = D p K I G

def FactPrimeFieldCharPAlg : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m B : ℕ) (θ : ℝ) (R : Alg K (constDep 1 (m + 1))), B < p →
    0 ≤ θ → R ∈ supported K {v | v.1.2 = 0} → R ∈ wtLE p _ K 1 (B * θ) →
    (∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → R ∈ vanishAt _ K (intPt p K ω) 1 θ) → R = 0

def oneDef {d n : ℕ} (l : Fin d) (v : VarT (constDep 1 n)) : VarT (constDep d n) := ⟨(l, v.1.2), v.2⟩

def FactPrimeFieldFinMon : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d n : ℕ) (l : Fin d) (b : Mon (constDep d n)),
    (∀ v ∈ b.support, v.1.1 ≠ l) → ∃ c : Alg K (constDep d n) →ₗ[K] Alg K (constDep 1 n),
      (∀ Q I, (c Q).coeff I = Q.coeff (b + Finsupp.mapDomain (oneDef l) I)) ∧
      ∀ (Q : Alg K (constDep d n)) (z : ℤ), c (translate _ K (intPt p K (Pi.single l z)) Q) = translate _ K (intPt p K fun _ => z) (c Q)

def FactPrimeField35 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p], AlgConstDepAdd p K

def FintypeFieldImpFactPrime : Prop := FintypeFieldInfinite → FactPrimeField34 → FactPrimeFieldInfiniteSet
def CommRingImpFactPrime : Prop := CommRingIsDomainImp → FactPrimeField31
def FactPrimeImpFieldSet : Prop := FactPrimeFieldSetVarT → FieldSetMvPolynomial → FintypeFieldSet → CommRingIsDomainImp → FactPrimeFieldInfiniteSet →
  FactPrimeFieldIdealAlg → FactPrimeField31 → FactPrimeField24 → FactPrimeField32
def FactPrimeImpFactPrime7 : Prop := FactPrimeFieldInfiniteSet → FactPrimeField32 → FactPrimeField21
def FactPrimeImpFactPrime8 : Prop := FactPrimeField21 → FactPrimeFieldIdealAlg → FactPrimeFieldCharPAlg → FactPrimeLtImpField 1
def FactPrimeImpFactPrimeOneImp : Prop := FactPrimeFieldFinMon → FactPrimeLtImpField 1 → ∀ d, FactPrimeLtImpField d
def Imp11 : Prop := (∀ d, FactPrimeLtImpField d) → FactPrimeLt fn259
def FactPrimeImpFactPrimeImpField : Prop := FactPrimeField21 → FactPrimeFintype → Field2 → FactPrimeField35
def FactPrimeImpFactPrimeTheoremDep : Prop := FactPrimeField35 → FactPrimeFieldCharPDef

theorem factPrime_and_factPrime (dep : FieldFintypePolynomial) (p3 : Pred32) (rem : FintypeCommRingImp) (wt : FintypeFieldImp)
    (dvd : FieldSetMvPolynomial) (two : FintypeFieldSet) (mon : FieldFintypeImpPredImpFintypeField) (det : FintypeCommImpFintypeField) (red : FieldFintypeImpPred)
    (f3 : FintypeImpFactPrime) (field2 : FactPrimeFieldSetVarT) (f4 : FactPrimeField34) (pow : FintypeFieldImpFactPrime) (f5 : FactPrimeFieldIdealAlg)
    (ext : CommRingIsDomainImp) (c3 : CommRingImpFactPrime) (f6 : FactPrimeField24) (f7 : FactPrimeImpFieldSet) (f8 : FactPrimeImpFactPrime7)
    (low : Field2) (f9 : FactPrimeFieldCharPAlg) (f10 : FactPrimeFieldFinMon) (g₁ : FactPrimeImpFactPrime8) (Sec26 : FactPrimeImpFactPrimeOneImp) (i1 : Imp11)
    (fieldMulEq : FactPrimeImpFactPrimeImpField) (el : FactPrimeImpFactPrimeTheoremDep) :
    FactPrimeLt fn259 ∧ FactPrimeFieldCharPDef :=
  have hp := pow (det rem wt dvd (mon dep p3)) f4
  have hz := f8 hp (f7 field2 dvd two ext hp f5 (c3 ext) f6)
  have he := el (fieldMulEq hz (f3 (red dep p3)) low)
  ⟨i1 (Sec26 f10 (g₁ hz f5 f9)), he⟩

end Arithmetic2.AuxPoly
