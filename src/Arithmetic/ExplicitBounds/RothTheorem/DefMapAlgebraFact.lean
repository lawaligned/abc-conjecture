import Arithmetic.Roth.MulLogAdd
import Arithmetic.ExplicitBounds.RothTheorem.Defs

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

abbrev defMapAlgebraFact (n : ℕ) : Fin 2 → ℕ := fun _ => n

def mapAlgebraMapFbar (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (ModP.Fbar p)) :
    WittVector p (Alg (ModP.Fbar p) (defMapAlgebraFact n)) :=
  WittVector.map (algebraMap (ModP.Fbar p) (Alg (ModP.Fbar p) (defMapAlgebraFact n))) α * genPt p (defMapAlgebraFact n)
      (ModP.Fbar p) 0 +
    WittVector.map (algebraMap (ModP.Fbar p) (Alg (ModP.Fbar p) (defMapAlgebraFact n))) β * genPt p (defMapAlgebraFact n)
        (ModP.Fbar p) 1

def aevalGenPtFbar (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) : WittVector p
    (Alg (ModP.Fbar p) (defMapAlgebraFact n)) :=
  aeval (genPt p (defMapAlgebraFact n) (ModP.Fbar p)) F

def spanWtGEUnit {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (dep : ι → ℕ) (n : ℕ)
    (f : WittVector p (Alg K dep)) (t : ℝ) : Ideal (Alg K dep) :=
  Ideal.span
      ((wtGE p (fun _ : Unit => n) K 1 t).map
      (ev K (fun _ : Unit => n) (fun _ => f)).toLinearMap : Set (Alg K dep))

def renameEqGtCastSuccOne (p : ℕ) [Fact p.Prime] (n : ℕ) : Alg (ModP.Fbar p)
    (defMapAlgebraFact n) →ₐ[ModP.Fbar p] Alg (ModP.Fbar p) (fun _ : Fin 3 => n) :=
  rename fun v => (⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : VarT (fun _ : Fin 3 => n))

def aevalGenPtFin (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    WittPt p Unit (Alg (ModP.Fbar p) fun _ : Fin 3 => n) :=
  fun j => aeval (genPt p (fun _ : Fin 3 => n) (ModP.Fbar p)) (subRenameCastSucc F j)

def MvPolynomialFinOne : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → IsHomogeneousAndSquarefree d F → evalDefMvPolynomial F 1 0 ≠ 0 →
    ∃ D : ℤ, D ≠ 0 ∧ Arithmetic2.logPlus D ≤ (2 * d) ^ 3 * (1 + Real.log (fn205 F)) ∧ ∀ (p : ℕ) [Fact p.Prime], ¬
        (p : ℤ) ∣ D →
      ¬ (p : ℤ) ∣ evalDefMvPolynomial F 1 0 ∧ Squarefree (MvPolynomial.map (Int.castRingHom (ModP.Fbar p)) F)

def FactPrimeMvPolynomial : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → F.IsHomogeneous d →
    ¬ (p : ℤ) ∣ evalDefMvPolynomial F 1 0 → Squarefree (MvPolynomial.map (Int.castRingHom (ModP.Fbar p)) F) →
    ∃ α β : Fin d → WittVector p (ModP.Fbar p),
        (∀ j < n, (aevalGenPtFbar p n F).coeff j = (∏ i, mapAlgebraMapFbar p n (α i) (β i)).coeff j) ∧
      (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j →
          (α i * β j - α j * β i).coeff 0 ≠ 0

def FactPrimeFinImpWittVector (n d e ν : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (α β : Fin d → WittVector p (ModP.Fbar p)),
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
    ∃ Q : Alg (ModP.Fbar p) (defMapAlgebraFact n), Q ≠ 0 ∧ Q ∈ wtEq p (defMapAlgebraFact n) (ModP.Fbar p) 1 e ∧
      ∀ i, Q ∈ spanWtGEUnit p (ModP.Fbar p) (defMapAlgebraFact n) n (mapAlgebraMapFbar p n (α i) (β i)) ν

def OneLeImpZeroLt : Prop :=
  ∀ n d e ν : ℕ, 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * sumMemRangeMulSub n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
        FactPrimeFinImpWittVector n d e ν

def LamOneLe : Prop :=
  ∀ (n d e ν : ℕ) (lam : ℝ), 1 ≤ n → 0 < e → 0 ≤ lam →
    (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n) →
        FactPrimeFinImpWittVector n d e ν

def FactPrimeFin : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t : ℕ) (α β : Fin d → WittVector p (ModP.Fbar p))
    (Q : Alg (ModP.Fbar p) (defMapAlgebraFact n)) (E : ℝ), 1 ≤ n → 1 ≤ d →
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
        (∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0) →
    Q ∈ wtEq p (defMapAlgebraFact n) (ModP.Fbar p) 1 E →
    (∀ i, Q ∈ spanWtGEUnit p (ModP.Fbar p) (defMapAlgebraFact n) n (mapAlgebraMapFbar p n (α i) (β i)) t) →
    inclOf p (defMapAlgebraFact n) (ModP.Fbar p) (X 1) ^ ((d - 1) * (n + 2) * (t + 1)) * Q ∈
      spanWtGEUnit p (ModP.Fbar p) (defMapAlgebraFact n) n (∏ i, mapAlgebraMapFbar p n (α i) (β i)) t

def FactPrimeWittVectorFbarAlg : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (ModP.Fbar p))
      (Q : Alg (ModP.Fbar p) (defMapAlgebraFact n))
    (ν c : ℝ) (I : Mon (defMapAlgebraFact n)), Q ∈ spanWtGEUnit p (ModP.Fbar p) (defMapAlgebraFact n) n (mapAlgebraMapFbar p n α β) ν →
        wdeg p 1 I ≤ c →
    D p (ModP.Fbar p) I Q ∈ spanWtGEUnit p (ModP.Fbar p) (defMapAlgebraFact n) n (mapAlgebraMapFbar p n α β) (ν - c)

def FactPrimeImp : Prop :=
  ∀ (n N₁ : ℕ) (p : ℕ) [Fact p.Prime], 1 ≤ n → addPowMulAddDef (2 * (n - 1)) N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] (Q : Alg K (defMapAlgebraFact n)) (γ : ℝ), Q ≠ 0 →
        Q ∈ wtEq p (defMapAlgebraFact n) K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
        δ ≤ addPowMulAddDef (2 * (n - 1)) N₁ ∧ inclOf p (defMapAlgebraFact n) K h ∈ spanAbsExistsMonDep p (4 * n - 1) Q

def FieldMvPolynomialFin : Prop :=
  ∀ (K : Type) [Field K] (h : MvPolynomial (Fin 2) K) (δ H : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ H →
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 1 ^ (3 * H)) ∧
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 0 ^ (3 * H))

def FactPrimeMvPolynomialFinAlg : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t : ℕ) (F : MvPolynomial (Fin 2) ℤ)
      (A : Alg (ModP.Fbar p) (defMapAlgebraFact n))
    (E κ lam s : ℝ) (τ : Fin 3 → ℝ), 1 ≤ n → F.IsHomogeneous d → A ∈ wtEq p (defMapAlgebraFact n)
        (ModP.Fbar p) 1 E →
    E ≤ k → A ∈ spanWtGEUnit p (ModP.Fbar p) (defMapAlgebraFact n) n (aevalGenPtFbar p n F) t → 0 ≤ κ → 0 ≤ lam → 0 ≤ s →
    0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 → τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤
        (d * (1 + s) - κ) * lam →
    ∃ P ∈ wtLE p (fun _ : Fin 3 => n) (ModP.Fbar p) 1 k ⊓
        wtLE p (fun _ : Fin 3 => n) (ModP.Fbar p) τ (lam * ((1 + s) * E - κ * ((t : ℝ) - 1))),
      renameEqGtCastSuccOne p n A - P ∈ relSpan p (ModP.Fbar p) n k (aevalGenPtFin p n F) * wtLE p
          (fun _ : Fin 3 => n) (ModP.Fbar p) 1 E

def FactPrimeMvPolynomialFinOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬
      (p : ℤ) ∣ x * y →
    ev (ModP.Fbar p) (fun _ : Fin 3 => n) (intPt p (ModP.Fbar p) (evalDefDefFact F x y))
      (inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p) (X 0 * X 1) ^ (2 * H)) ≠ 0

def OneLeImp : Prop :=
  ∀ (n : ℕ) (c s : ℝ), 1 ≤ n → 0 ≤ c → c ≤ 1 → 0 ≤ s → s ≤ 1 / 2 → sumMemRangeMulSub n (c * s) ≤ c
      * sumMemRangeMulSub n s

def OneLeAndAddMul (n d k K h e t₀ ν : ℕ) : Prop :=
  1 ≤ n ∧ t₀ + 4 * n ≤ ν + 1 ∧ (d - 1) * (n + 2) * (t₀ + 1) ≤ K ∧
    addPowMulAddDef (2 * (n - 1)) e + K + 4 * n ≤ h ∧
    5 * h + e ≤ k ∧ (2 * d) ^ 3 ≤ k

def OneLeImpLe : Prop :=
  OneLeImp → ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, LeAndMulSumMemOne n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ, OneLeAnd n d (mulAddPowAdd n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
        OneLeAndAddMul n d (mulAddPowAdd n d t) K h e t₀ ν ∧
      0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * sumMemRangeMulSub n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

def LeImpLe4 : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, LeAndMul n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ), OneLeAnd n d (mulAddPowAdd n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      OneLeAndAddMul n d (mulAddPowAdd n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

def MvPolynomialImpFactPrime : Prop :=
  MvPolynomialFinOne → FactPrimeMvPolynomial → FactPrimeFin → FactPrimeWittVectorFbarAlg →
      FactPrimeImp → FieldMvPolynomialFin → FactPrimeMvPolynomialFinAlg → FactPrimeMvPolynomialFinOne →
    ∀ (n d k K h e t₀ ν : ℕ) (κ : ℝ), 3 ≤ d → 0 ≤ κ → OneLeAndAddMul n d k K h e t₀ ν →
        FactPrimeFinImpWittVector n d e ν →
      MvPolynomialFinIsHomogeneousImpEvalDef n d k K h e t₀ κ

theorem leImp_mulAdd_leAnd (hC : OneLeImp) (hP : OneLeImpLe) (h5 :
    OneLeImpZeroLt)
    (hA : MvPolynomialImpFactPrime) (h1 : MvPolynomialFinOne)
    (h2 : FactPrimeMvPolynomial) (h4 : FactPrimeFin) (f3 : FactPrimeWittVectorFbarAlg)
        (h7 : FactPrimeImp) (f4 : FieldMvPolynomialFin) (f5 : FactPrimeMvPolynomialFinAlg)
    (f6 : FactPrimeMvPolynomialFinOne) : LeImpLe mulAddPowAdd LeAndMulSumMemOne := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 f3 h7 f4 f5 f6 n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν hA'.1 he hν hc)⟩

theorem leImp_mulAdd_leAnd2 (hP : LeImpLe4) (h5 :
    LamOneLe)
    (hA : MvPolynomialImpFactPrime) (h1 : MvPolynomialFinOne) (h2 : FactPrimeMvPolynomial)
    (h4 : FactPrimeFin) (f3 : FactPrimeWittVectorFbarAlg) (h7 : FactPrimeImp)
        (f4 : FieldMvPolynomialFin) (f5 : FactPrimeMvPolynomialFinAlg) (f6 : FactPrimeMvPolynomialFinOne) :
    LeImpLe mulAddPowAdd LeAndMul := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 f3 h7 f4 f5 f6 n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν lam hA'.1 he hl hc)⟩

end ExplicitBounds2.RothTheorem2
