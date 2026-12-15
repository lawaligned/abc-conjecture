import Arithmetic.DimCount.Statement
import Arithmetic.AbcStatement.Radical
import Arithmetic.Criterion
import Arithmetic.CoreLib.JetTheory.FinrankSubFinrank
import Arithmetic.CoreLib.JetTheory.NumAtoms
import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace Arithmetic2.AbcSetup
open CoreLib.JetTheory.Jet
open CoreLib.ModP (Fbar)

abbrev AbcVars (r : ℕ) : Type := Fin 2 ⊕ Fin 3 ⊕ Fin 3 × Fin r
abbrev Place2 (r : ℕ) : Type := Fin 3 × Fin r ⊕ Fin 2

def linForm (r : ℕ) : Fin 3 → MvPolynomial (AbcVars r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)]
def factorRel (r : ℕ) (v : Fin 3) : MvPolynomial (AbcVars r) ℤ :=
  linForm r v - X (.inr (.inl v)) * ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1)
def fam (r : ℕ) : ℕ → Place2 r → MvPolynomial (AbcVars r) ℤ
  | 0, .inl x => X (.inr (.inr x))
  | _ + 1, .inr i => linForm r i.succ
  | _, _ => 1
def exponents (r m D κ : ℕ) : ℕ → Place2 r → ℕ
  | 0, .inl x => (x.2 : ℕ) * D - 4 * (m + 1) ^ 2 * ((x.2 : ℕ) + 1)
  | _ + 1, .inr _ => 3 * κ + 2
  | _, _ => 0
def thresholds {r : ℕ} (D N κ : ℕ) (τ : AbcVars r → ℝ) : ℕ → ℝ
  | 0 => (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
  | _ + 1 => (2 * κ + 1) / 2
def sizeBound (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def auxSpace (D N : ℕ) : Submodule K (Alg K (constDep 2 (m + 1))) :=
  wtLE p _ K 1 N ⊓ (⨅ i : Fin 2, wtLE p _ K (indWt {i}) ((N : ℝ) - D)) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), iInfMonConstDep p K m v e (((e : ℝ) - 1) * D - (e + m + 1) * (4 * m + 3))
def toAbcJets : Alg K (constDep 2 (m + 1)) →ₐ[K] Alg K fun _ : AbcVars r => m + 1 :=
  ev K _ fun i => genPt p (fun _ : AbcVars r => m + 1) K (.inl i)
def relPt : WittPt p (Fin 3) (Alg K fun _ : AbcVars r => m + 1) :=
  fun v => aeval (genPt p (fun _ : AbcVars r => m + 1) K) (factorRel r v)
def abcNull (D N κ k : ℕ) (τ : AbcVars r → ℝ) : ℕ → Submodule K (Alg K fun _ : AbcVars r => m + 1) :=
  null p K (m + 1) k (relPt p K r m) τ (thresholds D N κ τ)
    fun j f => inclOf p _ _ (MvPolynomial.map (Int.castRingHom K) (fam r j f)) ^ exponents r m D κ j f
end Prime

def HasAuxPoly (r m D N κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) (Fbar p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
    δ ≤ κ ∧ inclOf p _ (Fbar p) h ∈ auxSpace p (Fbar p) r m D N * wtLE p _ (Fbar p) 1 δ

def AuxPolyExists : Prop := ∀ (r m D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m → 1 ≤ i → 1 ≤ N →
  DimCount.Holds 3 m D i N T → HasAuxPoly r m D N (AuxPoly.auxDegree 2 m N)

def FactPrimeField30 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (τ : AbcVars r → ℝ) (γ : ℝ) (P : Alg K (constDep 2 (m + 1))), P ∈ wtLE p _ K (fun i => τ (.inl i)) γ →
    toAbcJets p K r m P ∈ wtLE p _ K τ γ) ∧
  ∀ f : MvPolynomial (Fin 2) K, toAbcJets p K r m (inclOf p _ K f) = inclOf p _ K (rename Sum.inl f)

def FactPrimeFieldFinExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (v : Fin 3) (e : Fin r),
  ∃ ψ : Alg K (constDep 3 (m + 1)) →ₐ[K] Alg K fun _ : AbcVars r => m + 1,
    ψ (X (oneZeroSucc_pos m)) = X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ∧
    (∀ (γ : ℝ) (Q : Alg K (constDep 3 (m + 1))), 0 ≤ γ → Q ∈ wtLE p _ K 1 γ → ψ Q ∈ wtLE p _ K 1 ((r ^ 2 + 1) * γ)) ∧
    ∀ P : Alg K (constDep 2 (m + 1)), toAbcJets p K r m P =
      ev K _ (WittPt.map (ψ : _ →+* _) (sigGenPtConstDep p K m v (e + 1)) + Pi.single (![0, 1, 0] v) (relPt p K r m v)) P

def FactPrimeFieldFinAlg : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (v : Fin 3) (e : ℕ) (γ : ℝ) (P : Alg K (constDep 2 (m + 1))), 0 ≤ γ → P ∈ wtLE p _ K 1 γ →
    ev K _ (sigGenPtConstDep p K m v e) P ∈ wtLE p _ K 1 ((e + 1) * γ)) ∧
  ∀ (γ : ℝ) (Q : Alg K fun _ : Fin 3 => m + 1), 0 ≤ γ → Q ∈ wtLE p _ K 1 γ →
    ev K _ (relPt p K r m) Q ∈ wtLE p _ K 1 ((r ^ 2 + 1) * γ)

def FactPrimeField27 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m N G k : ℕ) (v : Fin 3) (e : Fin r) (g : ℝ)
  (P : Alg K (constDep 2 (m + 1))), (r + 2) ^ 3 * (N + 1) ≤ k → P ∈ wtLE p _ K 1 N → P ∈ iInfMonConstDep p K m v (e + 1) g →
  (G : ℝ) + (e + m + 2) ≤ g → toAbcJets p K r m P ∈
    (Submodule.span K {inclOf p _ K (X (.inr (.inr (v, e)))) ^ G} ⊔ relSpan p K (m + 1) k (relPt p K r m)) *
      wtLE p _ K 1 k

def FactPrimeFieldAbcVarsImp : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m D N κ k : ℕ) (τ : AbcVars r → ℝ), 1 ≤ m →
  2 * D ≤ N → sizeBound r N κ ≤ k → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → ∀ P ∈ auxSpace p K r m D N,
    toAbcJets p K r m P ∈ abcNull p K r m D N κ k τ 1

def FactPrimeAbcVars : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m D N κ k : ℕ) (τ : AbcVars r → ℝ), HasAuxPoly r m D N κ →
  1 ≤ m → 2 * D ≤ N → sizeBound r N κ ≤ k → k < p → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  inclOf p _ (Fbar p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) ∈ abcNull p (Fbar p) r m D N κ k τ 2

def PowerDecomp : Prop := ∀ x r : ℕ, 0 < x → 0 < r → ∃ (w : ℕ) (u : Fin r → ℕ), x = w * ∏ e, u e ^ ((e : ℕ) + 1) ∧
  Pairwise (fun e e' => (u e).Coprime (u e')) ∧
  (1 - 2 / r) * Real.log x - Real.log (AbcStatement2.naturalRadical2 x) ≤ ∑ e : Fin r, (e : ℕ) * Real.log (u e)

def SmallPolys : Prop := ∀ (r k Q : ℕ) (J : ℝ), r ^ 2 + 1 ≤ k → 2 * Q ≤ J →
  (∀ v, SmallPoly k Q J (factorRel r v)) ∧ ∀ j f, SmallPoly k Q J (fam r j f)

def ParamIneq (j r m D N : ℕ) : Prop := (N + 12 * (m + 1) ^ 2 + 1) * (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r)

def CounterexamplePoint : Prop := ∀ (j r m D N κ k a b c : ℕ), 0 < j → 0 < r → 2 * D ≤ N → ParamIneq j r m D N → sizeBound r N κ ≤ k →
  0 < a → a ≤ b → a.Coprime b → a + b = c → 4 ≤ c → Real.log (AbcStatement2.naturalRadical2 (a * b * c)) ≤ (1 - 1 / j) * Real.log c →
  ∃ (z : AbcVars r → ℤ) (τ : AbcVars r → ℝ), z (.inl 0) = a ∧ z (.inl 1) = b ∧
    (∀ l, 0 ≤ τ l ∧ Arithmetic2.logPlus (z l) ≤ τ l * (4 * Real.log c) ∧ τ l ≤ 1 / 4) ∧ (∀ v, eval z (factorRel r v) = 0) ∧
    ∀ s < 2, (∀ f, exponents r m D κ s f ≤ k ∧ 0 < eval z (fam r s f) ∧ Arithmetic2.logPlus (eval z (fam r s f)) ≤ Real.log c) ∧
      Pairwise (fun f f' => IsCoprime (eval z (fam r s f)) (eval z (fam r s f'))) ∧ 0 ≤ thresholds D N κ τ s ∧
      thresholds D N κ τ s + 1 / k ≤ ∑ f, exponents r m D κ s f * (Arithmetic2.logPlus (eval z (fam r s f)) / (4 * Real.log c))

def AbcBeyond (j B : ℕ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → B ≤ Real.log c →
  (1 - 1 / j) * Real.log c < Real.log (AbcStatement2.naturalRadical2 (a * b * c))

def CriterionGivesAbc : Prop := ∀ j r m D N κ k B : ℕ, 0 < j → 0 < r → 1 ≤ m → 2 * D ≤ N → ParamIneq j r m D N → sizeBound r N κ ≤ k →
  2 ≤ B → HasAuxPoly r m D N κ → IntCriterion (AbcVars r) (Fin 3) (Place2 r) (m + 1) 2 k B B → AbcBeyond j B

def FactPrimeImpFactPrimeImpAuxPolyExists : Prop := DimCount.FactPrimeFieldCharPZero → AuxPoly.FactPrimeFieldCharPDef → AuxPolyExists
def FactPrimeImpFactPrime11 : Prop := FactPrimeFieldFinExists → FactPrimeFieldFinAlg → FactPrimeField27
def FactPrimeImpFactPrime12 : Prop := FactPrimeField30 → FactPrimeField27 → FactPrimeFieldAbcVarsImp
def FactPrimeImpFactPrime6 : Prop := FactPrimeField30 → FactPrimeFieldAbcVarsImp → FactPrimeAbcVars
def PowerDecompImpCounterexamplePoint : Prop := PowerDecomp → CounterexamplePoint
def SmallPolysImpCounterexamplePoint : Prop := SmallPolys → CounterexamplePoint → FactPrimeAbcVars → CriterionGivesAbc

end Arithmetic2.AbcSetup
