import Arithmetic.DimCount.Holds
import Arithmetic.AuxPoly.Defs
import Arithmetic.CoreLib.JetTheory.MapAlgHomToAlgHomAlgConstDepAdd
import Support.NSAux.Siegel.Lemmas
import Support.NSAux.Struct.TotalOfEqGtTrue
import Support.NSAux.NSAddOnePow.VerschiebungEqPow

namespace Arithmetic2.DimCount
def powSubDefNParamEq (l : ℕ) : ℕ := 2 ^ (l - 3)
def NParam (l : ℕ) : ℕ := (16 * l + 34) * (powSubDefNParamEq l + 1) ^ 2
def auxDegreePowSubNParam (l : ℕ) : ℕ := AuxPoly.auxDegree 2 (powSubDefNParamEq l) (NParam l)
end Arithmetic2.DimCount

open MvPolynomial
noncomputable section
namespace Arithmetic2.DimCount
open CoreLib.JetTheory.Jet

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
def aux47 (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) : Alg K (constDep 2 (m + 1)) →ₐ[K] Alg K (constDep 2 (m + 1)) :=
  ev K _ (NSAux32.actOn B' (genPt p (constDep 2 (m + 1)) K))
def fn282 (e : ℕ) : Alg K (constDep 2 (m + 1)) →ₐ[K] Alg K (constDep 2 (m + 1)) :=
  ev K _ ![WittVector.teichmuller p ((genPt p (constDep 2 (m + 1)) K 0).coeff 0) *
      NSAux32.eqGtEq p (genPt p (constDep 2 (m + 1)) K 0).coeff ^ e, genPt p (constDep 2 (m + 1)) K 1]
def fn278 (e : ℕ) : WittPt p (Fin 2) (Alg K (constDep 3 (m + 1))) :=
  ![genPt p (constDep 3 (m + 1)) K 1 ^ e * genPt p (constDep 3 (m + 1)) K 2, genPt p (constDep 3 (m + 1)) K 0]
def MemSupportAdd (e g : ℕ) (Q : Alg K (constDep 2 (m + 1))) : Prop :=
  ∀ a ∈ (fn282 p K m e Q).support, g + pdeg p a 0 ≤ (e + 1) * a ⟨(0, 0), Nat.succ_pos m⟩
end Defs

def weightVarTConstDep (p m : ℕ) (a : Mon (constDep 2 (m + 1))) : ℕ :=
  Finsupp.weight (fun v : VarT (constDep 2 (m + 1)) => v.1.2 * p ^ v.1.2) a

def FactPrimeField20 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
  (a : Mon (constDep 2 (m + 1))), ∀ b ∈ (aux47 p K m B' (monomial a 1)).support,
    pdeg p b 0 + pdeg p b 1 = pdeg p a 0 + pdeg p a 1 ∧ weightVarTConstDep p m b ≤ weightVarTConstDep p m a

def FactPrimeFieldCharPMon : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (e : ℕ) (a : Mon (constDep 2 (m + 1))),
  (∀ b ∈ (fn282 p K m e (monomial a 1)).support, b ⟨(0, 0), Nat.succ_pos m⟩ = pdeg p a 0 ∧ pdeg p b 1 = pdeg p a 1 ∧
    weightVarTConstDep p m b ≤ weightVarTConstDep p m a) ∧ MemSupportAdd p K m 1 0 (monomial a 1)

def FactPrimeField10 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (q D i N : ℕ) (T : ℝ)
  (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K)), 2 ≤ q → 0 < T → 1 ≤ m → 1 ≤ i → Holds q m D i N T →
  ∃ P : Alg K (constDep 2 (m + 1)), P ≠ 0 ∧ P ∈ wtEq p _ K 1 N ∧ ∀ v, aux47 p K m (B' v) P ∈ wtGE p _ K (indWt {0}) (D + i) ∧
    ∀ e, 1 ≤ e → MemSupportAdd p K m e ((e - 1) * (D * p ^ m)) (aux47 p K m (B' v) P)

def FactPrimeField29 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (e g : ℕ) (Q : Alg K (constDep 2 (m + 1))),
  ¬ p ∣ e → MemSupportAdd p K m e g Q → X (oneZeroSucc_pos m) ^ g ∣ ev K _ (fn278 p K m e) Q

def FactPrimeField25 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
  (e g : ℕ) (P : Alg K (constDep 2 (m + 1))) (I : Mon (constDep 2 (m + 1))), B' * B = 1 →
  X (oneZeroSucc_pos m) ^ g ∣ ev K _ (NSAux32.actOn B' (fn278 p K m e)) P →
  X (oneZeroSucc_pos m) ^ g ∣ X (oneZeroSucc_pos m) ^ ((e + m) * (pdeg p I 0 + pdeg p I 1)) * ev K _ (NSAux32.actOn B' (fn278 p K m e)) (D p K I P)

def FactPrimeFieldCharPZero : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m →
  1 ≤ i → Holds 3 m D i N T → ∃ P : Alg K (constDep 2 (m + 1)), P ≠ 0 ∧ P ∈ wtEq p _ K 1 N ∧
    (∀ j : Fin 2, P ∈ wtLE p _ K (indWt {j}) (N - D - i)) ∧
    ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ iInfMonConstDep p K m v e ((e - 1) * D)

def LeImpImpFactPrime3 : Prop := LeImpLe5 → FactPrimeField20 → FactPrimeFieldCharPMon → FactPrimeField10
def FactPrimeImpFactPrime9 : Prop := FactPrimeField10 → FactPrimeField29 → FactPrimeField25 → FactPrimeFieldCharPZero
def LeImpImpFactPrimeImpFactPrime : Prop := LeImpHolds → FactPrimeFieldCharPZero → AuxPoly.FactPrimeFieldCharPDef → FactPrimeTheoremMono 4 powSubDefNParamEq auxDegreePowSubNParam

theorem factPrime_and_factPrime (mean : LeImpZero6) (tail : LeImpZero8) (pole : LeImpImpLeImpDefLeImp) (count : LeImpImpLeImp)
    (le_mul_pow_mul_and : LeImpHolds) (frame : FactPrimeField20) (fn282 : FactPrimeFieldCharPMon) (ex : LeImpImpFactPrime3) (fn278 : FactPrimeField29)
    (deriv : FactPrimeField25) (aux : FactPrimeImpFactPrime9) (cert : LeImpImpFactPrimeImpFactPrime) :
    FactPrimeFieldCharPZero ∧ (AuxPoly.FactPrimeFieldCharPDef → FactPrimeTheoremMono 4 powSubDefNParamEq auxDegreePowSubNParam) :=
  have h := aux (ex (count mean (pole tail)) frame fn282) fn278 deriv
  ⟨h, cert le_mul_pow_mul_and h⟩

end Arithmetic2.DimCount
