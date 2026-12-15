import Arithmetic.ExplicitBounds.SubspaceTheorem.AbsInlEqGtSub
import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Witt
variable (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S]

def sumMemRangeTeichmullerCoeff (n : ℕ) (y : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range n, WittVector.teichmuller p (y.coeff 0) ^ (n - 1 - i) *
    (-(y - WittVector.teichmuller p (y.coeff 0))) ^ i

def sumMemRange3 (r m : ℕ) (u : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range (m + 1), (r.choose i : WittVector p S) * WittVector.teichmuller p (u.coeff
      0) ^ (m - i) *
    (u - WittVector.teichmuller p (u.coeff 0)) ^ i
end Witt

def FactPrimeCommRingCharPWittVector : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p
      S), ∀ j < n,
    (y * sumMemRangeTeichmullerCoeff p n y).coeff j = (WittVector.teichmuller p (y.coeff 0) ^ n).coeff j

section Bin
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

def sumMapRingHom (m N : ℕ) (y : Fin (N - 1) → Fin N → ι) (a : Fin (N - 1) → WittVector p K) :
    WittPt p (Fin N) (Alg K fun _ : ι => m + 1) :=
  fun i => ∑ b, WittVector.map (C : K →+* Alg K fun _ : ι => m + 1) (a b) * genPt p (fun _ : ι => m +
      1) K (y b i)

def subOnePow2 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : MvPolynomial ι K :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (y b (oneLtOne j i)) :
      MvPolynomial ι K))
end Bin

def addMulAddPowMul (m n2 : ℕ) : ℕ := (n2 + 2 * m + 4) ^ (4 * m + 2) + (m + 1) * n2
def mulAddOneMulAdd (N m n2 : ℕ) : ℕ := 4 * N * (m + 1) * (addMulAddPowMul m n2 + n2 + 1)

def FactPrimeFieldCharPInfinite : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype
      ι] [DecidableEq ι]
    (N m n2 : ℕ) (y : Fin (N - 1) → Fin N → ι), 2 ≤ N →
    Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2) → addMulAddPowMul m n2 < p →
  ∀ (P₀ : Alg K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 → P₀ ∈ wtEq p (fun _ : Fin N => m +
      1) K 1 γ → γ ≤ n2 →
  ∀ (h6 : Submodule K (Alg K fun _ : ι => m + 1)),
    (∀ (a : Fin (N - 1) → WittVector p K) (I : Mon fun _ : Fin N => m + 1), wdeg p 1 I ≤ 4 * m + 3 →
      ev K (fun _ : Fin N => m + 1) (sumMapRingHom p K m N y a) (D p K I P₀) ∈ h6) →
  ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ addMulAddPowMul m n2 ∧
      inclOf p (fun _ : ι => m + 1) K (aeval ![subOnePow2 K y j₁, subOnePow2 K y j₂] h) ∈
        h6 * wtLE p (fun _ : ι => m + 1) K 1 (mulAddOneMulAdd N m n2)

end ExplicitBounds2.SubspaceTheorem2
