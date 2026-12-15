import Arithmetic.ExplicitBounds.SubspaceTheorem.SumMemRangeTeichmullerCoeff
import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
import Support.NSAux.LeCoeffMemMulPow
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

def subOnePowMulDet {N : ℕ} (m : ℕ) (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : WittVector p (Alg K fun _
    : ι => m + 1) :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => genPt p (fun _ : ι => m + 1) K (y
      b (oneLtOne j i)))

def sumMulMap (σ : Type) (m N : ℕ) (y : Fin (N - 1) → Fin N → ι)
    (a : Fin (N - 1) → WittVector p (MvPolynomial σ (Alg K fun _ : ι => m + 1))) :
    WittPt p (Fin N) (MvPolynomial σ (Alg K fun _ : ι => m + 1)) :=
  fun i => ∑ b, a b * WittVector.map (C : Alg K (fun _ : ι => m + 1) →+* _) (genPt p (fun _ : ι => m +
      1) K (y b i))
end Defs

section Two
variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)

def oneVariableDef (v : VarT fun _ : Fin 2 => m + 1) : VarT fun _ : Fin N => m + 1 :=
  ⟨(![j₁, j₂] v.1.1, v.1.2), v.2⟩

variable (p : ℕ)

def oneEqOr (v : VarT fun _ : Fin N => m + 1) : ℕ := if v.1.1 = j₁ ∨ v.1.1 = j₂ then 0 else p ^ v.1.2

def weightOneEqVariable (a : Mon fun _ : Fin N => m + 1) : ℕ := Finsupp.weight (oneEqOr m j₁ j₂ p) a

variable (K : Type) [Field K]

def aevalEqGtOneEq :
    Alg K (fun _ : Fin N => m + 1) →ₐ[K] MvPolynomial (VarT fun _ : Fin N => m + 1) (Alg K fun _ : Fin
              2 => m + 1) :=
  aeval fun v => if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩) else if v.1.1 = j₂ then C (X ⟨(1,
      v.1.2), v.2⟩) else X v

def coeffTwoDef (b : Mon fun _ : Fin N => m + 1) (P : Alg K fun _ : Fin N => m +
    1) : Alg K fun _ : Fin 2 => m + 1 :=
  (aevalEqGtOneEq m j₁ j₂ K P).coeff b
end Two

def FactPrimeFieldInfiniteFintype : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq
      ι] (N m : ℕ)
    (y : Fin (N - 1) → Fin N → ι) (Q : Alg K fun _ : Fin N => m + 1) (γ : ℝ) (h6 : Submodule K (Alg K
        fun _ : ι => m + 1)),
    Q ∈ wtLE p (fun _ : Fin N => m + 1) K 1 γ →
    (∀ a : Fin (N - 1) → WittVector p K, ev K (fun _ : Fin N => m + 1) (sumMapRingHom p K m N y a) Q ∈
        h6) →
  ∀ (σ : Type) (c : ℕ) (a : Fin (N - 1) → WittVector p (MvPolynomial σ (Alg K fun _ : ι => m + 1))),
    (∀ b, ∀ j ≤ m, ∀ β, ((a b).coeff j).coeff β ∈
      (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * (p : ℤ) ^ j)) →
  ∀ β, (ev K (fun _ : Fin N => m + 1) (sumMulMap p K σ m N y a) Q).coeff β ∈
    h6 * wtLE p (fun _ : ι => m + 1) K 1 (c * γ)

def FactPrimeField2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq
      ι] (N m : ℕ)
    (y : Fin (N - 1) → Fin N → ι), 2 ≤ N → Function.Injective (fun x : Fin (N - 1) × Fin N => y
        x.1 x.2) →
    (∀ l, NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (genPt p (fun _ : ι => m
        + 1) K l)) ∧
    (∀ j, NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (subOnePowMulDet p K m y j)) ∧
    (∀ j, inclOf p (fun _ : ι => m + 1) K (subOnePow2 K y j) = ((subOnePowMulDet p K m y j).coeff 0) ^ p ^ m) ∧
    ∀ j₁ j : Fin N, j ≠ j₁ → ∃ c : Fin (N - 1) → WittVector p (Alg K fun _ : ι => m + 1),
      (∀ b, NSAux32.LeCoeffMemMulPow (eq59 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m (c
          b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * genPt p (fun _ : ι => m + 1) K (y b i) = if i = j then subOnePowMulDet p K
          m y j₁ else 0) ∧
      (∑ b, c b * genPt p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 = -(subOnePowMulDet p K m y j).coeff 0

def FactPrimeFieldCommRingAlgebra : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] (N m :
      ℕ) (j₁ j₂ : Fin N),
    j₁ ≠ j₂ → ∀ (P : Alg K fun _ : Fin N => m + 1) (b : Mon fun _ : Fin N => m + 1),
    (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) →
    (∀ a ∈ P.support, weightOneEqVariable m j₁ j₂ p b ≤ weightOneEqVariable m j₁ j₂ p a) →
  ∀ (u : Fin 2 → WittVector p S) (t : S) (z : WittPt p (Fin N) (MvPolynomial (VarT fun _ : Fin N => m +
      1) S)),
    WittVector.map constantCoeff (z j₁) = u 0 → z j₂ = WittVector.map C (u 1) →
    (∀ v : VarT (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v) →
  ∀ I : Mon fun _ : Fin 2 => m + 1,
    (ev K (fun _ : Fin N => m + 1) z (D p K (Finsupp.mapDomain (oneVariableDef m j₁ j₂) I)
        P)).coeff b =
      t ^ ((m + 1) * weightOneEqVariable m j₁ j₂ p b) * ev K (fun _ : Fin 2 => m + 1) u (D p K I
          (coeffTwoDef m j₁ j₂ K b P))


def FactPrimeFieldFinNe : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (j₁ j₂ : Fin N), j₁ ≠ j₂ →
  ∀ P : Alg K fun _ : Fin N => m + 1,
    (∀ (b : Mon fun _ : Fin N => m + 1) (γ : ℝ), (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) →
      P ∈ wtEq p (fun _ : Fin N => m + 1) K 1 γ →
      coeffTwoDef m j₁ j₂ K b P ∈
        wtEq p (fun _ : Fin 2 => m + 1) K 1 (γ - (weightOneEqVariable m j₁ j₂ p b : ℝ) * p / (p : ℝ) ^ (m +
                1))) ∧
    (P ≠ 0 → ∃ b : Mon fun _ : Fin N => m + 1, (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) ∧
      (∀ a ∈ P.support, weightOneEqVariable m j₁ j₂ p b ≤ weightOneEqVariable m j₁ j₂ p
          a) ∧ coeffTwoDef m j₁ j₂ K b P ≠ 0)

end ExplicitBounds2.SubspaceTheorem2
