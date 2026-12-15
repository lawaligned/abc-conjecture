import Arithmetic.ExplicitBounds.SubspaceTheorem.Eval2
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

def sumMemAddOne (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m N : ℕ) :
    WittPt p (Fin N) (Alg K fun _ : Fin (N + 1) => m + 1) :=
  fun i => sumMemRangeTeichmullerCoeff p (m + 1) (genPt p (fun _ : Fin (N + 1) => m + 1) K 0) *
    genPt p (fun _ : Fin (N + 1) => m + 1) K i.succ

def FactPrimeFieldFintypeImp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ) (β : Type) [Fintype β]
    (c : β → WittVector p K) (l : β → ι), ∀ j < n,
    ∀ a ∈ ((∑ b, WittVector.map (C : K →+* Alg K fun _ : ι => n) (c b) *
        genPt p (fun _ : ι => n) K (l b)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 ∈ Set.range l) ∧ wdeg p 1 a = (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n

def FactPrimeField19 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (i : Fin N), ∀ j < m + 1,
    ∀ a ∈ ((sumMemAddOne p K m N i).coeff j).support,
      pdeg p a 0 = m * p ^ j ∧ pdeg p a i.succ = p ^ j ∧ ∀ k : Fin N, k ≠ i → pdeg p a k.succ = 0

def FactPrimeFieldDecidableEqFin : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [DecidableEq ι] (n N : ℕ) (c : Fin N →
      WittVector p K)
    (u e : ι) (y : Fin N → ι), u ≠ e → (∀ k, y k ≠ u ∧ y k ≠ e) → Function.Injective y → ∀ j < n,
    ∀ a ∈ ((genPt p (fun _ : ι => n) K u - genPt p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* Alg K fun _ : ι => n) (c k) * genPt p (fun _ : ι => n) K (y
            k)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y) ∧
      pdeg p a u + pdeg p a e = p ^ j ∧ pdeg p a u + ∑ k, pdeg p a (y k) = p ^ j

def FactPrimeFieldAlgFin : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (P : Alg K fun _ : Fin N => m + 1) (γ : ℝ),
    P ∈ wtEq p (fun _ : Fin N => m + 1) K 1 γ → ∃ W : ℕ, (P ≠ 0 → (W : ℝ) = γ * (p : ℝ) ^ m) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (z : WittPt p (Fin N) S) (x : S),
        ev K (fun _ : Fin N => m + 1) (fun i => WittVector.teichmuller p x * z i) P =
          x ^ W * ev K (fun _ : Fin N => m + 1) z P

def FactPrimeFieldCharPMatrix : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (M1 : Matrix (Fin N) (Fin N)
      (WittVector p K)),
    M1.det.coeff 0 ≠ 0 → ∀ (S : Type) [CommRing S] [Algebra K S] (z : WittPt p (Fin N) S)
      (P : Alg K fun _ : Fin N => m + 1),
      ev K (fun _ : Fin N => m + 1) (fun i => ∑ j, WittVector.map (algebraMap K S) (M1 i j) * z j)
          (ev K (fun _ : Fin N => m + 1) (sumMapRingHomAlgFin p K m N M1⁻¹) P) = ev K (fun _ : Fin N => m +
              1) z P

end ExplicitBounds2.SubspaceTheorem2
