import Arithmetic.ExplicitBounds.Zero.VarTEqGt

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open MvPolynomial CoreLib.JetTheory.Jet

section Defs
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

def eval₂HomMapAlgebraMapGenPtEq (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι) (j : ℕ) :
    NSEq.AlgEqGt K (m + 1) ι :=
  (NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : ι => m + 1) K) (ρ i)).coeff j

def oneCoeffOne (x : WittPt p ι Ω) (v : VarT fun _ : ι => m + 1) : Ω := (x v.1.1).coeff v.1.2

def aevalEqGtOneMem (T : Finset ι) (x : WittPt p ι Ω) :
    NSEq.AlgEqGt K (m + 1) ι →ₐ[K] MvPolynomial (VarT fun _ : ι => m + 1) Ω :=
  aeval fun v => if v.1.1 ∈ T then C (oneCoeffOne (m := m) x v) else X v
end Defs

def FactPrimeField9 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K]
  [CharP K p] [Field Ω] [Algebra K Ω] (ρ : ι → MvPolynomial ι (WittVector p K)) (x : WittPt p ι Ω)
  (i l : ι) (j : ℕ) (hj : j < m + 1),
  ev K (fun _ : ι => m + 1) x (pderiv ⟨(l, j), hj⟩ (eval₂HomMapAlgebraMapGenPtEq (m := m) ρ i j)) =
    aeval (fun l => (x l).coeff 0) (pderiv l ((ρ i).map WittVector.constantCoeff)) ^ p ^ j

def FactPrimeFieldAlgebraDecidableEq : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K] [Field Ω]
  [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : WittPt p ι Ω),
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  ∀ (G : Set (NSEq.AlgEqGt K (m + 1) ι)) (f : NSEq.AlgEqGt K (m + 1) ι) (s :
      MvPolynomial (VarT fun _ : ι => m + 1) Ω),
    eval (oneCoeffOne x) s ≠ 0 →
    s * aevalEqGtOneMem T x f ∈ Ideal.span (aevalEqGtOneMem T x '' G) →
    ∃ s' : NSEq.AlgEqGt K (m + 1) ι, ev K
        (fun _ : ι => m + 1) x s' ≠ 0 ∧ s' * f ∈ Ideal.span G

def FactPrimeImpFactPrimeImpZero : Prop := FactPrimeField9 → FactPrimeFieldAlgebraDecidableEq → FactPrimeImpFactPrime10

end ExplicitBounds2.NS393.Zero4
