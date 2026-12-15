import Arithmetic.ExplicitBounds.NSMulDefLe.UnitFinAbbrev

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSMulDefLe
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def fn96 (n k : ℕ) (τ : ι → ℝ) : UnitFinAbbrev ι φ s → ℝ
  | Sum.inl l => mulDefSupEq n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def inrInlZeroDef (n : ℕ) (hn : 0 < n) : VarT (fun _ : UnitFinAbbrev ι φ s => n) := ⟨(inrInlDef, 0), hn⟩

def absInlEqGtMulDef (n k : ℕ) (τ : ι → ℝ) : UnitFinAbbrev ι φ s → ℕ
  | Sum.inl l => mulDefSupEq n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def weightVarTEqGtEq (n k : ℕ) (τ : ι → ℝ) (a : Mon (fun _ : UnitFinAbbrev ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : VarT (fun _ : UnitFinAbbrev ι φ s => n) =>
    absInlEqGtMulDef n k τ v.1.1 * p ^ v.1.2) a

def sumMemSupportMonomialAdd (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ)
    (F : Alg K (fun _ : UnitFinAbbrev ι φ s => n)) : Alg K (fun _ : UnitFinAbbrev ι φ s => n) :=
  ∑ a ∈ F.support,
    monomial (a + Finsupp.single (inrInlZeroDef n hn) (N - weightVarTEqGtEq p n k τ a)) (F.coeff a)

def powSubOne (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ)
    (F : Alg K (fun _ : UnitFinAbbrev ι φ s => n)) : Alg K (fun _ : UnitFinAbbrev ι φ s => n) :=
  sumMemSupportMonomialAdd p K n k hn τ (p ^ (n - 1) * E) F

def eqGtZeroLtAnd (n : ℕ) : WittVector p (Alg K (fun _ : UnitFinAbbrev ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(inrInlDef, j), h.2⟩ else 0

def sumMemRange8 (n m : ℕ) : WittVector p (Alg K (fun _ : UnitFinAbbrev ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ) : ℤ) : WittVector p _) *
    eqGtZeroLtAnd (ι := ι) (φ := φ) (s := s) p K n ^ i

def fn173 (n k : ℕ) (τ : ι → ℝ) :
    Alg K (fun _ : ι => n) →ₐ[K] Alg K (fun _ : UnitFinAbbrev ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l =>
    genPt p (fun _ : UnitFinAbbrev ι φ s => n) K (Sum.inl l) *
      sumMemRange8 p K n (mulDefSupEq n k τ l))

def mulAddMulAdd (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(mulAddOneMulPow n k : ℝ) * γ j⌉₊ + n * k

def aevalGenPtEq (n : ℕ) (ρ : κ → MvPolynomial ι ℤ) :
    WittPt p κ (Alg (ModP.Fbar p) fun _ : ι => n) :=
  fun i => aeval (genPt p (fun _ : ι => n) (ModP.Fbar p)) (ρ i)

def inclOfMapCastRingHom (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) :
    ℕ → φ → Alg (ModP.Fbar p) fun _ : ι => n :=
  fun j f => inclOf p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f

def aevalGenPtEqGtFbar (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) :
    WittPt p (FinSectionVariable κ φ s) (Alg (ModP.Fbar p) fun _ : UnitFinAbbrev ι φ s => n) :=
  fun i => aeval (genPt p (fun _ : UnitFinAbbrev ι φ s => n) (ModP.Fbar p))
    (absInlEqGtSumMem n k τ ρ u i)

def inclOfMapCastRingHomLtZeroPow (n : ℕ) (g : ℕ → φ → ℕ) :
    ℕ → φ → Alg (ModP.Fbar p) fun _ : UnitFinAbbrev ι φ s => n :=
  fun j f => inclOf p _ _ (MvPolynomial.map (Int.castRingHom _) (X (ltZeroInrInl s j f))) ^ g j f

end

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def abs2 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) :
    Submodule K (Alg K (fun _ : UnitFinAbbrev ι φ s => n)) :=
  restrictSupport K {a | weightVarTEqGtEq p n k τ a ≤ N}

def restrictSupportAbsWeightVar (n k : ℕ) (τ : ι → ℝ) (N : ℕ) :
    Submodule K (Alg K (fun _ : UnitFinAbbrev ι φ s => n)) :=
  restrictSupport K {a | weightVarTEqGtEq p n k τ a = N}

open Classical in
def aevalOne (n : ℕ) (hn : 0 < n) :
    Alg K (fun _ : UnitFinAbbrev ι φ s => n) →ₐ[K] Alg K (fun _ : UnitFinAbbrev ι φ s => n) :=
  aeval fun v => if v = inrInlZeroDef n hn then 1 else X v

def absInrEqGtOne : UnitFinAbbrev ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

def inrInlPowSub (n : ℕ) (hn : 0 < n) : Alg K (fun _ : UnitFinAbbrev ι φ s => n) :=
  X (inrInlZeroDef n hn) ^ p ^ (n - 1)

def absInrInl3 (n : ℕ) : WittPt p (UnitFinAbbrev ι φ s) (Alg K (fun _ : UnitFinAbbrev ι φ s => n))
  | Sum.inr (Sum.inl _) => 1 + eqGtZeroLtAnd p K n
  | l => genPt p (fun _ : UnitFinAbbrev ι φ s => n) K l

end

def mulPow (n k : ℕ) : ℕ := 3 * mulAddOneMulPow n k * k ^ 3

end ExplicitBounds2.NSMulDefLe
