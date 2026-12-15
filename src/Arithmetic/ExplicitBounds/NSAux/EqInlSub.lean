import Arithmetic.ExplicitBounds.NSAux.PointBounds

section

noncomputable section
namespace ExplicitBounds2.NSAux11
open scoped NNReal BigOperators
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.JetTheory (Term finrankSubFinrank)

def FintypeDecidableEqFact : Prop :=
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (y y' : ι → ℤ)
    (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) → T ⊆ T' →
  vanishAt dep (ModP.Fbar p) (intPt p (ModP.Fbar p) y) (indWt T) θ ≤
    vanishAt dep (ModP.Fbar p) (intPt p (ModP.Fbar p) y') (indWt T') θ

def FactPrimeLtImp : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], Arithmetic2.ConstantTuple.mulSectionVariable d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
        (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : Alg K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈
          wtLE p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ Arithmetic2.ConstantTuple.mulSectionVariable d n M) →
        Q ∈ vanishAt dep K (intPt p K fun l => eval ω (Ξ l)) (indWt T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ vanishAt dep K (intPt p K fun l => eval z (Ξ l)) (indWt T) θ'

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
def ModEqZMODPow (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop :=
    ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]

def wtLEOneWtLE (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : WittPt p κ (Alg (ModP.Fbar p) fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → Alg (ModP.Fbar p) fun _ : ι => n) (j : ℕ) :
        Submodule (ModP.Fbar p) (Alg (ModP.Fbar p) fun _ : ι => n) :=
  wtLE p _ _ 1 k ⊓ wtLE p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ Arithmetic2.relSpan p _ n k r ⊔ Arithmetic2.null p _ n k r τ γ U j) * wtLE p
        _ _ 1 k

end

def FintypeMvPolynomialImpCardLe : Prop :=
    ∀ (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (x : ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → Arithmetic2.SmallPoly k Q J F →
  Arithmetic2.logPlus (eval (fun m => (x m : ℤ)) F) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime]
    (N : ℝ)
def ExistsMemTruncJets (y : PointBounds ι s (cardFin ι n s k) → Struct16 ι κ φ s → ℤ)
    (w : Term (Arithmetic2.Constraint (Struct16 ι κ φ s) (PointBounds ι s (cardFin ι n s k))))
    (Q : Alg (ModP.Fbar p) (absInrInl ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ TruncJets p (absInrInl ι κ φ n s) (ModP.Fbar p) N,
      (⟨Q, h⟩ : TruncJets p (absInrInl ι κ φ n s) (ModP.Fbar p) N) ∈ Arithmetic2.ConstantTuple.absAtomEqGtAbsEq p _ N y w

variable (n) in
def inrInlOneDefFin (i : Fin s) (v : VarT (fun _ : ι => n)) : VarT (absInrInl ι κ φ n s) :=
    ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩

def renameInrInlEq (i : Fin s) :
    Alg (ModP.Fbar p) (fun _ : ι => n) →ₐ[ModP.Fbar p] Alg (ModP.Fbar p)
    (absInrInl ι κ φ n s) :=
  rename (inrInlOneDefFin (κ := κ) (φ := φ) n i)

def genPtAbsInrFbar : WittPt p (Struct16 ι κ φ s) (Alg (ModP.Fbar p) (absInrInl ι κ φ n s)) :=
    genPt p (absInrInl ι κ φ n s) (ModP.Fbar p)

def eqInlSub (i : Fin s) : WittPt p ι (Alg (ModP.Fbar p) (absInrInl ι κ φ n s)) :=
  fun l => genPtAbsInrFbar (κ := κ) (φ := φ) (n := n) p (.inl l) -
      genPtAbsInrFbar (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))

end

def FintypeDecidableImpFintypeCardLe3 : Prop := FintypeDecidableEqFact →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : PointBounds ι s (cardFin ι n s k) → Struct16 ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
        ModEqZMODPow p n y' (absEqZero (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : Mon (fun _ : κ => n)) (A : Alg (ModP.Fbar p) (absInrInl ι κ φ n s))
        (r3 : ℝ),
      3 * eqZeroOneMul k s * N < wdeg p 1 B → A ∈ wtLE p _ _ 1 r3 → k * wdeg p 1 B + r3 < N →
      ExistsMemTruncJets p N y' (foldrSupAtomInrEqGt κ n i ⊓ atomInlFilterEq κ n)
          (renameInlOneEq (κ := κ) (φ := φ) (s := s) p n
        (ev (ModP.Fbar p) (fun _ : κ => n)
            (fun c => aeval (genPt p (fun _ : ι => n) (ModP.Fbar p)) (ρ c))
          (monomial B 1)) * A)

def FintypeDecidableImpFintypeCardLe2 : Prop := FintypeDecidableEqFact →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : PointBounds ι s (cardFin ι n s k) → Struct16 ι κ φ s → ℤ),
        (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
        ModEqZMODPow p n y' (absEqZero (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : Alg (ModP.Fbar p) (absInrInl ι κ φ n s)) (r3 : ℝ),
      0 ≤ gg → (gg + 3 * eqZeroOneMul k s) * N < E → A ∈ wtLE p _ _ 1 r3 → k * (E : ℝ) + r3 < N →
      ExistsMemTruncJets p N y' (foldrSupAtomInrEqGt κ n i ⊓
          .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + eqZeroOneMul k s)))
        (renameInlOneEq (κ := κ) (φ := φ) (s := s) p n
            (inclOf p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def FintypeDecidableImpFintypeCardLe : Prop := FintypeDecidableEqFact →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : PointBounds ι s (cardFin ι n s k) → Struct16 ι κ φ s → ℤ),
        ModEqZMODPow p n y' (absEqZero (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : Alg (ModP.Fbar p) (fun _ : ι => n))
        (A : Alg (ModP.Fbar p) (absInrInl ι κ φ n s)) (r4 r3 : ℝ),
      0 < (i : ℕ) → C ∈ wtLE p _ _ 1 r4 → A ∈ wtLE p _ _ 1 r3 → r4 + r3 < N →
      ∃ S : Finset (Mon (fun _ : ι => n)), (∀ J ∈ S, wdeg p 1 J ≤ 2 * eqZeroOneMul k s * N ∧
          renameInrInlEq (κ := κ) (φ := φ) p i (D p (ModP.Fbar p) J C) *
            ev (ModP.Fbar p) (fun _ : ι => n) (eqInlSub (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈ wtLE p _ _ 1 r4 ∧
          ∀ i' : Fin s, i' < i → renameInrInlEq (κ := κ) (φ := φ) p i (D p (ModP.Fbar p) J C) *
            ev (ModP.Fbar p) (fun _ : ι => n) (eqInlSub (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈
              wtLE p _ _ (indWt (filterEqGtAbsInr κ i')) (2 * eqZeroOneMul k s * N)) ∧
        ExistsMemTruncJets p N y' (foldrSupAtomInrEqGt κ n i) (renameInlOneEq (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, renameInrInlEq (κ := κ) (φ := φ) p i (D p (ModP.Fbar p) J C) *
            ev (ModP.Fbar p) (fun _ : ι => n) (eqInlSub (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) * A)

def FintypeImpMvPolynomial : Prop :=
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, renameInlOneEq (κ := κ) (φ := φ) (s := s) p n
      (inclOf p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      wtLE p (absInrInl ι κ φ n s) (ModP.Fbar p) 1 k) ∧
  ∀ B : Mon (fun _ : κ => n), renameInlOneEq (κ := κ) (φ := φ) (s := s) p n
      (ev (ModP.Fbar p) (fun _ : κ => n)
          (fun c => aeval (genPt p (fun _ : ι => n) (ModP.Fbar p)) (ρ c)) (monomial B 1)) ∈
    wtLE p (absInrInl ι κ φ n s) (ModP.Fbar p) 1 (k * wdeg p 1 B)

end ExplicitBounds2.NSAux11
