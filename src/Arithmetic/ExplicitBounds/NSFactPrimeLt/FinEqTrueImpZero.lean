import Arithmetic.ExplicitBounds.NSFactPrimeLt.AbsZeroEqGtAtomInl
import Arithmetic.ExplicitBounds.NSAbsInlEq.AbsInlEqGtZero

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSFactPrimeLt
open Arithmetic2 Arithmetic2.ConstantTuple
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.JetTheory (Term finrankSubFinrank)
open Arithmetic2.E

variable [Pred13]

def FactPrimeLtImp : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], Pred13.fn167 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
        (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : Alg K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ wtLE p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ Pred13.fn167 d n M) →
        Q ∈ vanishAt dep K (intPt p K fun l => eval ω (Ξ l)) (indWt T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ vanishAt dep K (intPt p K fun l => eval z (Ξ l)) (indWt T) θ'

def FintypeDecidableImpFintypeCardLe3 : Prop := NSAux11.FintypeDecidableEqFact → ∀ (ι κ φ : Type) [Fintype ι] [Fintype
    κ] [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : NSAux11.PointBounds ι s (NSAux11.cardFin ι n s k) → NSAux11.Struct16 ι κ φ s → ℤ), (∀ c, (ρ
        c).totalDegree ≤ k) →
    NSAux11.ModEqZMODPow p n y' (NSAux11.absEqZero (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : Mon
        (fun _ : κ => n)) (A : Alg (ModP.Fbar p) (NSAux11.absInrInl ι κ φ n s)) (r3 : ℝ),
      3 * NSAux11.eqZeroOneMul k s * N < wdeg p 1 B → A ∈ wtLE p _ _ 1 r3 → k * wdeg p 1 B + r3 < N →
      NSAux11.ExistsMemTruncJets p N y' (foldrSupAtomInrEqGt κ n i ⊓ NSAux11.atomInlFilterEq κ n) (NSAux11.renameInlOneEq
          (κ := κ) (φ := φ) (s := s) p n
        (ev (ModP.Fbar p) (fun _ : κ => n) (fun c => aeval (genPt p (fun _ : ι => n)
            (ModP.Fbar p)) (ρ c))
          (monomial B 1)) * A)

def FintypeDecidableImpFintypeCardLe2 : Prop := NSAux11.FintypeDecidableEqFact → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ]
    [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : NSAux11.PointBounds ι s (NSAux11.cardFin ι n s k) → NSAux11.Struct16 ι κ φ s → ℤ), (∀ j, j <
        s → ∀ f, (u j f).totalDegree ≤ k) →
    NSAux11.ModEqZMODPow p n y' (NSAux11.absEqZero (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : Alg (ModP.Fbar p) (NSAux11.absInrInl ι κ φ n s))
        (r3 : ℝ),
      0 ≤ gg → (gg + 3 * NSAux11.eqZeroOneMul k s) * N < E → A ∈ wtLE p _ _ 1 r3 → k * (E : ℝ) + r3 <
          N →
      NSAux11.ExistsMemTruncJets p N y' (foldrSupAtomInrEqGt κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg
          + NSAux11.eqZeroOneMul k s)))
        (NSAux11.renameInlOneEq (κ := κ) (φ := φ) (s := s) p n (inclOf p _ _ (MvPolynomial.map
            (Int.castRingHom _)
            (u i f))) ^ E * A)

def FintypeDecidableImpFintypeCardLe : Prop := NSAux11.FintypeDecidableEqFact → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ]
    [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : NSAux11.PointBounds ι s (NSAux11.cardFin ι n s k) → NSAux11.Struct16 ι κ φ s → ℤ),
    NSAux11.ModEqZMODPow p n y' (NSAux11.absEqZero (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : Alg (ModP.Fbar p) (fun _ : ι => n)) (A : Alg (ModP.Fbar p)
        (NSAux11.absInrInl ι κ φ n s)) (r4 r3 : ℝ),
      0 < (i : ℕ) → C ∈ wtLE p _ _ 1 r4 → A ∈ wtLE p _ _ 1 r3 → r4 + r3 < N →
      ∃ S : Finset (Mon (fun _ : ι => n)), (∀ J ∈ S, wdeg p 1 J ≤ 2 * NSAux11.eqZeroOneMul k s * N ∧
          NSAux11.renameInrInlEq (κ := κ) (φ := φ) p i (D p (ModP.Fbar p) J C) *
            ev (ModP.Fbar p)
                (fun _ : ι => n) (NSAux11.eqInlSub (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈ wtLE p _ _ 1 r4 ∧
          ∀ i' : Fin s, i' < i → NSAux11.renameInrInlEq (κ := κ) (φ := φ) p i (D p (ModP.Fbar p)
              J C) *
            ev (ModP.Fbar p)
                (fun _ : ι => n) (NSAux11.eqInlSub (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈
              wtLE p _ _ (indWt (NSAux11.filterEqGtAbsInr κ i')) (2 * NSAux11.eqZeroOneMul k s * N)) ∧
        NSAux11.ExistsMemTruncJets p N y' (foldrSupAtomInrEqGt κ n i) (NSAux11.renameInlOneEq (κ := κ) (φ := φ) (s := s)
            p n C * A -
          ∑ J ∈ S, NSAux11.renameInrInlEq (κ := κ) (φ := φ) p i (D p (ModP.Fbar p) J C) *
            ev (ModP.Fbar p)
                (fun _ : ι => n) (NSAux11.eqInlSub (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) * A)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def FinEqTrue (x : ImpFinImpFinMul ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + NSAux11.oneDivMul2 k / k ≤ maxOneGe x l ∧ (maxOneGe x l : ℝ) ≤ τ l +
      NSAux11.oneDivMul2 k / k + 3 / Pred13.sz k) ∧
  (∀ i : Fin s, γ i + 2 * NSAux11.oneDivMul2 k ≤ oneDivVariable x i)

open Classical in
def FinEqTrueImpZero (x : ImpFinImpFinMul ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, NSAux11.eqZeroMulAdd k s (i + 1) (oneDivVariable x i) + NSAux11.eqZeroOneDivMul k s (i + 1) *
      NSAux11.oneDivMul2 k ≤
      ∑ f ∈ Finset.univ.filter
          (fun f => x.2.2.2 i f = true), dq i f * NSAux11.def5 k s (i + 1)
          (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * NSAux11.def5 k s (i + 1) (x.2.2.1 i f) ≤ NSAux11.eqZeroOneDivMul k s (i + 1) *
          (k : ℝ) ^ 2 / 3)
end

def FintypeCardLe5 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      LePosZero ι κ φ n s k →
  k < Pred13.sz k ∧ ∀ x : ImpFinImpFinMul ι φ s k, (eqStructEq ι κ φ n s k x).WellFormed

def FintypeCardLe4 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ),
    Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (f3 : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧
      τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ f3 j f ∧ f3 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f,
        g j f * f3 j f) →
    ∃ x : ImpFinImpFinMul ι φ s k, FinEqTrue x g τ γ ∧ FinEqTrueImpZero x (fun i f => f3 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (Pred13.sz k : ℝ) ≤ f3 i f)

def FintypeCardLeImpCard : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      LePosZero ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : ImpFinImpFinMul ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : NSAux11.PointBounds ι s (NSAux11.cardFin ι n s k) → NSAux11.Struct16 ι κ φ s → ℤ),
    FinEqTrue x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    Pred13.sz k < p → (Pred13.sz k : ℝ) ≤ N → N ^ 3 ≤ p → NSAux11.ModEqZMODPow p n y'
        (NSAux11.absEqZero (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (NSAux11.eqZeroMulDef k s (i + 1) N) → Alg (ModP.Fbar p)
        (fun _ : ι => n)),
      (∀ a, P a ∈ NSAux11.wtLEOneWtLE p n k
          (fun c => aeval (genPt p (fun _ : ι => n) (ModP.Fbar p)) (ρ c)) τ γ
          (fun j f => inclOf p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : Alg (ModP.Fbar p) (NSAux11.absInrInl ι κ φ n s), R ∈ wtLE p _ _ (indWt
          (NSAux11.filterEqGtAbsInr κ i)) (NSAux11.oneAddMulSubMul k s
          (i + 1) * N) →
        R ∈ wtLE p _ _ 1 (NSAux11.eqZeroAddPowAdd k s (i + 1) * N) →
        ∃ h : (∏ a, NSAux11.renameInlOneEq (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ TruncJets p
            (NSAux11.absInrInl ι κ φ n s)
            (ModP.Fbar p) N,
          (⟨_, h⟩ : TruncJets p (NSAux11.absInrInl ι κ φ n s) (ModP.Fbar p) N) ∈ absAtomEqGtAbsEq p
              (NSAux11.absInrInl ι κ φ n s) N y'
              (eqInrAbsZeroInl κ n x i)

def FintypeCardLe : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : ImpFinImpFinMul ι φ s k) (p : ℕ) [Fact p.Prime]
      (N : ℝ),
    FinEqTrue x g τ γ → (Pred13.sz k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → Alg (ModP.Fbar p)
        (fun _ : ι => n)),
    (m : ℝ) ≤ NSAux11.eqZeroOneDivMul k s (i + 1) * N → (∀ a, P a ∈ wtLE p _ _ 1 k ⊓ wtLE p _ _ τ (γ i)) →
    ∀ R : Alg (ModP.Fbar p) (NSAux11.absInrInl ι κ φ n s), R ∈ wtLE p _ _ (indWt
        (NSAux11.filterEqGtAbsInr κ i)) (NSAux11.oneAddMulSubMul k s
        (i + 1) * N) →
      (∏ a, NSAux11.renameInlOneEq (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        wtLT p (NSAux11.absInrInl ι κ φ n s) (ModP.Fbar p)
                (fun l => (memFilterEqZero κ x i l : ℝ)) (NSAux11.eqZeroMulAdd k s
                (i + 1) (oneDivVariable x i) * N)

def FintypeDecidableImpFintypeCard : Prop := NSAux11.FintypeDecidableEqFact → FintypeCardLe →
    NSAux11.FintypeImpMvPolynomial → FintypeDecidableImpFintypeCardLe3 →
    FintypeDecidableImpFintypeCardLe2 → FintypeDecidableImpFintypeCardLe → FintypeCardLeImpCard

def FintypeOneLe : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (x : ImpFinImpFinMul ι φ s k), 1 ≤ k →
  ∀ l, (eqStructEq ι κ φ n s k x).τ l ≤ 1

def ImpFintypeCard : Prop := NSAux11.FintypeMvPolynomialImpCardLe → ∀ (ι κ φ : Type) [Fintype ι] [Fintype
    κ] [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      LePosZero ι κ φ n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ)
      (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : ImpFinImpFinMul ι φ s k),
    (((Q + 1) * Pred13.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ logPlus (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * Pred13.sz k : ℕ) : ℝ) * (logPlus
        (y l) - e l * Real.log q) ≤ J) →
    (∀ i, SmallPoly k ((Q + 1) * Pred13.sz k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) →
        FinEqTrue x g τ γ →
    ZeroEqZero (eqStructEq ι κ φ n s k x) Q J q (NSAbsInlEq3.absInlEqGtZero (s := s) (k := k) n y w
        ρ pl) (NSAbsInlEq3.absInrInl2 (s := s) (k :=
        k) n e pl)

end ExplicitBounds2.NSFactPrimeLt
