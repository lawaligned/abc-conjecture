import Arithmetic.ExplicitBounds.NSEq.NullLeNullEq

noncomputable section

namespace ExplicitBounds2.NSEq

open CoreLib CoreLib.JetTheory.Jet MvPolynomial NumberField IsDedekindDomain

abbrev heightOneSpectrumSectionVariable (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)

section

variable {L : Type} [Field L] [NumberField L]

def subLogValuation (w : heightOneSpectrumSectionVariable L) (y : L) : ℤ := -WithZero.log (w.valuation L y)

def LiesOver2 (w : heightOneSpectrumSectionVariable L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal

def divDefValuationLe (w : heightOneSpectrumSectionVariable L) (q : ℕ) (y : L) : ℝ :=
  (subLogValuation w y : ℝ) / (subLogValuation w (q : L) : ℝ)

def ValuationLeOne (w : heightOneSpectrumSectionVariable L) (g : L ≃ₐ[ℚ] L) : Prop :=
  ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1

def ImpEqDef (w : heightOneSpectrumSectionVariable L) (y : L) : Prop := ∀ g, ValuationLeOne w g → g y = y

end

def eval₂HomCastRingHomElimEqGt {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) :
    MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)

def eval₂Eval₂HomCastRingHomElimEqGtDef {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (eval₂HomCastRingHomElimEqGt c x) Θ

def LtCoeffEq {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j = b.coeff j

def ExistsMvPolynomialNeZeroAnd {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Arithmetic2.SmallPoly κ m J H ∧ aeval t H = 0

def CommRingAlgebraFbar (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν) (Q₀ : Alg (ModP.Fbar p) fun _ : σ => n)
    (R : Alg (ModP.Fbar p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ModP.Fbar p) S] (x : WittPt p (σ ⊕ ν) S) (y : WittPt p ζ S),
    IsUnit ((aeval x D).coeff 0) → (∀ w, LtCoeffEq n (aeval x D * y w) (aeval x (b w))) →
    ev (ModP.Fbar p) _ (fun l => x (.inl l)) Q₀ =
      (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev (ModP.Fbar p) _ y R

def ImpMvPolynomialOption (σ ν ζ φ : Type) (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (t : σ ⊕ ν → ℚ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ)
    (bi : Option φ → ν) (cls : Nat.Primes → φ) (M : ℤ), J₀ ≤ J →
    (∀ l, Height.logHeight₁ (t l) ≤ k * J) → Arithmetic2.SmallPoly k Q J D → (∀ f w, Arithmetic2.SmallPoly k
        Q J (b f w)) →
    aeval t D ≠ 0 → (∀ f, t (.inr (bi f)) ≠ 0) →
    (∀ (q : Nat.Primes) w, 0 ≤ padicValRat q (aeval t (b (some (cls q)) w) / aeval t D)) →
    (∀ w, Q * Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J) →
    J / k ≤ (∑ᶠ q : Nat.Primes,
        (padicValRat q (t (.inr (bi (some (cls q))))) : ℝ) * Real.log (q : ℕ)) -
      Real.log |(t (.inr (bi none)) : ℝ)| →
    M ≠ 0 → Arithmetic2.logPlus M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
      ∃ (Q₀ : Alg (ModP.Fbar p) fun _ : σ => n) (R : Option φ → Alg (ModP.Fbar p) fun _ : ζ => n),
        Q₀ ≠ 0 ∧ Q₀ ∈ wtLE p _ _ 1 k ∧ ∀ f, R f ∈ wtLE p _ _ 1 k ∧
            CommRingAlgebraFbar p n D (b f) (bi f) Q₀ (R f)) →
    ExistsMvPolynomialNeZeroAnd κ m J fun l => t (.inl l)

def FintypeZeroLt2 : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q, ImpMvPolynomialOption σ ν ζ φ n k κ m J₀ Q

structure MvPolynomialPolynomialMvPolynomialImp (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  fn55 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  impPolynomialMvPolynomial2 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  impPolynomialMvPolynomial : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  field129 : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (impPolynomialMvPolynomial2 f i).Monic

namespace MvPolynomialPolynomialMvPolynomialImp

variable {γ σ ν η ζ φ : Type} (𝒜 : MvPolynomialPolynomialMvPolynomialImp γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)

def Pred57 : Prop :=
  ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (eval₂HomCastRingHomElimEqGt c x 𝒜.D) →
    eval₂Eval₂HomCastRingHomElimEqGtDef c x Θ 𝒜.W = 0 →
    IsUnit (eval₂Eval₂HomCastRingHomElimEqGtDef c x Θ (Polynomial.derivative 𝒜.W)) ∧
      ∀ f i, eval₂Eval₂HomCastRingHomElimEqGtDef c x (eval₂Eval₂HomCastRingHomElimEqGtDef c x Θ (𝒜.fn55 f i)) (𝒜.impPolynomialMvPolynomial2 f i) = 0

def IsForm (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : Alg (ModP.Fbar p) fun _ : σ => n)
    (R : Alg (ModP.Fbar p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ModP.Fbar p) S] (x : WittPt p (σ ⊕ ν) S) (Θ : WittVector p S)
    (Y : η → S) (Z : WittPt p ζ S) (β : S), IsUnit ((eval₂HomCastRingHomElimEqGt c x 𝒜.D).coeff 0) →
    LtCoeffEq n (eval₂Eval₂HomCastRingHomElimEqGtDef c x Θ 𝒜.W) 0 →
    (∀ i, (eval₂HomCastRingHomElimEqGt c x 𝒜.D).coeff 0 * Y i = (eval₂Eval₂HomCastRingHomElimEqGtDef c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, LtCoeffEq n (eval₂HomCastRingHomElimEqGt c x 𝒜.D * Z i)
      (eval₂Eval₂HomCastRingHomElimEqGtDef c x (eval₂Eval₂HomCastRingHomElimEqGtDef c x Θ (𝒜.fn55 f i)) (𝒜.impPolynomialMvPolynomial f i))) →
    (eval₂HomCastRingHomElimEqGt c x 𝒜.D).coeff 0 * β = (eval₂Eval₂HomCastRingHomElimEqGtDef c x Θ (𝒜.be f)).coeff 0 →
    ev (ModP.Fbar p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) *
          ev (ModP.Fbar p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R

variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)

def defEqEval₂Eval₂HomCastRingHomElimEqGtDef (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] : σ ⊕ ν → L := fun l => (t l : L)

def eval₂Eval₂HomCastRingHomElimEqGtDefDefEqDiv2 (f : φ) (i : η) : L :=
  eval₂Eval₂HomCastRingHomElimEqGtDef c (defEqEval₂Eval₂HomCastRingHomElimEqGtDef t L) ϑ (𝒜.y f i) / eval₂HomCastRingHomElimEqGt c (defEqEval₂Eval₂HomCastRingHomElimEqGtDef t L) 𝒜.D

def eval₂Eval₂HomCastRingHomElimEqGtDefDefEqDiv (f : φ) : L :=
  eval₂Eval₂HomCastRingHomElimEqGtDef c (defEqEval₂Eval₂HomCastRingHomElimEqGtDef t L) ϑ (𝒜.be f) / eval₂HomCastRingHomElimEqGt c (defEqEval₂Eval₂HomCastRingHomElimEqGtDef t L) 𝒜.D

def eval₂Eval₂HomCastRingHomElimEqGtDefDefEqDef (f : φ) (i : ζ) : L := eval₂Eval₂HomCastRingHomElimEqGtDef c (defEqEval₂Eval₂HomCastRingHomElimEqGtDef t L) ϑ (𝒜.fn55 f i)

def eval₂Eval₂HomCastRingHomElimEqGtDefDiv (f : φ) (i : ζ) : L :=
  eval₂Eval₂HomCastRingHomElimEqGtDef c (defEqEval₂Eval₂HomCastRingHomElimEqGtDef t L) (𝒜.eval₂Eval₂HomCastRingHomElimEqGtDefDefEqDef c t ϑ f i) (𝒜.impPolynomialMvPolynomial f i) /
    eval₂HomCastRingHomElimEqGt c (defEqEval₂Eval₂HomCastRingHomElimEqGtDef t L) 𝒜.D

end MvPolynomialPolynomialMvPolynomialImp

def ZeroLtImpExistsFintype : Prop :=
  ∀ (δ n : ℕ), 0 < n → ∃ C : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν]
    [Fintype η] [Fintype ζ] [Fintype φ] (𝒜 : MvPolynomialPolynomialMvPolynomialImp γ (σ ⊕ ν) η ζ φ) (arg48 k : ℕ), 0 < k →
    𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.impPolynomialMvPolynomial2 f i).natDegree ≤ δ) →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J →
      (∀ g, Q * Arithmetic2.logPlus (c g) ≤ J) → 𝒜.Pred57 c → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
      eval₂HomCastRingHomElimEqGt c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.impPolynomialMvPolynomial2 f i).map (eval₂HomCastRingHomElimEqGt c t)).Separable) →
      M ≠ 0 → Arithmetic2.logPlus M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes)
        (cls : Nat.Primes → φ) (w : Nat.Primes → heightOneSpectrumSectionVariable L) (τ : L →+* ℂ),
        Nat.card (L ≃ₐ[ℚ] L) ≤ δ →
        (𝒜.W.map (eval₂HomCastRingHomElimEqGt c (MvPolynomialPolynomialMvPolynomialImp.defEqEval₂Eval₂HomCastRingHomElimEqGtDef t L))).Splits →
        (∀ f i, ((𝒜.impPolynomialMvPolynomial2 f i).map (eval₂HomCastRingHomElimEqGt c (MvPolynomialPolynomialMvPolynomialImp.defEqEval₂Eval₂HomCastRingHomElimEqGtDef t L))).Splits) →
        eval₂Eval₂HomCastRingHomElimEqGtDef c (MvPolynomialPolynomialMvPolynomialImp.defEqEval₂Eval₂HomCastRingHomElimEqGtDef t L) ϑ 𝒜.W = 0 →
        (∀ f, 𝒜.eval₂Eval₂HomCastRingHomElimEqGtDefDefEqDiv c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) →
        ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, LiesOver2 (w q) q ∧ (∀ i, (w q).valuation L (𝒜.eval₂Eval₂HomCastRingHomElimEqGtDefDefEqDiv2 c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.eval₂Eval₂HomCastRingHomElimEqGtDefDiv c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.field129 (cls q) = false → δ < (q : ℕ) ∧
            ∀ i, ImpEqDef (w q) (𝒜.eval₂Eval₂HomCastRingHomElimEqGtDefDefEqDef c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.eval₂Eval₂HomCastRingHomElimEqGtDefDefEqDiv2 c t ϑ 𝒜.inf i)‖) ≤ J) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.eval₂Eval₂HomCastRingHomElimEqGtDefDiv c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (divDefValuationLe (w q) q (𝒜.eval₂Eval₂HomCastRingHomElimEqGtDefDefEqDiv c t ϑ (cls q)) - 1 -
            if 𝒜.field129 (cls q) then (C * (arg48 + 1) : ℝ) else 0) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝒜.eval₂Eval₂HomCastRingHomElimEqGtDefDefEqDiv c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : Alg (ModP.Fbar p) fun _ : σ => n)
            (R : φ → Alg (ModP.Fbar p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ wtLE p _ _ 1 k ∧ ∀ f, R f ∈ wtLE p _ _ 1 k ∧
              R f ∈ wtLE p _ _ (Sum.elim 0 1) arg48 ∧ 𝒜.IsForm c p n f Q₀ (R f)) →
        ExistsMvPolynomialNeZeroAnd κ m J fun l => t (.inl l)

structure MvPolynomialFinPolynomial (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  field27 : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  le18 : ∀ β, rk β ≤ s
  rootEqZero : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i

namespace MvPolynomialFinPolynomial

variable {γ Φ B : Type} {s : ℕ} (𝓜 : MvPolynomialFinPolynomial γ s Φ B) (c : γ → ℤ)

def elimParPos {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S :=
  fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)

def Pred57 : Prop :=
  ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S), IsUnit (eval₂HomCastRingHomElimEqGt c T 𝓜.dl) →
    eval₂Eval₂HomCastRingHomElimEqGtDef c T Θ 𝓜.W = 0 →
    (∀ f, eval₂HomCastRingHomElimEqGt c T 𝓜.dl * v f = eval₂Eval₂HomCastRingHomElimEqGtDef c T Θ (𝓜.el f)) →
    IsUnit (eval₂Eval₂HomCastRingHomElimEqGtDef c T Θ (Polynomial.derivative 𝓜.W)) ∧
    (∀ f, v f * v (𝓜.inv f) = 1 ∧
      eval₂Eval₂HomCastRingHomElimEqGtDef c T (eval₂Eval₂HomCastRingHomElimEqGtDef c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.field27 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, eval₂HomCastRingHomElimEqGt c (𝓜.elimParPos v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * eval₂HomCastRingHomElimEqGt c (𝓜.elimParPos v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) *
          eval₂HomCastRingHomElimEqGt c (𝓜.elimParPos v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.field27 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.field27 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

variable {L : Type} [Field L] [NumberField L]

def value2 (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  eval₂Eval₂HomCastRingHomElimEqGtDef c (fun i => (t i : L)) ϑ (𝓜.el f) / eval₂HomCastRingHomElimEqGt c (fun i => (t i : L)) 𝓜.dl

open Classical in
def valuationValue2Eq (t : Fin s → ℚ) (ϑ : L) (w : heightOneSpectrumSectionVariable L) (β : B) : ℝ :=
  if ∀ i, w.valuation L (𝓜.value2 c t ϑ (𝓜.fr β i)) = 1 then 0 else 1

end MvPolynomialFinPolynomial

def FintypeFintypeImp : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : MvPolynomialFinPolynomial γ s Φ B) (k : ℕ),
    0 < s → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J →
      (∀ g, Q * Arithmetic2.logPlus (c g) ≤ J) → 𝓜.Pred57 c → (∀ i, Height.logHeight₁ (t i) ≤ k * J) →
      eval₂HomCastRingHomElimEqGt c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (eval₂HomCastRingHomElimEqGt c t)).Separable) →
      E ≠ 0 → Q * Arithmetic2.logPlus E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → heightOneSpectrumSectionVariable L)
        (β : Nat.Primes → B) (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k →
        (𝓜.W.map (eval₂HomCastRingHomElimEqGt c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (eval₂HomCastRingHomElimEqGt c fun i => (t i : L))).Splits) →
        eval₂Eval₂HomCastRingHomElimEqGtDef c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, LiesOver2 (w q) q ∧
          (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, ImpEqDef (w q) (𝓜.value2 c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (divDefValuationLe (w q) q (𝓜.value2 c t ϑ (𝓜.field27 (β q))) -
            𝓜.valuationValue2Eq c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.value2 c t ϑ (𝓜.field27 βi))‖ →
        ExistsMvPolynomialNeZeroAnd κ m J t

end ExplicitBounds2.NSEq
