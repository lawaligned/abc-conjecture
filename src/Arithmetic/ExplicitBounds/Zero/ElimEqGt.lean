import Arithmetic.ExplicitBounds.Zero.VarTEqGt

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open MvPolynomial NSAux32 CoreLib.JetTheory.Jet
open Fintype (card)

def zeroDefZero {ι : Type} (m : ℕ) (i : ι) : VarT fun _ : ι => m + 1 := ⟨(i, 0), Nat.succ_pos m⟩

def oneAddOneDefSumMem {ι : Type} (m : ℕ) (v : ι × Fin m) : VarT fun _ : ι => m + 1 :=
  ⟨(v.1, (v.2 : ℕ) + 1), by simp⟩

def sumMemSupportRenameEq (p : ℕ) (K : Type) [Field K] {ι : Type} {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : NSEq.mvPolynomialFinDef (MvPolynomial (Fin n) K) n m) : NSEq.AlgEqGt K (m + 1)
        ι :=
  ∑ b ∈ q.support, rename (fun i => zeroDefZero m (e.symm i)) (q.coeff b) *
    (∏ i, X (zeroDefZero m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (NSEq.oneEqPowOne p i)
        b)) *
    ∏ v ∈ b.support, X (oneAddOneDefSumMem m (e.symm v.1, v.2)) ^ b v

def restrictSupportAbsLe (p : ℕ) (K : Type) [Field K] (n m : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  restrictSupport K {a | ∀ i, a i ≤ p ^ m}

def elimEqGt3 {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (i : Fin n) :
        MvPolynomial (Fin n) (WittVector p K) :=
  Sum.elim (fun _ => X i) (fun k => rename e (ρ k)) (e.symm i)

def eqGtPderivDetMap {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (WittVector p K)) : MvPolynomial (Fin n) K :=
  ((Matrix.of fun i j => pderiv j (f i)).det).map (WittVector.constantCoeff (p := p) (R := K))

def sumMemSupport9 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → NSEq.mvPolynomialFinDef (MvPolynomial (Fin n) K) n m) (q :
        NSEq.mvPolynomialFinDef (MvPolynomial (Fin n) K) n m) :
    NSEq.mvPolynomialFinDef (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ q.support, C (q.coeff b * (∏ i, X i ^ (D * p ^ m - Finsupp.weight (NSEq.oneEqPowOne p
      i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (NSEq.addOneMul p) b)) * ∏ v ∈ b.support, η v ^ b v

def LeImpAdd : Prop := ∀ g δ l y n : ℕ, n ≤ g → (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y

def FactPrimeFieldCharPFintype : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (g δ l y : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν))), CommRingAlgebraFinImpFin p K → FactPrimeZero →
  ∀ η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
    NSEq.mvPolynomialFinDef (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ v, Pred19 (NSEq.addOneMul p) (NSEq.addOneMul p v) (η v) ∧ ∀ b, ((η v).coeff
      b).totalDegree ≤
    4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * NSEq.addOneMul p v) →
  0 < card ν → card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
  (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  let n := card (σ ⊕ ν); let m := 2 ^ l; let D := l + 10 * g + 10; let W := g * 2 ^ l * D
  ∃ q : NSEq.mvPolynomialFinDef (MvPolynomial (Fin n) K) n m, q ≠ 0 ∧ (∀ b, q.coeff b ∈
      restrictSupportAbsLe p K n m) ∧
    (∀ b ∈ q.support, ∀ i, Finsupp.weight (NSEq.oneEqPowOne p i) b ≤ (l + 10 * n + 10) * p ^ m)
        ∧
    Pred19 (NSEq.addOneMul p) (W * p ^ m) q ∧
    (∀ (e' : Fin n → ℤ) i₀, Pred19 (NSEq.oneEqPowOne p i₀) ((l + 10 * n + 10 + ∑ i, (e' i).natAbs)
        * p ^ m)
      (NSEq.aevalEqGtEqGtEq p _ m e' i₀ q)) ∧
    ∀ b, (∃ i, Finsupp.weight (NSEq.oneEqPowOne p i) b + (y + 4) * p ^ m < l * p ^ m) →
      (sumMemSupport9 p K D (W * p ^ m) (eqGtPderivDetMap (p := p) (elimEqGt3 e ρ)) η
          q).coeff b = 0

def FactPrimeFieldDecidableEqEquiv : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    [DecidableEq ι]
  (n : ℕ) (e : ι ≃ Fin n) (m D : ℕ) (q : NSEq.mvPolynomialFinDef (MvPolynomial (Fin n) K) n m),
  (∀ b, q.coeff b ∈ restrictSupportAbsLe p K n m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (NSEq.oneEqPowOne p i) b ≤ D * p ^ m) →
    ∀ a ∈ (sumMemSupportRenameEq p K e m D q).support, ∀ l, pdeg p a l ≤ (D + 1) * p ^ m

def FactPrimeFieldEquivFin : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ)
  (e : ι ≃ Fin n) (m D : ℕ) (q : NSEq.mvPolynomialFinDef (MvPolynomial (Fin n) K) n m),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (NSEq.oneEqPowOne p i) b ≤ D * p ^ m) → q ≠ 0 →
      sumMemSupportRenameEq p K e m D q ≠ 0

def FactPrimeField3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (l y D w : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
  (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
      NSEq.mvPolynomialFinDef (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l)),
  (∀ (A : Type) [CommRing A] [Algebra K A] (x : WittPt p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
    (NSEq.eval₂HomMapAlgebraMap p K x (Matrix.of fun i j => pderiv j (elimEqGt3 e ρ i)).det).coeff
      0 ^ (2 * NSEq.addOneMul p v) * (x v.1).coeff (v.2 + 1) = eval₂ (aeval
          fun l => (x l).coeff 0).toRingHom
        (fun v' => (NSEq.eval₂HomMapAlgebraMap p K x (elimEqGt3 e ρ v'.1)).coeff (v'.2 + 1)) (η v)) →
  ∀ q : NSEq.mvPolynomialFinDef (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (NSEq.oneEqPowOne p i) b ≤ D * p ^ (2 ^ l)) → Pred19
      (NSEq.addOneMul p) w q →
  (∀ b, (∃ i, Finsupp.weight (NSEq.oneEqPowOne p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
    (sumMemSupport9 p K D w (eqGtPderivDetMap (p := p) (elimEqGt3 e ρ)) η q).coeff b = 0) →
  ExistsEval₂HomMapAlgebraMapGenPt p (2 ^ l) K ρ (card ν * (l - y - 4)) (sumMemSupportRenameEq p K e (2 ^ l) D q)

def FactPrimeField33 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  NSEq.CommRingAlgebraSubmodule2 p K ∧ NSEq.CommRingAlgebraSubmodule p K ∧ NSEq.CommRingAlgebraSubmoduleCoeffMem p K →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin (card ι)) (l g m D W : ℕ)
    (q : NSEq.mvPolynomialFinDef (MvPolynomial (Fin (card ι)) K) (card ι) m),
  card ι ≤ g → l + 10 * card ι + 10 ≤ D → card ι ≤ W →
      (∀ b, q.coeff b ∈ restrictSupportAbsLe p K (card ι) m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (NSEq.oneEqPowOne p i) b ≤ D * p ^ m) → Pred19
      (NSEq.addOneMul p) (W * p ^ m) q →
  (∀ (e' : Fin (card ι) → ℤ) i₀, Pred19 (NSEq.oneEqPowOne p i₀) ((l + 10 * card ι + 10 + ∑ i, (e'
      i).natAbs) * p ^ m)
      (NSEq.aevalEqGtEqGtEq p _ m e' i₀ q)) →
  ∀ e' ε N, EqZeroAnd p D W e' ε N →
    ExistsMemWtLE p m K (sumMemSupportRenameEq p K e m D q) D (5 * W + D + 3 * ∑ l, (e' l).natAbs) e' ε N

def FactPrimeImpFactPrime2 : Prop := FactPrimeFieldCharPFintype → FactPrimeFieldDecidableEqEquiv → FactPrimeFieldEquivFin →
  FactPrimeField3 → FactPrimeField33 → FactPrimeField36

end ExplicitBounds2.NS393.Zero4
