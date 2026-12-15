import Arithmetic.V.EffectiveForm.AlgOfSize
import Arithmetic.ExplicitBounds.FactPrimeFieldCharPZero.SumPowWeight
import Arithmetic.ExplicitBounds.NSEq.AlgEqGt
import Arithmetic.ExplicitBounds.NSEq.LogValue

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V MvPolynomial NSAux32 CoreLib.JetTheory.Jet Arithmetic2.V.EffectiveForm
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def pow4 (j : ℕ) : ℕ := p ^ j * (m + 1 - j)

def Pred43 {ι S : Type} [CommRing S] (w : ℕ) (P : Alg S fun _ : ι => m + 1) : Prop :=
  ∀ a ∈ P.support, w ≤ Finsupp.weight (fun v => pow4 p m v.1.2) a

def eq7 {ι S : Type} [CommRing S] (w : ℕ) (P : Alg S fun _ : ι => m + 1) : Alg S fun _ : ι => m + 1 :=
  weightedHomogeneousComponent (fun v => pow4 p m v.1.2) w P

def mulSum {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) :
    (Alg S fun _ : ι => m + 1) →ₐ[S] Alg S fun _ : κ => m + 1 :=
  aeval fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩

def shift {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : WittPt p ι S) (Q :
    NSEq.AlgEqGt K (m + 1) ι) :
    Alg S fun _ : ι => m + 1 := ev K _ (WittPt.map (C : S →+* Alg S fun _ : ι => m + 1) x + genPt p _ S) Q

def VarTEqGt {ι κ S : Type} [Fintype κ] [CommRing S] (x : WittPt p ι S) (J : ι → κ → S)
    (x' : WittPt p ι (Alg S fun _ : κ => m + 1)) : Prop :=
        ∀ v : VarT fun _ : ι => m + 1, Pred43 p m (pow4 p m v.1.2 + 1)
  ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2 - mulSum p m J (X v))

def ExistsVarTAnd (K : Type) [Field K] {ι κ S : Type} [Fintype κ] [CommRing S] [Algebra K S] (x : WittPt p ι S)
    (J : ι → κ → S) :
    Prop := ∀ t, ∃ x', VarTEqGt p m x J x' ∧ ∀ f : NSEq.AlgEqGt K (m + 1) ι, ev K _ x f = 0
        →
        Pred43 p m t (ev K _ x' f)

def eqGt {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) :
    MvPolynomial (σ ⊕ ν) R :=
  (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det

def ExistsEval₂HomMapAlgebraMapGenPt (K : Type) [Field K] {σ ν : Type} [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ : ℕ) (Q : NSEq.AlgEqGt K (m + 1) (σ
        ⊕ ν)) : Prop :=
  ∃ E : ℕ, (NSEq.eval₂HomMapAlgebraMap p K (genPt p
      (fun _ : σ ⊕ ν => m + 1) K) (eqGt ρ)).coeff 0 ^ E * Q ∈
      Ideal.span
    (ev K (fun _ : ν => m + 1) (fun i =>
        NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
      {P | P ∈ wtGE p (fun _ : ν => m + 1) K 1 θ})

def ExistsMemWtLE (K : Type) [Field K] {ι : Type} [Fintype ι] (Q : NSEq.AlgEqGt K (m + 1) ι)
    (D k : ℕ)
    (e : ι → ℤ) (ε N : ℕ) : Prop :=
  ∃ R ∈ wtLE p (fun _ : Option ι ⊕ ι => m + 1) K 1 k,
      ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : WittPt p ι A)
    (u : WittVector p A) (t : ι → A), (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
    (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
        (∀ l, NSEq.LtCoeffEq (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
    u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l)) R

def EqZeroAnd {ι : Type} [Fintype ι] (D W : ℕ) (e : ι → ℤ) (ε N : ℕ) : Prop :=
  (e = 0 ∧ ε = 0 ∧ N = 0) ∨ ((∃ l, ¬ (p : ℤ) ∣ e l) ∧ ε = 0 ∧ N = D + 2 * ∑ l, (e l).natAbs) ∨
    (ε = 1 ∧ N = W + ∑ l, (e l).natAbs)

def NeZeroAndMemSupport (K : Type) [Field K] {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (D W θ : ℕ)
    (Q : NSEq.AlgEqGt K (m + 1) (σ ⊕ ν)) : Prop :=
  Q ≠ 0 ∧ (∀ a ∈ Q.support, ∀ l, pdeg p a l ≤ (D + 1) * p ^ m) ∧ ExistsEval₂HomMapAlgebraMapGenPt p m K ρ θ Q ∧
    ∀ e ε N, EqZeroAnd p D W e ε N → ExistsMemWtLE p m K Q D (5 * W + D + 3 * ∑ l, (e l).natAbs) e ε N
end Defs

def FactPrimeENNReal : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p →
  0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ → ∀ (i : Fin s) (y : ℕ),
    2 ^ 2 ^ y * FactPrimeFieldCharPZero.sumPowWeight p (m := 2 ^ l) x
      (fun b => Finsupp.weight (NSEq.oneEqPowOne p i) b +
          (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
          16 * FactPrimeFieldCharPZero.sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True)

def FactPrimeZero : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l y H : ℕ), 0 < s → 2 * 2 ^ l ≤ p →
  64 * s * H ≤ 2 ^ 2 ^ y → ∃ w₀ : ℕ, (∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (NSEq.addOneMul p) b ≤ w₀ ∧
      (l + 10 * s + 10 + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (NSEq.oneEqPowOne p
          i₀) b}.ncard) +
    H * {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (NSEq.addOneMul p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (NSEq.oneEqPowOne p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}.ncard
          <
    {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (NSEq.addOneMul p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (NSEq.oneEqPowOne p i) b ≤ (l + 10 * s + 10) * p ^ 2 ^ l}.ncard

def FactPrimeField14 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (s m g : ℕ)
  (f : Fin s → MvPolynomial (Fin s) (WittVector p K)), (∀ i, (f i).totalDegree ≤ g) →
  ∃ η : Fin s × Fin m → NSEq.mvPolynomialFinDef (MvPolynomial (Fin s) K) s m, (∀ v, Pred19
      (NSEq.addOneMul p) (NSEq.addOneMul p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (s + 1) * (g + 1) * NSEq.addOneMul p v) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (x : WittPt p (Fin s) A) (v : Fin s × Fin m),
      (NSEq.eval₂HomMapAlgebraMap p K x (Matrix.of
          fun i j => pderiv j (f i)).det).coeff 0 ^ (2 * NSEq.addOneMul p v) *
        (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
            (fun v' => (NSEq.eval₂HomMapAlgebraMap p K x (f v'.1)).coeff (v'.2 + 1)) (η v)

def FactPrimeField5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y : ℕ),
      0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
    (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y → ∃ Q, NeZeroAndMemSupport p (2 ^ l) K ρ (l + 10 * g + 10)
        (g * 2 ^ l * (l + 10 * g + 10)) (card ν * (l - y - 4)) Q

def FactPrimeField26 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι κ : Type) [Field K] [CommRing S]
    [Algebra K S]
  [Fintype κ] (Q : NSEq.AlgEqGt K (m + 1) ι) (x : WittPt p ι S) (J : ι → κ → S)
      (x' : WittPt p ι (Alg S fun _ : κ => m + 1)) (w : ℕ),
  Pred43 p m w (shift p m x Q) → VarTEqGt p m x J x' →
    Pred43 p m w (ev K _ x' Q) ∧ eq7 p m w (ev K _ x' Q) = mulSum p m J (eq7 p m w (shift p m x Q))

def FactPrimeCommRingCharPFintype : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (S ι κ : Type) [CommRing S] [CharP S p]
    [Fintype ι] [Fintype κ]
  (x : WittPt p ι S) (J : ι → κ → S), (VarTEqGt p m x J fun l => WittVector.map C (x l) +
      ∑ k, WittVector.teichmuller p (C (J l k)) * genPt p (fun _ : κ => m + 1) S k) ∧
    ∀ x', VarTEqGt p m x J x' → ∀ (μ : Type) (f : μ → MvPolynomial ι (WittVector p S)),
      VarTEqGt p m (fun i => eval x (f i)) (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k)
        fun i => eval₂ (WittVector.map C) x' (f i)

def FactPrimeField7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t : ℕ) (Ω ι κ : Type) [Field Ω]
    [CharP Ω p] [Fintype ι]
  [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : WittPt p ι Ω)
      (J : ι → κ → Ω),
  (∀ i ∉ T, NSEq.LtCoeffEq (m + 1) (eval x (ρ i)) 0) →
  Not_memAevalEq T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  (∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    ∃ x', VarTEqGt p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
        Pred43 p m t ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)

def FactPrimeField6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
      (x : WittPt p ι Ω)
  (J : ι → κ → Ω), (∀ i ∉ T, NSEq.LtCoeffEq (m + 1) (NSEq.eval₂HomMapAlgebraMap p K x (ρ i)) 0) →
  Not_memAevalEq T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  (∀ i ∉ T, ∀ k, ∑ l, (NSEq.eval₂HomMapAlgebraMap p K x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    ExistsVarTAnd p m K x J

def FactPrimeField18 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ μ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] [Fintype μ] (Q : NSEq.AlgEqGt K (m + 1) ι) (x : WittPt
      p ι Ω)
      (J : ι → κ → Ω) (w : ℕ),
  Pred43 p m w (shift p m x Q) → ExistsVarTAnd p m K x J →
      ∀ (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] (ν : ι → μ → Ω')
    (b : κ → μ → Ω'), mulSum p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a)
      ((eq7 p m w (shift p m x Q)).map (algebraMap Ω Ω')) =
          mulSum p m ν ((eq7 p m w (shift p m x Q)).map (algebraMap Ω Ω'))

def FactPrimeFieldCharPField : Prop := ∀ (p : ℕ) [Fact p.Prime] (m θ : ℕ) (K Ω σ ν μ : Type) [Field K]
    [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : NSEq.AlgEqGt K (m + 1) (σ ⊕ ν)) (x
      : WittPt p (σ ⊕ ν) Ω)
  (v : σ ⊕ ν → μ → Ω) (c : ν → Ω) (w : ℕ), ExistsEval₂HomMapAlgebraMapGenPt p m K ρ θ Q →
      (∀ i, NSEq.LtCoeffEq (m + 1) (NSEq.eval₂HomMapAlgebraMap p K x (ρ i)) 0) →
  (NSEq.eval₂HomMapAlgebraMap p K x (eqGt ρ)).coeff 0 ≠ 0 →
  (∀ i a, ∑ l, (NSEq.eval₂HomMapAlgebraMap p K x (pderiv l (ρ i))).coeff 0 * v l a = 0) →
    Pred43 p m w (shift p m x Q) → ∀ I ∈ (mulSum p m (fun l => Sum.elim (v l) fun k => if l =
      .inr k then c k else 0) (eq7 p m w (shift p m x Q))).support, θ * p ^ m ≤ ∑ k,
          pdeg p I (.inr k)

def FactPrimeCommRingAlgFin : Prop := ∀ (p : ℕ) [Fact p.Prime] (m n : ℕ) (S : Type) [CommRing S]
    (P : Alg S fun _ : Fin n => m + 1)
  (I : Mon fun _ : Fin n => m + 1) (a : Fin n → Fin n → S),
      (∀ I' ∈ P.support, toLex (pdeg p I') ≤ toLex (pdeg p I)) →
  (∀ i j, j < i → a i j = 0) → (mulSum p m a P).coeff I = (∏ i, a i i ^ pdeg p I i) * P.coeff I

def FactPrimeField23 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι μ : Type) [Field K] [CharP K p]
    [Fintype ι]
  [Fintype μ] (Q : NSEq.AlgEqGt K (m + 1) ι) (D k θ : ℕ) (e : ι → ℤ) (ε N : ℕ) (I : Mon
      fun _ : μ => m + 1),
  ExistsMemWtLE p m K Q D k e ε N → wdeg p 1 I ≤ θ →
    ∃ R ∈ wtLE p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ),
        ∀ (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : WittPt p ι Ω) (u : WittVector p Ω)
            (y : Option ι × μ → WittVector p Ω)
      (w : ℕ), (∀ l, (x l).coeff 0 ≠ 0) → u.coeff 0 ≠ 0 → (∀ l, t l * u' l = u ^ ε) →
      (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
      Pred43 p m w (shift p m x Q) → Finsupp.weight (fun v => pow4 p m v.1.2) I = w →
      u.coeff 0 ^ (N * p ^ m) * (mulSum p m (fun l a => (x l).coeff 0 *
          ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0))
          (eq7 p m w (shift p m x Q))).coeff I =
        (∏ l, (x l).coeff 0) ^ (D * p ^ m) * ev K _
            (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) R

abbrev OptionFinOptionFinDef (ι : Type) (r' r : ℕ) : Type :=
  ((Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r)) ⊕ Option (Fin r)

def Pred15 {σ κ Ω : Type} [DecidableEq σ] [Fintype κ] [Field Ω] {r' r : ℕ} (A : σ ⊕ Fin r → κ → Ω)
    (ν : σ ⊕ Fin r → Fin r' → Ω) (y : σ ⊕ Fin r → Fin r' ⊕ Fin r → Ω)
    (π : Option (Fin r) → Ω) : Prop :=
  (∀ a, ∃ b : κ → Ω, ∀ l, y l (.inl a) = π none * ν l a + ∑ k, A l k * b k) ∧
    ∀ j, ∃ (b : κ → Ω) (b' : Fin r' → Ω) (c : Fin r → Ω), c j = 1 ∧ (∀ i, j < i → c i = 0) ∧
      ∀ l, π (some j) * y l (.inr j) = ∑ k, A l k * b k + ∑ a,
          ν l a * b' a + Sum.elim (fun _ => 0) c l

def FactPrimeField4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω σ κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype κ] (r' r D W l' : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) (WittVector p K)) (Q : NSEq.AlgEqGt K (m + 1) (σ ⊕
      Fin r))
  (x : WittPt p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
  (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω), NeZeroAndMemSupport p m K ρ D W (l' + (r - 1) * (D + 1)) Q →
  (∀ i, NSEq.eval₂HomMapAlgebraMap p K x (ρ i) = 0) → (NSEq.eval₂HomMapAlgebraMap p K x (eqGt ρ)).coeff 0 ≠ 0 →
      (∀ l, (x l).coeff 0 ≠ 0) →
  (ExistsVarTAnd p m K x fun l k => (x l).coeff 0 * A l k) →
  (∀ i a, ∑ l, (NSEq.eval₂HomMapAlgebraMap p K x (pderiv l (ρ i)) * x l * ν (l, a)).coeff 0 = 0) →
  (∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω), ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a,
      (ν (.inl s, a)).coeff 0 * b' a) →
  let θ := card (σ ⊕ Fin r) * (D + 1)
  ∃ Q' ∈ wtLE p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K 1 (3 * θ : ℕ),
    ev K _ (Sum.elim x ν) Q' ≠ 0 ∧ ∀ (e : σ ⊕ Fin r → ℤ) (ε N : ℕ) (e₀ : ℤ), EqZeroAnd p D W e ε N →
      ¬ (p : ℤ) ∣ e₀ → ∃ R ∈ wtLE p (fun _ : OptionFinOptionFinDef (σ ⊕ Fin r) r' r => m + 1) K 1
        (5 * W + D + 3 * ∑ l, (e l).natAbs + 3 * θ : ℕ), ∀ (Ω' : Type) [Field Ω'] [Algebra K Ω']
            [Algebra Ω Ω'] [IsScalarTower K Ω Ω'] (u' t : WittPt p (σ ⊕ Fin r) Ω')
          (u β : WittVector p Ω') (y : Option (σ ⊕ Fin r) × (Fin r' ⊕ Fin r) → WittVector p Ω')
          (π : Option (Fin r) → WittVector p Ω'), let x' := WittPt.map (algebraMap Ω Ω') x
          u.coeff 0 ≠ 0 → (∀ o, (π o).coeff 0 ≠ 0) → (∀ l, t l * u' l = u ^ ε) →
          (∀ l, x' l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
          Pred15 (fun l k => algebraMap Ω Ω' (A l k))
              (fun l a => algebraMap Ω Ω' ((ν (l, a)).coeff 0))
            (fun l a => ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0) / e₀)
            (fun o => (π o).coeff 0) →
          β * π none ^ θ * u ^ N = (∏ l, x' l) ^ D * (∏ j, π (some j)) ^ l' →
          algebraMap Ω Ω' (ev K _ (Sum.elim x ν) Q') = β.coeff 0 ^ p ^ m *
            ev K _ (Sum.elim (Sum.elim (Sum.elim
                (fun o : Option (σ ⊕ Fin r) => o.elim u u') t) y) π) R

def MulPowLe (p : ℕ) [Fact p.Prime] : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p →
  ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
    FactPrimeFieldCharPZero.sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧
    FactPrimeFieldCharPZero.sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤ ∧
    ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * FactPrimeFieldCharPZero.sumPowWeight p (m := 2 ^ l) x
          (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (NSEq.oneEqPowOne p i) b) ≤
        4 * FactPrimeFieldCharPZero.sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * FactPrimeFieldCharPZero.sumPowWeight p (m := 2 ^ l) x
          (fun b => Finsupp.weight (NSEq.oneEqPowOne p i) b + y * p ^ 2 ^ l <
            l * p ^ 2 ^ l) ≤
        2 * FactPrimeFieldCharPZero.sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True)

def CommRingAlgebraFinImpFin (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] : Prop :=
  ∀ (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : NSEq.mvPolynomialFinDef R s m),
    (∀ N, Pred19 (NSEq.addOneMul p) N Q →
        Pred19 (NSEq.addOneMul p) N (NSEq.aevalEqGtEqGtEq p R m e i₀ Q)) ∧
      (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) →
        ∀ b, (NSEq.aevalEqGtEqGtEq p R m e i₀ Q).coeff b ∈ V) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
        eval₂ f v' (NSEq.aevalEqGtEqGtEq p R m e i₀ Q) =
          eval₂ f (fun v => ((NSEq.eqGtAbs p 1 (fun j => v' (i₀, j)) ^
              (e v.1 % (p : ℤ) ^ m).toNat *
            (if v.1 = i₀ then 1 else NSEq.eqGtAbs p 1
                fun j => v' (v.1, j)) : WittVector p A)).coeff
              ((v.2 : ℕ) + 1)) Q

def FactPrimeMulPow : Prop := (∀ (p : ℕ) [Fact p.Prime], MulPowLe p) → FactPrimeENNReal → FactPrimeZero
def FactPrimeField36 : Prop := (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  CommRingAlgebraFinImpFin p K ∧ NSEq.CommRingAlgebraSubmodule2 p K ∧ NSEq.CommRingAlgebraSubmodule p K ∧
      NSEq.CommRingAlgebraSubmoduleCoeffMem p K) → FactPrimeZero →
  FactPrimeField14 → FactPrimeField5
def FactPrimeImpFactPrimeDefEq : Prop := FactPrimeCommRingCharPFintype → FactPrimeField7
def FactPrimeImpFactPrime10 : Prop := FactPrimeField7 → FactPrimeField6
def FactPrimeImpFactPrime14 : Prop := FactPrimeCommRingCharPFintype → FactPrimeField26 → FactPrimeField18
def FactPrimeImpFactPrime16 : Prop := FactPrimeCommRingCharPFintype → FactPrimeField26 → FactPrimeField7 → FactPrimeFieldCharPField
def FactPrimeImpFactPrime5 : Prop := FactPrimeCommRingCharPFintype → FactPrimeField26 → FactPrimeField23
def FactPrimeImpFactPrimeImpFactPrime : Prop := FactPrimeField18 → FactPrimeFieldCharPField → FactPrimeCommRingAlgFin → FactPrimeField23 →
    FactPrimeField4

end ExplicitBounds2.NS393.Zero4
