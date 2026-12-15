import Arithmetic.ExplicitBounds.Zero.MonotoneAndAddPow
import Arithmetic.ExplicitBounds.NSAddCardAdd.MvPolynomialIdealMvPolynomial

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V CoreLib CoreLib.JetTheory.Jet NumberField Module
  Arithmetic2.V.EffectiveForm MvPolynomialPolynomialMvPolynomial
open Arithmetic2.NSFactPrimeField (logMaxOne oneAddLog4)
open CoreLib.ModP (Fbar)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

section Rational
open MvPolynomial

def fn80 {p : ℕ} [Fact p.Prime] {n : ℕ} {ζ S : Type} [CommRing S] [Algebra (Fbar p) S]
    (β : WittVector p S)
    (R : Alg (Fbar p) fun _ : ζ => n) (z : WittPt p ζ S) : S := β.coeff 0 ^ p ^ (n - 1) * ev (Fbar p) _ z R

def ExistsFinImpAlgFbar {γ σ ν ζ φ : Type} (𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k e
    : ℕ)
    (c : γ → WittVector p (Fbar p)) : Prop :=
  ∃ (m : ℕ) (A : Fin m → Alg (Fbar p) fun _ : σ => n) (R : Fin m → φ → Alg (Fbar p) fun _ : ζ => n)
    (h : MvPolynomial σ (Fbar p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ wtLE p _ _ 1 k ∧ ∀ f, R i f ∈ wtLE p _ _ 1 k) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (Fbar p) S] (x : WittPt p (σ ⊕ ν) S)
        (Θ : WittVector p S)
      (β : φ → WittVector p S) (Z : φ → WittPt p ζ S),
          let c' := fun g => WittVector.map (algebraMap (Fbar p) S) (c g)
      (field3 c' x 𝒜.D).coeff 0 ≠ 0 → field8 c' x Θ 𝒜.W = 0 →
      (∀ f i, field3 c' x 𝒜.D * Z f i = field8 c' x Θ (𝒜.z f i)) →
      (∀ f, field3 c' x 𝒜.D * β f = field8 c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = fn80 (β f) (R i f) (Z f)) ∧
        ev (Fbar p) _ (fun l => x (.inl l)) (inclOf p (fun _ : σ => n) _ h) =
          ∑ i, ev (Fbar p) _ (fun l => x (.inl l)) (A i) * q i

def FintypeMvPolynomialIdeal2 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
      (𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g Q : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n →
        n + card σ + d ≤ a →
    𝒜.FieldImpMemAeval I → (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, MemAevalEq I c → ExistsFinImpAlgFbar 𝒜 p n
        k e c) →
    k + e + card γ + card ν + card ζ + card φ ≤ g → NSAddCardAdd.Bounded2AndNatDegree g 𝒜 → 1 ≤
        g * δ → C ≤ g → 1 ≤
      (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧ NSAddCardAdd.FieldNumberFieldFinrank4 𝒜 I d e δ C r ρ

def FintypeAddCardAddCard : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s y k : ℕ),
  d + card ι + card κ + n + s ≤ y → y ≤ k → 0 < n →
      FieldCriterion d ι κ n s k ((k + 2) ^ G y) ((k + 2) ^ G y)

def FintypeZeroLt : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ (k + 2) ^ G (d + card ι + card κ + n + s) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), oneAddLog4 F ≤ ρ * J → (∀ l, logMaxOne (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, logMaxOne ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (Arithmetic2.logPlus (Algebra.norm ℤ (z (u j))) / J)) →
        M ≠ 0 → Arithmetic2.logPlus M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ModP.Fbar p))),
      ¬ (p : ℤ) ∣ M ∧ k < p ∧ (∀ x, ∏ i, σ i x =
          ((Algebra.norm ℤ x : ℤ) : WittVector p (ModP.Fbar p))) ∧
      ∀ Q ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ModP.Fbar p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => genPt p (fun _ : ι × Fin d => n) (ModP.Fbar p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, inclOf p _ _ (X (u j, i))) ^ g j) s,
        ev (ModP.Fbar p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def FintypeDenMvPolynomial : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d b a' κ E g Q : ℕ)
  (r : ℝ), card σ + d ≤ a → 0 < n → n + k + d + b + a' + κ + E + card γ + card α + card β + card σ ≤
      g → Bounded2 g den →
  (∀ l, Bounded2 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NSDominates.FieldCharImpAlgOfSize.DiscrLeMul den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤
        b * Arithmetic2.logPlus (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ModP.Fbar p),
      NSEq.eval₂HomMapAlgebraMapEqGt p _ n (β := β) (NSDominates.FieldCharImpAlgOfSize.specialize (s ∘ c) den) ≠ 0 →
      NSDominates.FieldCharImpAlgOfSize.ExistsSubmoduleLe p _ n (NSDominates.FieldCharImpAlgOfSize.specialize (s ∘ c) den)
      (fun l => NSDominates.FieldCharImpAlgOfSize.specialize (s ∘ c) (num l)) e u τ γ' b a' κ E k) →
    NSDominates.FieldCharImpAlgOfSize.ExistsMvPolynomialNe κ (r * J) fun i => z (.inl (e i))

def FintypeDenMvPolynomial3 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d κ g Q : ℕ) (r : ℝ),
  card σ + d ≤ a → 0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g →
      Bounded2 g den →
  (∀ l, Bounded2 g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NSDominates.FieldCharImpAlgOfSize.DiscrLeMul den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤
        Arithmetic2.logPlus (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ModP.Fbar p),
      NSDominates.FieldCharImpAlgOfSize.Imp6 p _ n (NSDominates.FieldCharImpAlgOfSize.specialize (s ∘ c) den)
          (fun l => NSDominates.FieldCharImpAlgOfSize.specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    NSDominates.FieldCharImpAlgOfSize.ExistsMvPolynomialNe κ (r * J) fun i => z (.inl (e i))

def FintypeNonemptyMvPolynomial : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    [Nonempty φ]
  (𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 →
      NSDominates.FieldCharImpAlgOfSize.CommRingOptionImp 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → NSAddCardAdd.Bounded2AndNatDegree g 𝒜 →
      Bounded2 g den →
      Bounded2 g cof →
  (∀ l, Bounded2 g (num l)) → ∀ (p : ℕ) [Fact p.Prime]
      (c' : Option γ → WittVector p (ModP.Fbar p))
    (c : γ → WittVector p (ModP.Fbar p)), (∀ g, c' (some g) = c' none * c g) →
        ExistsFinImpAlgFbar 𝒜 p n k e c →
    ∀ (τ : NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption (σ ⊕ ν) φ ⊕ NSDominates.FieldCharImpAlgOfSize.OptionBoolDef ζ φ → ℝ) (s s' : ℝ), 0 ≤ s
        →
      (∀ f, τ (.inl (NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn117 f true)) ≤ s ∧ τ (.inl (.inr (.inl (f, 2))))
          ≤ s' ∧ ∀ i,
          τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g, NSDominates.FieldCharImpAlgOfSize.Imp6 p _ n (NSDominates.FieldCharImpAlgOfSize.specialize c' den)
        (fun l => NSDominates.FieldCharImpAlgOfSize.specialize c' (num l)) NSDominates.FieldCharImpAlgOfSize.OptionFinAbbrevEqOption.fn42
        (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def AddLeImp : Prop := ∀ s n k : ℕ, s + n ≤ a → 0 < n → ∃ e ≤ G k,
  ∀ (p : ℕ) [Fact p.Prime], e < p → ∀ (K : Type) [Field K] [CharP K p] [Infinite K]
    (Q : NSEq.AlgEqGt K n (Fin s)), Q ≠ 0 → Q ∈ wtLE p _ K 1 k → ∃ (m : ℕ) (J : Fin m → Mon
        fun _ : Fin s =>
      n) (A : Fin m → NSEq.AlgEqGt K n (Fin s)) (h : MvPolynomial (Fin s) K), h ≠ 0 ∧
          h.totalDegree ≤ e ∧
      inclOf p _ K h = ∑ i, A i * D p K (J i) Q ∧ ∀ i, wdeg p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧
              A i ∈ wtLE p _ K 1 e

end Rational

section Covers
open Polynomial

def LeImpExistsLeAdd : Prop := ∀ N c n : ℕ, n ≤ a → ∃ c' ≤ G (N + c),
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X])
  (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, NSCommRingFin.LtCoeffMem p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 →
        NSCommRingFin.LtCoeffMem p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    NSCommRingFin.LtCoeffMem p K n x c (WittVector.teichmuller p u) → NSCommRingFin.LtCoeffMem p K n x
        c' θ

def LeImpZero : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤
  G (N + M + k) ∧ 0 < E ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω)
      (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (b : ζ → Fin (M + 1) → η) (R : Alg K fun _ : ζ => n),
    (∀ i, (NSCommRingFin.derivativeProdSub ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j =
        x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (b w j) * ε i ^ (M - j)) → R ∈ wtLE p _ K 1 k →
    ∑ i, (NSCommRingFin.derivativeProdSub ε i ^ E).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i) R ∈
        NSCommRingFin.wtLEEqGt p K n x k'

def LeImpZeroLtImp : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + k) ∧
  0 < E ∧ k ≤ k' ∧ ∀ (γ σ ν ζ φ : Type) [Fintype φ] [Nonempty φ] (𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
        (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.FieldImpMemAeval I →
            NSCommRingFin.CommRingFinImp E τ →
    NSCommRingFin.TrivialEqValues 𝒜 M τ ℬ → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (Fbar p)) (e :
        ℕ), MemAevalEq I c →
      ExistsFinImpAlgFbar 𝒜 p n k e c → ExistsFinImpAlgFbar ℬ p n k' e c
end Covers

def PredImpStructure (P : (ℕ → ℕ) → Prop) : Prop := ∀ a G G', Pred28 a G G' → P G'

structure HeightResidueShort : Prop where
  height : PredImpStructure Arithmetic2.V.EffectiveForm.FieldNumberFieldFintypeImpQuotOfSize
  predImpMvPolynomial : PredImpStructure NSAddCardAdd.MvPolynomialBounded2ImpCommRingImp
  residue : PredImpStructure NSAddCardAdd.FieldNumberFieldNe
  short : PredImpStructure NSAddCardAdd.FintypeDecidableEqExists
  algebra : PredImpStructure NSAddCardAdd.ZeroLtImp2
  predImpZeroLt : PredImpStructure NSAddCardAdd.ZeroLtImpExistsLe
  merge : PredImpStructure NSAddCardAdd.FintypeCardAdd
  field12 : PredImpStructure NSAddCardAdd.FintypeMvPolynomialNatDegree
  weights : PredImpStructure NSAddCardAdd.ExistsMvPolynomialFinBounded2Add
  base : PredImpStructure NSAddCardAdd.FintypeMvPolynomialFin
  fn93 : PredImpStructure NSAddCardAdd.FintypeMvPolynomialIdealMvPolynomialImp
  input : PredImpStructure FintypeNonemptyMvPolynomial

def PredImpFintypeAdd : Prop := ∀ a G G', Pred28 a G G' → FintypeAddCardAddCard G → FintypeZeroLt G'
def PredImpAdd : Prop := ∀ a G G', Pred28 a G G' → (∀ b Q, G (b + Q) ≤ (Q + 2) ^ G b) →
  FintypeZeroLt G → NSAddCardAdd.ZeroLtImp2 G → NSAddCardAdd.FintypeDecidableEqExists G →
      NSAddCardAdd.MvPolynomialBounded2ImpCommRingImp G →
      FintypeDenMvPolynomial a G'
def PredImpZeroLt : Prop := ∀ a G G', Pred28 a G G' → NSAddCardAdd.ZeroLtImpExistsLe G →
    NSAddCardAdd.MvPolynomialBounded2ImpCommRingImp G →
  FintypeDenMvPolynomial a G → FintypeDenMvPolynomial3 a G'
def PredImpFintypeDen : Prop := ∀ a G G', Pred28 a G G' → FintypeDenMvPolynomial3 a G → NSAddCardAdd.FintypeCardAdd G →
  NSAddCardAdd.FintypeMvPolynomialNatDegree G → FintypeNonemptyMvPolynomial G → NSAddCardAdd.MvPolynomialBounded2ImpCommRingImp G →
      Arithmetic2.V.EffectiveForm.FieldNumberFieldFintypeImpQuotOfSize G →
      FintypeMvPolynomialIdeal2 a G' (· = 1)
def PredImpLeImp : Prop := ∀ a G G', Pred28 a G G' → LeImpExistsLeAdd a G'
def PredImpLeImpImpLeImp : Prop := ∀ a G G', Pred28 a G G' → LeImpExistsLeAdd a G → LeImpZero a G'
def PredImpLeImp2 : Prop := ∀ a G G', Pred28 a G G' → LeImpZero a G → LeImpZeroLtImp a G'
def MvPolynomialImpPred : Prop := NSAddCardAdd.MvPolynomialIdealMvPolynomial → ∀ a G G', Pred28 a G G' →
    NSAddCardAdd.ExistsMvPolynomialFinBounded2Add G →
  NSAddCardAdd.FintypeMvPolynomialFin G → LeImpZeroLtImp a G → FintypeMvPolynomialIdeal2 a G (· = 1) →
      FintypeMvPolynomialIdeal2 a G' fun _ => True
def PowAddOne : Prop := ∀ a i b Q, (addPowAdd a)^[i + 1] (b + Q) ≤ (Q + 2) ^ (addPowAdd a)^[i + 1] b

end ExplicitBounds2.NS393.Zero4
