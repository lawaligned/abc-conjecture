import Arithmetic.ExplicitBounds.NSAddCardAdd.AddCardAdd
import Arithmetic.ExplicitBounds.NSDominates.OptionFinAbbrevEqOption

noncomputable section
namespace ExplicitBounds2.NSAddCardAdd

open CoreLib CoreLib.JetTheory.Jet MvPolynomial NumberField Module _root_.AbcStatement2
    NSDominates.FieldCharImpAlgOfSize
open Fintype (card)
variable (G : ℕ → ℕ)

def Bounded2AndNatDegree (g : ℕ) {γ ι ζ φ : Type} (𝒜 : MvPolynomialPolynomialMvPolynomial γ ι ζ φ) : Prop :=
  Arithmetic2.V.EffectiveForm.Bounded2 g 𝒜.D ∧ Arithmetic2.V.EffectiveForm.NatDegreeLeAndBounded2Coeff g 𝒜.W ∧
    (∀ f i, Arithmetic2.V.EffectiveForm.NatDegreeLeAndBounded2Coeff g (𝒜.z f i)) ∧ ∀ f, Arithmetic2.V.EffectiveForm.NatDegreeLeAndBounded2Coeff g (𝒜.β f)

def FieldNumberFieldFinrank4 {γ σ ν ζ φ : Type} (𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C r ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ)
      (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → MemAevalEq I c → (∀ g, ht (c g) ≤ ρ * J) →
      (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → field3 c t 𝒜.D ≠ 0 → field8 c t ϑ 𝒜.W = 0 →
      (∀ f, field8 c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i,
        w (field8 c t ϑ (𝒜.z (b w) i) / field3 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i,
        v (field8 c t ϑ (𝒜.z (a v) i) / field3 c t 𝒜.D) ≤ 1) →
      δ * J ≤ subSumInfinitePlace
          (fun f => field8 c t ϑ (𝒜.β f) / field3 c t 𝒜.D) a b →
      ExistsMvPolynomialNeZeroAnd e (r * J) fun l => t (.inl l)

def _root_.Arithmetic2.V.EffectiveForm.FinFintypeSub.FintypeMvPolynomialIdealMvPolynomial (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ)
    (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.FieldImpMemAeval I → 𝒜.FactPrimeLtImpWittVector I n k e →
    n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g →
    Bounded2AndNatDegree g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ FieldNumberFieldFinrank4 𝒜 I d e δ C r ρ

def ZeroLtImpExistsLe : Prop := ∀ n N : ℕ, 0 < n → ∃ t ≤ G (n + N), ∀ k κ a : ℕ, ∃ E k' : ℕ,
  E + k' ≤ G (n + N + k + κ + a) ∧ ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ),
  den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → NSEq.eval₂HomMapAlgebraMapEqGt p K n (β := β) den ≠ 0 →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  Imp6 p K n den num e u τ γ κ k →
    ExistsSubmoduleLe p K n den num e u τ (a * γ + t₀ * t) a a κ E k'

def FintypeDenMvPolynomial2 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d a a' κ E g : ℕ) (r : ℝ),
  0 < n → n + k + d + a + a' + κ + E + card γ + card α + card β + card σ ≤ g →
  Arithmetic2.V.EffectiveForm.Bounded2 g den →
  (∀ l, Arithmetic2.V.EffectiveForm.Bounded2 g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    DiscrLeMul den num k ρ J c z τ M → 0 ≤ γ' →
    (d * γ' + 1) * J ≤ a * Arithmetic2.logPlus (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ModP.Fbar p),
      NSEq.eval₂HomMapAlgebraMapEqGt p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      ExistsSubmoduleLe p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ'
        a a' κ E k) →
    ExistsMvPolynomialNe κ (r * J) fun i => z (.inl (e i))

def FintypeDenMvPolynomialNumImp : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β]
    [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g →
  Arithmetic2.V.EffectiveForm.Bounded2 g den →
  (∀ l, Arithmetic2.V.EffectiveForm.Bounded2 g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    DiscrLeMul den num k ρ J c z τ M → 0 ≤ γ' →
    (d * γ' + 1 / k) * J ≤ Arithmetic2.logPlus (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ModP.Fbar p),
      Imp6 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ
        γ' κ k) →
    ExistsMvPolynomialNe κ (r * J) fun i => z (.inl (e i))

def FintypeZeroLtImpZero : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
    0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ G (d + card ι + card κ + n + s + k) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ),
    Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ ρ * J → (∀ l, Arithmetic2.NSFactPrimeField.logMaxOne (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, Arithmetic2.NSFactPrimeField.logMaxOne ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (Arithmetic2.logPlus (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → Arithmetic2.logPlus M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ModP.Fbar p))),
      ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ModP.Fbar p))) ∧
      ∀ Q ∈ Arithmetic2.null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ModP.Fbar p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => genPt p (fun _ : ι × Fin d => n) (ModP.Fbar p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, inclOf p _ _ (X (u j, i))) ^ g j) s,
        ev (ModP.Fbar p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def FinImpExists : Prop := ∀ (d a c : ℕ) (Γ : Fin d → ℕ), ∃ k ≤ G (d + a + c + ∑ i, Γ i),
  ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (NSEq.AlgEqGt K n ι)) (g : NSEq.AlgEqGt K n ι)
  (h ℓ t w v : Fin d → NSEq.AlgEqGt K n ι), g ∈ wtLE p _ K 1 c →
  (∀ i, h i ∈ wtLE p _ K 1 c ∧ ℓ i ∈ wtLE p _ K 1 c ∧ t i ∈ wtLE p _ K 1 c ∧ w i ∈ wtLE p _ K 1 c ∧
    v i ∈ wtLE p _ K 1 c ∧ ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → NSEq.AlgEqGt K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + Γ i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ Γ i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ wtLE p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ Γ j} ⊔ I ⊔ Submodule.span K {F j}) * wtLE p _ K 1 k

def FintypeDecidableEqExists : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
    C ≤ G (d + card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, Arithmetic2.NSFactPrimeField.logMaxOne (y i) ≤ Y) → L + Y + C * Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, Arithmetic2.NSFactPrimeField.logMaxOne (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
      (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      Arithmetic2.NSFactPrimeField.logMaxOne (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * Arithmetic2.NSFactPrimeField.oneAddLog4 F ∧
      Arithmetic2.NSFactPrimeField.logMaxOne (t b) ≤ 2 * Real.log w ∧ Arithmetic2.NSFactPrimeField.logMaxOne (v b i) ≤ 2 * Real.log w

def MvPolynomialBounded2ImpCommRingImp : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) (g : ℕ),
    Arithmetic2.V.EffectiveForm.Bounded2 g f →
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ g) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L →
    (∀ j, Arithmetic2.NSFactPrimeField.logMaxOne (c j) ≤ L) →
    (∀ a, Arithmetic2.NSFactPrimeField.logMaxOne ((specialize c f).coeff a) ≤ G g * L) ∧
    ∀ x : α → 𝓞 F, (∀ l, Arithmetic2.NSFactPrimeField.logMaxOne (x l) ≤ L) → Arithmetic2.NSFactPrimeField.logMaxOne (field3 c x f) ≤ G g * L

def FieldNumberFieldNe : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (m : ℤ), m ≠ 0 →
  ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ Arithmetic2.NSFactPrimeField.logMaxOne y ≤ Arithmetic2.logPlus m + G (finrank ℚ F) * Arithmetic2.NSFactPrimeField.oneAddLog4 F

def ZeroLtImp2 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n →
    ∃ c₀ ≤ G (d + N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ → ℕ, ∀ k' ≥ G (d + N + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j),
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
    [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : FinBoolDef α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, ExistsSubmoduleLe p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1),
        ((a' + Γ i) * s + Γ i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : WittPt p (FinBoolDef α β μ × Fin d) K,
      (∀ Q ∈ Arithmetic2.null (ι := FinBoolDef α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d)
          (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C)
          (fun l => genPt p (fun _ : FinBoolDef α β μ × Fin d => n) K (l, q.2))
          (absInlEq (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, inclOf p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
          (if j = 0 then 1 else Γ (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) *
        x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def FintypeCardAdd : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A g : ℕ) (C : ℝ),
    card ζ + card φ + d + A ≤ g →
  C ≤ g → ∃ N ≤ G g,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ J →
    (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ Arithmetic2.NSFactPrimeField.logMaxOne (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f i ∧ Arithmetic2.NSFactPrimeField.logMaxOne (w f s i) ≤ ν) ∧
      (∀ f, Arithmetic2.NSFactPrimeField.logMaxOne (y f) ≤ ν' ∧ Arithmetic2.NSFactPrimeField.logMaxOne (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧
      Arithmetic2.NSFactPrimeField.logMaxOne U ≤ N * J ∧ M ≠ 0 ∧
      Arithmetic2.NSFactPrimeField.logMaxOne M ≤ N * Arithmetic2.NSFactPrimeField.oneAddLog4 F ∧ Arithmetic2.NSFactPrimeField.logMaxOne μ ≤ N * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + subSumInfinitePlace β a b ≤ Arithmetic2.logPlus (Algebra.norm ℤ U) + N * Arithmetic2.NSFactPrimeField.oneAddLog4 F

def FintypeMvPolynomialNatDegree : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ]
    (𝒜 : MvPolynomialPolynomialMvPolynomial γ ι ζ φ) (A e g : ℕ),
  𝒜.W.natDegree = 1 → A + e + card ζ + card φ ≤ g → Bounded2AndNatDegree g 𝒜 →
  ∃ den cof num, Arithmetic2.V.EffectiveForm.Bounded2 (G g) den ∧ Arithmetic2.V.EffectiveForm.Bounded2 (G g) cof ∧
    (∀ l, Arithmetic2.V.EffectiveForm.Bounded2 (G g) (num l)) ∧ CommRingOptionImp 𝒜 A e den cof num

def FintypeMvPolynomialDen : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : MvPolynomialPolynomialMvPolynomial γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 →
  CommRingOptionImp 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → Bounded2AndNatDegree g 𝒜 →
  Arithmetic2.V.EffectiveForm.Bounded2 g den → Arithmetic2.V.EffectiveForm.Bounded2 g cof →
  (∀ l, Arithmetic2.V.EffectiveForm.Bounded2 g (num l)) →
  ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (ModP.Fbar p))
    (c : γ → WittVector p (ModP.Fbar p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → NSEq.AlgEqGt (ModP.Fbar p) n σ)
      (R : Fin m → φ → NSEq.AlgEqGt (ModP.Fbar p) n ζ)
      (h : MvPolynomial σ (ModP.Fbar p)), h ≠ 0 → h.totalDegree ≤ e →
      inclOf p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ wtLE p _ _ 1 k ∧
      ∀ f, R i f ∈ wtLE p _ _ 1 k ∧ 𝒜.FieldIsAlgClosedAlgebra p n c f (Q i) (R i f)) →
    ∀ (τ : OptionFinAbbrevEqOption (σ ⊕ ν) φ ⊕ OptionBoolDef ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
      (∀ f, τ (.inl (OptionFinAbbrevEqOption.fn117 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g,
      Imp6 p _ n (specialize c' den) (fun l => specialize c' (num l)) OptionFinAbbrevEqOption.fn42
        (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def LiftImpFintypeCard : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → FintypeCardLe7 G →
    FintypeZeroLtImpZero G'
def LiftImpFinImp : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → FinImpExists G'
def FactPrimeImpLiftImpFinImp : Prop := NSEq.FactPrimeField → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' →
    FinImpExists G → ZeroLtImp2 G'
def LiftImpMvPolynomial : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → MvPolynomialBounded2ImpCommRingImp G'
def FintypeDecidableImpLiftImpFieldNumber : Prop := FintypeDecidableEqAddSubgroup → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' →
  FieldNumberFieldNe G' ∧ FintypeDecidableEqExists G'
def FieldNumberImpAndJump : Prop := FieldNumberFieldIdeal → ∀ G G', Arithmetic2.V.EffectiveForm.AndJumpPow 1 G G' →
    FintypeZeroLtImpZero G → ZeroLtImp2 G → FintypeDecidableEqExists G →
    MvPolynomialBounded2ImpCommRingImp G → FintypeDenMvPolynomial2 G'
def FactPrimeImpLiftImpZeroLt : Prop := NSEq.FactPrimeField → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' →
    ZeroLtImpExistsLe G'
def LiftImpZeroLt : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → ZeroLtImpExistsLe G →
    MvPolynomialBounded2ImpCommRingImp G → FintypeDenMvPolynomial2 G → FintypeDenMvPolynomialNumImp G'
def FieldNumberImpFieldNumberImpLift : Prop := FieldNumberFieldIdeal → FieldNumberFieldFintypeImpExists → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' →
    FieldNumberFieldNe G → FintypeCardAdd G'
def LiftImpFintypeMvDefEq : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → FintypeMvPolynomialNatDegree G'
def FactPrimeImpLiftImpMvPolynomial : Prop := NSEq.FactPrimeField → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' →
    MvPolynomialBounded2ImpCommRingImp G → FintypeMvPolynomialDen G'
def FieldNumberImpLift : Prop := FieldNumberFieldFintypeImpExists → ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' →
    FintypeDenMvPolynomialNumImp G → FintypeCardAdd G → FintypeMvPolynomialNatDegree G → FintypeMvPolynomialDen G →
    MvPolynomialBounded2ImpCommRingImp G → Arithmetic2.V.EffectiveForm.FieldNumberFieldFintypeImpQuotOfSize G → Arithmetic2.V.EffectiveForm.FinFintypeSub.FintypeMvPolynomialIdealMvPolynomial G' (· = 1)

end ExplicitBounds2.NSAddCardAdd
