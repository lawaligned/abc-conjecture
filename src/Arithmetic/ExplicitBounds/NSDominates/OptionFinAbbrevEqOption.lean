import Arithmetic.ExplicitBounds.NSEq.AlgEqGt
import Arithmetic.ExplicitBounds.MemAevalEq

noncomputable section

namespace ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize

open CoreLib CoreLib.JetTheory.Jet MvPolynomial NumberField Module _root_.AbcStatement2
open ExplicitBounds2.NSEq (AlgEqGt field11 eqGt10 eval₂HomMapAlgebraMapEqGt genPtEqGt
    eval₂HomMapAlgebraMapEqGtGenPtInl)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) :
    MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def ExistsSubmoduleLe (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (AlgEqGt K n (α ⊕ β)), 𝒳 ≤ wtLE p _ K 1 k ∧ 𝒳 ≤ wtLE p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ wtLE p (fun _ : α ⊕ β => n) K 1 k,
      eval₂HomMapAlgebraMapEqGt p K n den ^ E * (Q - genPtEqGt p K n u ^ a * B) ∈
        Arithmetic2.relSpan p K n k (eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num) * wtLE p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      eval₂HomMapAlgebraMapEqGt p K n den ^ E * inclOf p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ Arithmetic2.relSpan p K n k (eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num)) * wtLE p _ K 1 k

def Imp6 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → AlgEqGt K n (α ⊕ β)) (A : Fin m → AlgEqGt K n α)
      (h : MvPolynomial σ K),
    (∀ i, P i ∈ wtLE p _ K τ γ ∧ P i ∈ wtLE p _ K 1 k ∧ R i ∈ wtLE p _ K 1 k ∧ A i ∈ wtLE p _ K 1 k ∧
      field11 p K n den num (P i - genPtEqGt p K n u * R i)) ∧
    h ≠ 0 ∧ h.IsHomogeneous κ ∧
    field11 p K n den num
      (eval₂HomMapAlgebraMapEqGt p K n den * inclOf p _ K (rename (fun s => Sum.inl (e s)) h) -
        ∑ i, eqGt10 p K n .inl (A i) * P i)

structure DiscrLeMul {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : ℤ) : Prop where
  discr : Arithmetic2.NSFactPrimeField.oneAddLog4 F ≤ ρ * J
  small : ∀ g, Arithmetic2.NSFactPrimeField.logMaxOne (c g) ≤ ρ * J
  size : ∀ l, Arithmetic2.NSFactPrimeField.logMaxOne (z l) ≤ τ l * J ∧ τ l ≤ k
  fieldCompInl : field3 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, field3 c (z ∘ .inl) den * z (.inr l) = field3 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ Arithmetic2.logPlus M ≤ k * J

def ExistsMvPolynomialNe {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧
    (∀ a, Arithmetic2.NSFactPrimeField.logMaxOne (H.coeff a) ≤ r) ∧ eval y H = 0

abbrev FinBoolDef (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def absInlEq {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) :
    β ⊕ Bool ⊕ μ × μ → MvPolynomial (FinBoolDef α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

abbrev OptionFinAbbrevEqOption (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2

abbrev OptionBoolDef (ζ φ : Type) : Type := Option (φ × Bool × ζ)

def OptionFinAbbrevEqOption.fn117 {ι φ : Type} (f : φ) (s : Bool) : OptionFinAbbrevEqOption ι φ :=
  .inr (.inl (f, if s then 1 else 0))

def OptionFinAbbrevEqOption.fn42 {σ ν φ : Type} (o : Option σ) : OptionFinAbbrevEqOption (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def sumInrInl {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : OptionFinAbbrevEqOption ι φ → R) (D : R)
    (β : φ → R) (j : Fin 4) (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (OptionFinAbbrevEqOption.fn117 f s) ^ A * D *
    ∏ f' ∈ Finset.univ.erase f, β f'

def CommRingOptionImp {γ ι ζ φ : Type} [Fintype φ] (𝒜 : MvPolynomialPolynomialMvPolynomial γ ι ζ φ) (A e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ OptionFinAbbrevEqOption ι φ) ℤ)
    (num : OptionBoolDef ζ φ → MvPolynomial (Option γ ⊕ OptionFinAbbrevEqOption ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : OptionFinAbbrevEqOption ι φ → R),
    (IsUnit (field3 c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → field8 c t Θ 𝒜.W = 0 →
      let D := field3 c t 𝒜.D
      let β := fun f => field8 c t Θ (𝒜.β f)
      (IsUnit (field3 c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧
        (∀ f, IsUnit (β f)) ∧ (∀ f s, IsUnit (x (OptionFinAbbrevEqOption.fn117 f s))) ∧
        (∀ j, IsUnit (x (.inr (.inr j)))) ∧ IsUnit (sumInrInl A x D β 2 true)) ∧
      field3 c' x den * x (.inl none) ^ e * ∏ f, β f =
        field3 c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) *
          sumInrInl A x D β 2 true ∧
      (IsUnit (field3 c' x den) → ∀ w : OptionBoolDef ζ φ → R,
        (∀ l, field3 c' x den * w l = field3 c' x (num l)) ↔
          (∀ f s i, D * w (some (f, s, i)) =
              x (OptionFinAbbrevEqOption.fn117 f s) * field8 c t Θ (𝒜.z f i)) ∧
          x (.inr (.inr 1)) * sumInrInl A x D β 2 true =
            x (.inr (.inr 0)) *
              (sumInrInl A x D β 3 false + w none * sumInrInl A x D β 2 true))

def FieldNumberFieldIdeal : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F,
      |Real.log (w (u : F)) - t w| ≤ 2 * finrank ℚ F * Arithmetic2.NSFactPrimeField.oneAddLog4 F

def FieldNumberFieldFintypeImpExists : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ Arithmetic2.NSFactPrimeField.logMaxOne (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

end ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize
