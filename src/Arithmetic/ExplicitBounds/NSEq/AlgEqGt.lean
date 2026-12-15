import Arithmetic.ExplicitBounds.NSEq.LiesOver
import Arithmetic.ExplicitBounds.FintypeDecidableEqAddSubgroup

noncomputable section
namespace ExplicitBounds2.NSEq
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev AlgEqGt (ι : Type) : Type := Alg K fun _ : ι => n

def eval₂HomMapAlgebraMap {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S :=
  eval₂Hom (WittVector.map (algebraMap K S)) x

def eqGt10 {σ ι : Type} (e : σ → ι) : AlgEqGt K n σ →ₐ[K] AlgEqGt K n ι :=
  ev K _ fun s => genPt p _ K (e s)

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def eval₂HomMapAlgebraMapEqGtGenPtInl : WittPt p β (AlgEqGt K n (α ⊕ β)) := fun l =>
  eval₂HomMapAlgebraMap p K (fun a => genPt p _ K (.inl a)) den * genPt p _ K (.inr l) -
    eval₂HomMapAlgebraMap p K (fun a => genPt p _ K (.inl a)) (num l)

def eval₂HomMapAlgebraMapEqGt : AlgEqGt K n (α ⊕ β) :=
  (eval₂HomMapAlgebraMap p K (fun a => genPt p _ K (.inl a)) den).coeff 0 ^ p ^ (n - 1)

def field11 (A : AlgEqGt K n (α ⊕ β)) : Prop :=
  ∀ (S : Type) [Field S] [Algebra K S] (x : WittPt p (α ⊕ β) S),
    (eval₂HomMapAlgebraMap p K (x ∘ .inl) den).coeff 0 ≠ 0 →
    (∀ l, eval₂HomMapAlgebraMap p K (x ∘ .inl) den * x (.inr l) = eval₂HomMapAlgebraMap p K (x ∘ .inl) (num l)) →
    ev K _ x A = 0

def wtGEEqGt {ι κ : Type} (t : ℝ) (k : ℕ) (r : WittPt p κ (AlgEqGt K n ι)) :
    Submodule K (AlgEqGt K n ι) :=
  (wtGE p (fun _ : κ => n) K 1 t ⊓ wtLE p (fun _ : κ => n) K 1 k).map
    (ev K (fun _ : κ => n) r).toLinearMap

def ZeroLtImp5 [Fintype α] [Fintype β] : Prop :=
  ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
    eval₂HomMapAlgebraMapEqGt p K n (β := β) den ≠ 0 →
    ∃ T : AlgEqGt K n (α ⊕ β) →ₗ[K] AlgEqGt K n (α ⊕ β),
      (∀ N A, T (eqGt10 p K n .inl N * A) = eqGt10 p K n .inl N * T A) ∧
      T 1 = eval₂HomMapAlgebraMapEqGt p K n den ^ (n * t) ∧
      (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
        A ∈ wtLE p _ K τ γ → T A ∈ wtLE p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
      ∀ (b : ℕ) A, t ≤ b → A ∈ wtLE p _ K 1 b → field11 p K n den num A →
        eval₂HomMapAlgebraMapEqGt p K n den ^ (n * (b - t)) * T A ∈
          wtGEEqGt p K n t b (eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num) * wtLE p _ K 1 (b + n * c * b : ℕ)

def FintypeImpMvPolynomialWittVectorMon : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ)
    (t b : ℝ) (I : Mon fun _ : ι => n) (A : AlgEqGt K n ι), (∀ i, (F i).totalDegree ≤ c) →
    A ∈ wtGEEqGt p K n t k (fun i => eval₂HomMapAlgebraMap p K (genPt p _ K) (F i)) * wtLE p _ K 1 b →
    D p K I A ∈ wtGEEqGt p K n (t - wdeg p 1 I) k (fun i => eval₂HomMapAlgebraMap p K (genPt p _ K) (F i)) *
      wtLE p _ K 1 (b + c * k)

def FintypeMvPolynomialWittVector : Prop :=
  ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ) (A : AlgEqGt K n ι)
    (I : Mon fun _ : ι => n), 0 < n → F.totalDegree ≤ c → wdeg p 1 I < e →
    let g := (eval₂HomMapAlgebraMap p K (genPt p _ K) F).coeff 0 ^ p ^ (n - 1)
    g ^ e * D p K I A ∈
        Submodule.span K {x | ∃ I', wdeg p 1 I' ≤ wdeg p 1 I ∧ x = D p K I' (g * A)} *
          wtLE p _ K 1 (c * e : ℕ) ∧
      ∀ (a : ℕ) (b : ℝ), A ∈ wtLE p _ K 1 b →
        D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * wtLE p _ K 1 (b + c * e)

def FintypeImpInjective : Prop :=
  ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
    (∀ (τ : ι → ℝ) γ A, A ∈ wtLE p _ K (τ ∘ e) γ → eqGt10 p K n e A ∈ wtLE p _ K τ γ) ∧
    (∀ I, ∃ I', wdeg p 1 I' = wdeg p 1 I ∧
      ∀ A, eqGt10 p K n e (D p K I A) = D p K I' (eqGt10 p K n e A)) ∧
    (∀ (S : Type) [CommRing S] [Algebra K S] (x : WittPt p ι S) A,
      ev K _ x (eqGt10 p K n e A) = ev K _ (x ∘ e) A) ∧
    (∀ h, eqGt10 p K n e (inclOf p _ K h) = inclOf p _ K (rename e h)) ∧
    ∀ {κ κ' : Type} (e' : κ → κ') (r : WittPt p κ (AlgEqGt K n σ))
      (r' : WittPt p κ' (AlgEqGt K n ι)) (k : ℕ), Function.Injective e' →
      (∀ i, LtCoeffEq n (WittVector.map (eqGt10 p K n e).toRingHom (r i)) (r' (e' i))) →
      (Arithmetic2.relSpan p K n k r).map (eqGt10 p K n e).toLinearMap ≤ Arithmetic2.relSpan p K n k r'

def FintypeZeroLtImpMem : Prop :=
  ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : AlgEqGt K n ζ), 0 < n → R ∈ wtLE p _ K 1 k →
    ∃ R' : AlgEqGt K n (Option ζ), R' ∈ wtEq p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
      ∀ (S : Type) [Field S] [Algebra K S] (x : WittPt p (Option ζ) S) (y : WittPt p ζ S),
        (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
        ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def genPtEqGt (a : α) : AlgEqGt K n (α ⊕ β) :=
  (genPt p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)

structure DegMemWtLE {σ φ : Type} (e : σ → α) (u : φ → α) (k : ℕ)
    (P : AlgEqGt K n (α ⊕ β)) : Prop where
  deg : P ∈ wtLE p _ K 1 k
  loc : ∀ f, ∃ R ∈ wtLE p _ K 1 k,
    field11 p K n den num (P - genPtEqGt p K n (u f) * R)
  top : ∃ (Q : AlgEqGt K n σ) (γ : ℝ) (A : AlgEqGt K n α) (j : ℕ), j ≤ k ∧ Q ≠ 0 ∧
    Q ∈ wtEq p _ K 1 γ ∧ γ ≤ k ∧ A ∈ wtLE p _ K 1 k ∧
    field11 p K n den num (eval₂HomMapAlgebraMapEqGt p K n den ^ j *
      eqGt10 p K n (fun s => .inl (e s)) Q - eqGt10 p K n .inl A * P)

structure DegLeWtLE {σ φ : Type} (e : σ → α) (u : φ → α) (a t κ E k' : ℕ)
    (P : AlgEqGt K n (α ⊕ β)) (𝒳 : Submodule K (AlgEqGt K n (α ⊕ β))) : Prop where
  deg : 𝒳 ≤ wtLE p _ K 1 k'
  tau : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ →
    P ∈ wtLE p _ K τ γ → 𝒳 ≤ wtLE p _ K τ (a * γ + t₀ * t)
  loc : ∀ f, ∀ X ∈ 𝒳, ∃ B ∈ wtLE p _ K 1 k', genPtEqGt p K n (u f) ^ a * B ∈ wtLE p _ K 1 k' ∧
    eval₂HomMapAlgebraMapEqGt p K n den ^ E * (X - genPtEqGt p K n (u f) ^ a * B) ∈
      Arithmetic2.relSpan p K n k' (eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num) * wtLE p _ K 1 k'
  top : ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    eval₂HomMapAlgebraMapEqGt p K n den ^ E * inclOf p _ K (rename (fun s => Sum.inl (e s)) h) ∈
      (𝒳 ⊔ Arithmetic2.relSpan p K n k' (eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num)) * wtLE p _ K 1 k'

end

def ZeroLtImpExistsFact : Prop :=
  ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β]
      [Fintype σ] [Nonempty σ] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
      (P : AlgEqGt K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e →
      den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
      eval₂HomMapAlgebraMapEqGt p K n (β := β) den ≠ 0 → DegMemWtLE p K n den num e u k P →
      ∃ 𝒳, DegLeWtLE p K n den num e u a t κ E k' P 𝒳

abbrev mapCastRingHomDef (p : ℕ) [Fact p.Prime] {α : Type} (F : MvPolynomial α ℤ) :
    MvPolynomial α (WittVector p (ModP.Fbar p)) :=
  MvPolynomial.map (Int.castRingHom _) F

def FintypeNonemptyZero : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ),
    0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ)
      (num : β → MvPolynomial α ℤ) (e : σ → α) (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ),
      J₀ ≤ J → Function.Injective e →
      (∀ l, Arithmetic2.logPlus (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → Arithmetic2.SmallPoly k Q J den → (∀ l,
          Arithmetic2.SmallPoly k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) →
      Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, Arithmetic2.logPlus (z (.inl (u f))) / J → M ≠ 0 → Arithmetic2.logPlus M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ wtLE p _ (ModP.Fbar p) τ γ,
        DegMemWtLE p (ModP.Fbar p) n (mapCastRingHomDef p den) (fun l => mapCastRingHomDef p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ Arithmetic2.SmallPoly κ m J H ∧
        eval (fun s => z (.inl (e s))) H = 0

def FactPrimeField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), ZeroLtImp5 p K n den num) ∧
    FintypeImpMvPolynomialWittVectorMon p K n ∧ FintypeMvPolynomialWittVector p K n ∧ FintypeImpInjective p K n ∧ FintypeZeroLtImpMem p K n

def FintypeCardImpFintypeDecidable : Prop :=
  Arithmetic2.NS456.Core.FintypeCardLe3 → FintypeDecidableEqImp2 → FactPrimeField → ZeroLtImpExistsFact → FintypeNonemptyZero

def FactPrimeImpFintypeNonempty : Prop := FactPrimeField → FintypeNonemptyZero → FintypeZeroLt2

end ExplicitBounds2.NSEq
