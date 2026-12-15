import Arithmetic.ExplicitBounds.NSEq.LogValue
import Arithmetic.ExplicitBounds.MemAevalEq

section

noncomputable section

namespace ExplicitBounds2.NSDominates

open CoreLib CoreLib.JetTheory.Jet NumberField Module _root_.AbcStatement2 Height

structure Fin3 (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ

abbrev TowerConstants2 (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s

namespace Fin3

variable {γ Φ B : Type} {s : ℕ} (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) (κ : Fin3 Φ B s)

def tower2 {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : TowerConstants2 Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i =>
        v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))

def mul2 (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.field27 κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)

def Pred6 (l c W A : ℕ) : Prop := (∀ i, (κ.e i).natAbs ≤ A) ∧
  ((κ.e = 0 ∧ κ.ε = 0 ∧ κ.N = 0) ∨
  (κ.e ≠ 0 ∧ κ.ε = 0 ∧ κ.N = min (l + c + ∑ i, (κ.e i).natAbs) W) ∨ (κ.ε = 1 ∧ κ.N = W))

def Covec (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ModP.Fbar p))
    (Q : Alg (ModP.Fbar p) fun _ : Fin s => n) (R : Alg (ModP.Fbar p) fun _ : TowerConstants2 Φ s => n) :
    Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ModP.Fbar p) S] (T : WittPt p (Fin s) S) (Θ : WittVector p S)
    (v : WittPt p Φ S) (u : Bool → (WittVector p S)ˣ),
    let c' := fun g => WittVector.map (algebraMap (ModP.Fbar p) S) (c g)
    IsUnit (field3 c' T 𝓜.dl) → field8 c' T Θ 𝓜.W = 0 →
    (∀ f, field3 c' T 𝓜.dl * v f = field8 c' T Θ (𝓜.el f)) →
    ev (ModP.Fbar p) _ T Q =
      (κ.mul2 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (ModP.Fbar p) _ (κ.tower2 𝓜 v u) R

theorem fin_abs_pred_finite (Φ B : Type) [Finite Φ] [Finite B] (s l c W A : ℕ) :
    {κ : Fin3 Φ B s | κ.Pred6 l c W A}.Finite := by
  let g : Fin3 Φ B s → B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ :=
    fun κ => (κ.frame, κ.top, κ.side, κ.e, κ.ε, κ.N)
  have hg : Function.Injective g := by
    rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
    simp_all [g]
  refine Set.Finite.of_finite_image (f := g) ?_ hg.injOn
  refine (Set.finite_univ.prod <| Set.finite_univ.prod <| Set.finite_univ.prod <|
    (Set.Finite.pi' fun _ => Set.finite_Icc (-(A : ℤ)) A).prod <|
      (Set.finite_Iic 1).prod (Set.finite_Iic W)).subset ?_
  rintro _ ⟨κ, ⟨he, hk⟩, rfl⟩
  refine ⟨trivial, trivial, trivial, fun i => abs_le.mp ?_, ?_, ?_⟩
  · exact Int.abs_eq_natAbs (κ.e i) ▸ Int.ofNat_le.mpr (he i)
  · rcases hk with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ <;> simp [g, h]
  · rcases hk with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp [g, h]

end Fin3

def EqAndRoot {γ Φ B Λ 𝒜 : Type} {s g ρ : ℕ} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜]
    (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) (c : γ → Λ)
    (M : NSEq.GenImpFin Λ 𝒜 s g ρ Φ B) : Prop :=
  M.fr = 𝓜.fr ∧ M.root = 𝓜.root ∧ (∀ β, M.jacMulProd β = M.gen (𝓜.field27 β)) ∧
    ∀ (S : Type) [CommRing S] (τ : Λ →+* S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      IsUnit (field3 (τ ∘ c) T 𝓜.dl) → field8 (τ ∘ c) T Θ 𝓜.W = 0 →
      (∀ f, field3 (τ ∘ c) T 𝓜.dl * v f = field8 (τ ∘ c) T Θ (𝓜.el f)) →
      ∃ χ : 𝒜 →+* S, (∀ a, χ (algebraMap Λ 𝒜 a) = τ a) ∧ ∀ f, χ (M.gen f) = v f

def FactPrimeLt2 {γ Φ B : Type} {s : ℕ} (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (𝒞 : Set (Fin3 Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (ModP.Fbar p),
    MemAevalEq I c →
    ∃ Q : Alg (ModP.Fbar p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ wtLE p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ wtLE p _ _ 1 k ∧ κ.Covec 𝓜 l D p n c Q R

def FintypeMvPolynomialIdeal8 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)), CommRingImpFin 𝓜 I → ∀ (p : ℕ) [Fact p.Prime]
  (c : γ → WittVector p (ModP.Fbar p)), MemAevalEq I c →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra (WittVector p (ModP.Fbar p)) 𝒜] (g ρ : ℕ)
    (M : NSEq.GenImpFin (WittVector p (ModP.Fbar p)) 𝒜 s g ρ Φ B), EqAndRoot 𝓜 c M →
  ∀ (l m D k : ℕ) (Q : Alg (ModP.Fbar p) fun _ : Fin s => m + 1) (κ : Fin3 Φ B s),
    M.ExistsMvPolynomialPred p (ModP.Fbar p) (RingHom.id _) l m (D * p ^ m) (k * p ^ m) Q κ.frame κ.e
      κ.ε (κ.N * p ^ m) →
    ∃ R, R ∈ wtLE p _ _ 1 (D + k : ℕ) ∧ κ.Covec 𝓜 l D p (m + 1) c Q R

def FintypeMvPolynomialZero : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ)
    (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) (l D c W A : ℕ),
  0 < A → ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B)
  (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → Fin3 Φ B s)
      (b' : FinitePlace F → Fin3 Φ B s),
      (∀ j, ht (u j : F) ≤ 2 * ∑ f, logHeight₁ (v f) + 1) ∧
      (∀ w, (a' w).Pred6 l c W A ∧ ∀ i, w ((a' w).tower2 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).Pred6 l c W A ∧ ∀ i, w ((b' w).tower2 𝓜 v u i) ≤ 1) ∧
      l * Arithmetic2.V.sumInfinitePlaceMult (fun β => (v (𝓜.field27 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b -
          (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + (1 + Real.log |(discr F : ℝ)|)) ≤
        subSumInfinitePlace (fun κ : Fin3 Φ B s => κ.mul2 𝓜 l D v u) a' b'

end ExplicitBounds2.NSDominates
