module

public import Arithmetic.CoreLib.JetTheory.AllAtoms

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace CoreLib.JetTheory
open NSAbsFinEq

abbrev factPrimeImp := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ℝ →
  Term (Constraint (WittPt (ZMod (p ^ n)))) → Term (Constraint (WittPt (ZMod (p ^ n)))) → ℝ
abbrev fn292 := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ModP.ModPSystem p) (n : ℕ), Struct71 W n → ℝ → Prop

def one_one : Finset (Fin 7) := {0, 1, 4, 5, 6}
def sig {A : Type} [CommRing A] (v : Fin 3) (e : ℕ) (z : Fin 3 → A) : WittPt A :=
  ![![z 1 ^ e * z 2, z 0, z 1 ^ e * z 2 - z 0] v, ![z 0, z 1 ^ e * z 2, z 0] v, 0, 0, z 1, z 2, z 1]
def zeroOneZero {A : Type} [CommRing A] (v : Fin 3) (z : Fin 2 → A) : WittPt A :=
  ![z 0, z 1, z 0, z 1, 0, 0, ![z 0, z 1, z 0 + z 1] v]
def fn167 (d B : ℕ) : List (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d → Fin (B + 1))).toList.map fun z i => ((z i : ℕ) : ℤ)
def up (A : Type) [IntCast A] (x : Term (Constraint (WittPt ℤ))) : Term (Constraint (WittPt A)) :=
  x.map (Constraint.map fun z l => (z l : A))

structure Zero5 where
  n : ℕ
  r₀ : ℕ
  B : ℕ
  θ : ℝ
  g : ℕ → ℝ
  geZero : ℝ≥0
  fn133 : ℝ≥0
  γ₁ : ℝ
  g₂ : ℝ
  γ₂ : ℝ
  field27 : ℝ

namespace Zero5
variable (c : Zero5)
def zeroOneDefFinImp : Fin 7 → ℝ≥0 := ![0, 0, 0, 0, 1, 1, 1]
def w₁ : Fin 7 → ℝ≥0 := ![c.geZero, c.fn133, 0, 0, 0, 0, 0]
def w₂ : Fin 7 → ℝ≥0 := ![c.geZero, c.fn133, c.geZero, c.fn133, 0, 0, 0]
def h {V : Type} : Term (Constraint V) := .atom (.c zeroOneDefFinImp c.θ)
def o (γ : ℝ) : Term (Constraint (WittPt ℤ)) := .atom (.t 0 {6} γ)
def a (v : Fin 3) (e : ℕ) : Term (Constraint (WittPt ℤ)) :=
  .foldrSupDef (.atom (.t (sig v e 0) one_one (5 * c.θ))) ((fn167 3 c.B).map fun z => .atom (.t (sig v e z) one_one (5 * c.θ)))
def d (v : Fin 3) : Term (Constraint (WittPt ℤ)) :=
  .foldrSupDef (.atom (.t (zeroOneZero v 0) Finset.univ (3 * c.θ)))
    ((fn167 2 c.B).map fun z => .atom (.t (zeroOneZero v z) Finset.univ (3 * c.θ)))
open Classical in
def types : Finset (Fin 3 × ℕ) := (Finset.univ ×ˢ Finset.Icc 1 (c.r₀ ^ 2)).filter fun q => 0 < c.g q.2
def k₁ : Term (Constraint (WittPt ℤ)) :=
  .foldrSupDef (c.h ⊔ .atom (.c c.w₁ c.γ₁)) (c.types.toList.map fun q => c.a q.1 q.2 ⊓ o (c.g q.2 + 4 * c.θ))
def k₂ : Term (Constraint (WittPt ℤ)) :=
  .foldrSupDef (c.h ⊔ .atom (.c c.w₂ c.γ₂)) ([1, 2].map fun v => c.k₁ ⊓ c.d v ⊓ o (c.g₂ + 2 * c.θ))

structure FreeWittPtZMod (D : factPrimeImp) (p : ℕ) [Fact p.Prime] (N : ℝ) : Prop where
  free : ∀ (z z' : WittPt (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, z l = z' l) → 0 ≤ θ' →
    D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T θ')) = 0
  wittPtZModPow : ∀ (z z' : WittPt (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, (l : ℕ) < 4 → z l = z' l) →
    0 ≤ θ' → D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T (θ' + c.θ)) ⊔ c.h) = 0
  memTypesAtom : ∀ q ∈ c.types, ∀ z, D p c.n N (.atom (.t (sig q.1 q.2 z) one_one (4 * c.θ))) (up _ (c.a q.1 q.2)) = 0
  atomZeroOneUniv : ∀ v z, D p c.n N (.atom (.t (zeroOneZero v z) Finset.univ (2 * c.θ))) (up _ (c.d v)) = 0
  zModPowIsUnit : ∀ x y : ZMod (p ^ c.n), IsUnit y → IsUnit (x + y) →
    c.field27 ≤ D p c.n N (.atom (.t ![x, y, x, y, 0, 0, 0] Finset.univ c.θ)) (up _ c.k₂)
end Zero5

def ExistsGeZero (D : factPrimeImp) : Prop :=
  ∃ C : ℝ, ∀ (r₀ : ℕ) (L : ℝ) (geZero fn133 : ℝ≥0), 1 ≤ r₀ → geZero ≤ 3 / 5 → 1 / 2 ≤ fn133 → fn133 ≤ 3 / 5 →
    ∃ (c : Zero5) (T Λ N₀ P₀ : ℝ), c.r₀ = r₀ ∧ c.geZero = geZero ∧ c.fn133 = fn133 ∧ 0 < c.n ∧ 0 < T ∧ L ≤ Λ ∧ 0 < c.θ ∧ 0 < c.field27 ∧
      (∀ e : ℕ, 1 ≤ e → e ≤ r₀ ^ 2 → T * ((e - 1) * Λ - C * e) ≤ c.g e) ∧
      0 ≤ c.γ₁ ∧ c.γ₁ ≤ T * ((geZero + fn133) * Λ + C) ∧ 0 ≤ c.γ₂ ∧ c.γ₂ < c.g₂ ∧
      ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), P₀ ≤ p → N₀ ≤ N → N ^ 3 ≤ p → c.FreeWittPtZMod D p N

def ListTermConstraint (X : fn292) (D : factPrimeImp) : Prop :=
  ∀ (n : ℕ) {V : Type} (𝒲 : List (Term (Constraint V) × Term (Constraint V))) (η : ℝ), 0 < n →
    (∀ q ∈ 𝒲, q.1.AllAtoms Constraint.IsValid ∧ q.2.AllAtoms Constraint.IsValid) → 0 < η →
    ∃ (s : ZeroZero2) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ModP.ModPSystem p) (ζ : Struct71 W n) (σ : ℝ)
      (E : bool n → Omega → ZMod (p ^ n)) (y : V → WittPt (ZMod (p ^ n))),
      X p W n ζ (σ ^ 2) → IsUniform (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      let val := fun x : Term (StructImpGeZero (WittPt (ZMod (p ^ n))) n) => x.eval (absEqStepMul ζ E σ)
      let x2 := ModularVal.rel (val (s.M n)) (val (s.Alg n))
      v₀ ≤ x2 ∧ ∀ q ∈ 𝒲,
        |ModularVal.rel (val ((q.1.map (Constraint.map y)).aux35 (s.S n))) (val ((q.2.map (Constraint.map y)).aux35 (s.S n))) -
          x2 * D p n (s.N * σ) (q.1.map (Constraint.map y)) (q.2.map (Constraint.map y))| ≤ η * x2

def And2 (R : UltrafilterFilterLeAtTopImp) (τ : Fin 7 → ℝ≥0) (x : WittPt impTheoremOmega) : Prop :=
  ∀ l, R.Exists2 (x l) ∧ R.fn65 (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l

def eq52 (i m : ℕ) (x : WittPt impTheoremOmega) : WittPt (ZMod m) := fun l => (x l i : ZMod m)

structure ValLatticeStructImpWittPt (X : fn292) (R : UltrafilterFilterLeAtTopImp) (τ : Fin 7 → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : ValLattice 𝔏]
  val : StructImpGeZero (WittPt impTheoremOmega) R.n → 𝔏
  Tight : WittPt impTheoremOmega → Set 𝔏
  field14 : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, And2 R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : Struct4 R.n → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  structImpWittPtImpTheorem : ∀ x : StructImpGeZero (WittPt impTheoremOmega) R.n, And2 R τ x.y → x.Pred63 → val x ∈ Tight x.y
  andImpMemTightMem : ∀ z, And2 R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  andImpMem : ∀ z, And2 R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  wittPtTightEq : ∀ y : WittPt ℤ, Tight (fun l => (y l : impTheoremOmega)) = Tight 0
  le27 : ∀ u g S S', (fn3.fin u).IsValid R → 0 ≤ g → field14 u g S S' ≤ (fn3.fin u).depth R * g * ModularVal.rel S S'
  s''2 : ∀ u g S S' S'', (fn3.fin u).IsValid R → 0 ≤ g → field14 u g S S'' ≤ field14 u g S S' + field14 u g S' S''
  field159 : ∀ u g z S', (fn3.fin u).IsValid R → 0 ≤ g → And2 R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    field14 u g (S₁ ⊔ S₂) S' ≤ field14 u g S₁ S' + field14 u g S₂ S'
  field155 : ∀ u g z S, (fn3.fin u).IsValid R → 0 ≤ g → And2 R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    field14 u g S (S₁ ⊓ S₂) ≤ field14 u g S S₁ + field14 u g S S₂
  con : ∀ u g z s β, (fn3.fin u).IsValid R → 0 < (fn3.fin u).depth R → 2 * (fn3.fin u).depth R < τ 6 → 0 ≤ g → And2 R τ z →
    z 6 = fn274 u → (∀ b, s b = if Struct4.eq38 b = 6 then 1 else 0) → field14 u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  fintypeImpFin : ∀ {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) z (ω : Fin 7 → ℝ≥0) (γ : ℝ) S K,
    (∀ f, (fn3.fin (u f)).IsValid R ∧ 0 ≤ g f) → Pairwise (fun f f' => (fn3.fin (u f)).AbsFinEq R (.fin (u f'))) →
    And2 R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z → K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω β.eq38, 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω β.eq38, γ⟩ ≤ K →
    (∑ f, (fn3.fin (u f)).depth R * g f - γ) * ModularVal.rel S K ≤ ∑ f, field14 (u f) (g f) S K
  W : ∀ P : Nat.Primes, ModP.ModPSystem P
  ζ : ∀ p : ℕ × Nat.Primes, Struct71 (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, bool R.n → Omega → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.comapEqGtOneDef, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ IsUniform fun ω α => E p α ω
  le24 : Tendsto σ R.comapEqGtOneDef atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.comapEqGtOneDef, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : Term (StructImpGeZero (WittPt impTheoremOmega) R.n), x.AllAtoms (fun a => And2 R τ a.y ∧ a.Pred63) →
    x'.AllAtoms (fun a => And2 R τ a.y ∧ a.Pred63) →
    Tendsto (fun p : ℕ × Nat.Primes => ModularVal.rel ((x.map (StructImpGeZero.map (eq52 p.1 _))).eval (absEqStepMul (ζ p) (E p) (σ p)))
      ((x'.map (StructImpGeZero.map (eq52 p.1 _))).eval (absEqStepMul (ζ p) (E p) (σ p)))) R.comapEqGtOneDef (𝓝 (ModularVal.rel (x.eval val) (x'.eval val)))

attribute [instance] ValLatticeStructImpWittPt.rk

def UltrafilterFilterFinImp (X : fn292) : Prop :=
  ∀ (R : UltrafilterFilterLeAtTopImp) (τ : Fin 7 → ℝ≥0), 0 < R.n → (∀ l, 0 < τ l ∧ τ l < 2 ∧ ∃ q : ℚ, (τ l : ℝ) = q) → Nonempty (ValLatticeStructImpWittPt X R τ)

end CoreLib.JetTheory
