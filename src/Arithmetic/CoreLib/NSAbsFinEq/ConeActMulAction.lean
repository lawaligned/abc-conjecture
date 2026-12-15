module

public import Arithmetic.CoreLib.NSAbsFinEq.MetricSpaceZeroMulAction
public import Arithmetic.CoreLib.NSAbsFinEq.ProjectiveVarieties

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq

inductive fn3
  | fin (u : ℕ → ℕ)
  | inf (u : ℕ → ℕ)
def fn3.u : fn3 → ℕ → ℕ | .fin u => u | .inf u => u
def fn3.eq6 : fn3 → impTheoremOmega | .fin u => fn274 u | .inf _ => 1
def fn3.linForm : fn3 → impOmegaImp → impOmegaImp → impOmegaImp
  | .fin u, X, Y => X + fn274 u • Y
  | .inf u, X, Y => fn274 u • X + Y
noncomputable def fn3.depth (R : UltrafilterFilterLeAtTopImp) (𝔭 : fn3) : ℝ := R.fn65 fun i => Real.log (𝔭.u i)
def fn3.IsValid (R : UltrafilterFilterLeAtTopImp) (𝔭 : fn3) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), 2 ≤ 𝔭.u i) ∧ R.Exists2 (fn274 𝔭.u) ∧ ∀ u, 𝔭 = .inf u → 0 < 𝔭.depth R
def fn3.AbsFinEq (R : UltrafilterFilterLeAtTopImp) : fn3 → fn3 → Prop
  | .fin u, .fin v => ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i)
  | .inf _, .inf _ => False
  | _, _ => True

def eqMin (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (p q : σ × Fin n) : ℝ :=
  if p.1 = q.1 then (min (p.2 : ℕ) q.2 + 1) * κ else 0
def wt (n i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then i else 1
def top (n : ℕ) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then t else 0
def totalOf (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : ℝ := ∑ j, (a j : ℝ) * ((j : ℕ) + 1) * κ

def fn162 {n : ℕ} (a : Fin n → ℝ≥0) (l : ℕ) : ℝ≥0 := ∑ j : Fin n, if l ≤ (j : ℕ) then a j else 0
def field33 {n : ℕ} (a a' : Fin n → ℝ≥0) : Prop :=
  ∀ l, fn162 a' l ≤ fn162 a l ∧ fn162 a l ≤ fn162 a' l + 1 ∧ fn162 a (l + 1) ≤ fn162 a' l

structure ConeActMulAction (R : UltrafilterFilterLeAtTopImp) where
  X : Type
  [cone : MetricSpaceZeroMulAction X]
  [act : MulAction ProjectiveVarieties X]
  smulEqSmul : ∀ (g : ProjectiveVarieties) (x y : X), g • (x ⊞ y) = g • x ⊞ g • y
  projectiveVarietiesGeZero : ∀ (g : ProjectiveVarieties) (t : ℝ≥0) (x : X), g • t • x = t • g • x
  inner_SmulEqInner_ : ∀ (g : ProjectiveVarieties) (x y : X), inner_ (g • x) (g • y) = inner_ x y
  D : X → ℝ
  zero_le2 : ∀ x, 0 ≤ D x
  smul_eq_mul2 : ∀ (t : ℝ≥0) x, D (t • x) = t * D x
  smulEq3 : ∀ (g : ProjectiveVarieties) x, D (g • x) = D x
  lowerSemicontinuous : LowerSemicontinuous D
  bdd : ℝ≥0 → Set X
  clip : ℝ≥0 → X → X
  clipMemBdd : ∀ A x, clip A x ∈ bdd (2 * A)
  le4 : ∀ A x, D (clip A x) ≤ D x
  nrmLeNrm : ∀ A x, nrm (clip A x) ≤ nrm x
  tendstoEqGtAtTop : ∀ x, Tendsto (fun A => clip A x) atTop (𝓝 x)
  bdd_smul : ∀ A (t : ℝ≥0) x, x ∈ bdd A → t • x ∈ bdd (t * A)
  κ : ℝ
  zeroLt7 : 0 < κ
  K : {σ : Type} → [Fintype σ] → (σ → impOmegaImp) → (σ × Fin R.n → ℝ≥0) → X
  field156 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → impOmegaImp), (∀ α, ∃ z, R.Pred45 (Z α) z) → R.EqGtISup Z →
    ∃ c : CombImpGe X (σ × Fin R.n) (eqMin σ R.n κ), c.comb = K Z
  field122 : ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → impOmegaImp) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0),
    (∀ α, ∃ z, R.Pred45 (Z α) z) → R.EqGtISup Z → (∀ p, p.1 ∉ Set.range e → a p = 0) →
    K Z a = K (Z ∘ e) fun p => a (e p.1, p.2)
  field162 : ∀ {σ : Type} [Fintype σ] (Z : σ → impOmegaImp) (g : ProjectiveVarieties) a, (∀ α, ∃ z, R.Pred45 (Z α) z) →
    g • K Z a = K (fun α => g • Z α) a
  field139 : ∀ {σ : Type} [Fintype σ] (Z Z' : σ → impOmegaImp) a, (∀ α, ∃ z, R.Pred45 (Z α) z) → (∀ α i, Loc (Z' α i)) →
    (∀ α, R.EqFilterEqGtRealAbs (Z α) (Z' α)) → K Z a = K Z' a
  field153 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → impOmegaImp) (α γ : σ) (β χ : impTheoremOmega) a, α ≠ γ →
    (∀ α, ∃ z, R.Pred45 (Z α) z) → R.EqGtISup Z → R.Exists2 β → R.Exists2 χ → (∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) →
    (∃ z, R.Pred45 (β • Z α + χ • Z γ) z) → (∀ l, fn162 (fun j => a (α, j)) l ≤ fn162 (fun j => a (γ, j)) l) →
    K (Function.update Z α (β • Z α + χ • Z γ)) a = K Z a
  field143 : ∀ (Z : impOmegaImp) z (a : Fin R.n → ℝ≥0), R.Pred45 Z z →
    D (K (fun _ : Unit => Z) fun p => a p.2) ≤ totalOf R.n κ a * R.fn65 z
  B : fn3 → Type
  [powAddOneDivSub : ∀ 𝔭, MetricSpace (B 𝔭)]
  [arg3 : ∀ 𝔭, Convexity (B 𝔭)]
  [arg16 : ∀ 𝔭, MulAction ProjectiveVarieties (B 𝔭)]
  [arg50 : ∀ 𝔭, IsIsometricSMul ProjectiveVarieties (B 𝔭)]
  ν : ∀ 𝔭, X → B 𝔭
  field5 : ∀ 𝔭, X → B 𝔭 → ℝ
  smulEqSmul2 : ∀ 𝔭 (g : ProjectiveVarieties) x, 𝔭.IsValid R → ν 𝔭 (g • x) = g • ν 𝔭 x
  distLeDist : ∀ 𝔭 x y, 𝔭.IsValid R → dist (ν 𝔭 x) (ν 𝔭 y) ≤ dist x y
  distEq : ∀ 𝔭 x, 𝔭.IsValid R → dist (ν 𝔭 x) (ν 𝔭 0) = nrm x
  memIcc : ∀ 𝔭 x, 𝔭.IsValid R → Convexity.MemIccZeroOneSub (field5 𝔭 x)
  eqZero : ∀ 𝔭 x, 𝔭.IsValid R → field5 𝔭 x (ν 𝔭 0) = 0
  smulEq : ∀ 𝔭 (t : ℝ≥0) x p, 𝔭.IsValid R → field5 𝔭 (t • x) p = t * field5 𝔭 x p
  smul3 : ∀ 𝔭 (g : ProjectiveVarieties) x p, 𝔭.IsValid R → field5 𝔭 (g • x) (g • p) = field5 𝔭 x p
  sub8 : ∀ 𝔭 x y p q, 𝔭.IsValid R → (field5 𝔭 x p - field5 𝔭 y p) - (field5 𝔭 x q - field5 𝔭 y q) ≤ dist x y * dist p q
  inner_Le : ∀ 𝔭 x z, 𝔭.IsValid R → inner_ x z ≤ field5 𝔭 x (ν 𝔭 z)
  distPowLeDistPow : ∀ 𝔭 x p, 𝔭.IsValid R → dist p (ν 𝔭 x) ^ 2 ≤ dist p (ν 𝔭 0) ^ 2 + nrm x ^ 2 - 2 * field5 𝔭 x p
  col : ∀ {ι : Type} [Fintype ι] (𝔭 : ι → fn3) (p : ∀ a, B (𝔭 a)) (x z : X), (∀ a, (𝔭 a).IsValid R) →
    Pairwise (fun a a' => (𝔭 a).AbsFinEq R (𝔭 a')) →
    (-D x + ∑ a, (𝔭 a).depth R * field5 _ x (p a)) + (-D z + ∑ a, (𝔭 a).depth R * field5 _ z (p a)) ≤
      -D (x ⊞ z) + ∑ a, (𝔭 a).depth R * field5 _ (x ⊞ z) (p a)
  mem8 : ∀ (Ps : ℕ → Finset ℕ) x y (e : ℝ), (∀ i, ∀ P ∈ Ps i, P.Prime) → (fn3.fin fun i => ∏ P ∈ Ps i, P).IsValid R →
    (∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → dist (ν (.fin P) x) (ν (.fin P) y) ≤ e) →
    dist (ν (.fin fun i => ∏ P ∈ Ps i, P) x) (ν (.fin fun i => ∏ P ∈ Ps i, P) y) ≤ e

attribute [instance] ConeActMulAction.cone ConeActMulAction.act ConeActMulAction.powAddOneDivSub ConeActMulAction.arg3 ConeActMulAction.arg16 ConeActMulAction.arg50

namespace ConeActMulAction
variable {R : UltrafilterFilterLeAtTopImp} (W : ConeActMulAction R)

def ζ (t : ℝ≥0) (Z : impOmegaImp) : W.X := W.K (fun _ : Unit => Z) fun p => top R.n t p.2
def mulDefEqFieldSub : ℝ := R.n * W.κ
def fn188 (𝔭 : fn3) (z x : W.X) : ℝ := W.field5 𝔭 z (W.ν 𝔭 x) - inner_ x z
def MemEqZeroDefFintypeImp (𝔭 : fn3) (S : Set W.X) : Prop := ∀ x ∈ S, ∀ z ∈ S, W.fn188 𝔭 z x = 0
def FintypeImpMem (𝔭 : fn3) (𝔖 : Set (ℕ → ℝ)) : Prop :=
  ∀ {σ : Type} [Fintype σ] (Z : σ → impOmegaImp) z, R.LocAndFilterLe Z z → (∀ α, z α ∈ 𝔖) → W.MemEqZeroDefFintypeImp 𝔭 (Set.range (W.K Z))
def Pred28 (𝔭 : fn3) (𝔖 : Set (ℕ → ℝ)) (w w' : ℕ → ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → impOmegaImp) z (α γ : σ) a, α ≠ γ → R.LocAndFilterLe Z z → z α = w → z γ = w' →
    (∀ δ, δ ≠ α → δ ≠ γ → z δ ∈ 𝔖) → field33 (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + 𝔭.eq6 • Z γ)) a) = W.ν 𝔭 (W.K Z a)

def LeMemAnd (𝔭 : fn3) (𝔖 : Set (ℕ → ℝ)) (r : ℕ) (z : ℕ → ℕ → ℝ) : Prop :=
  (∀ α ≤ r, z α ∈ 𝔖 ∧ R.FilterLeAnd (z α)) ∧ ∀ α < r, W.Pred28 𝔭 𝔖 (z α) (z (α + 1)) ∧
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.eq6 i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)
def And3 (𝔖 : Set (ℕ → ℝ)) (P : ℕ → ℕ) : Prop :=
  W.FintypeImpMem (.fin P) 𝔖 ∧
  (∀ (Z : Fin 2 → impOmegaImp) z, R.LocAndFilterLe Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    W.MemEqZeroDefFintypeImp (.fin P) (Set.range (W.K ![Z 0 + Z 1, Z 0]))) ∧
  ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    (∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)) → W.Pred28 (.fin P) 𝔖 w w'

structure Struct24 where
  m : ℕ
  u : Fin m → ℕ → ℕ
  pt : ∀ a, W.B (.fin (u a))
  ok : ∀ a, (fn3.fin (u a)).IsValid R
  field101 : Pairwise fun a a' => (fn3.fin (u a)).AbsFinEq R (.fin (u a'))
  squarefree2 : ∀ a i, Squarefree (u a i)
  fixed : ∃ H : Fin m → Set ProjectiveVarieties, UltrafilterFilterLeAtTopImp.ExistsProjectiveVarietiesImp H ∧ ∀ a, ∀ g ∈ H a, g • pt a = pt a
  𝔞 : ℝ
  finDepthMul : ∀ a, (fn3.fin (u a)).depth R * dist (pt a) (W.ν _ 0) ≤ 𝔞
noncomputable def Struct24.mul2 {W : ConeActMulAction R} (τ : W.Struct24) (x : W.X) : ℝ :=
  ∑ a, (fn3.fin (τ.u a)).depth R * W.field5 _ x (τ.pt a)
noncomputable def Struct24.bound {W : ConeActMulAction R} (τ : W.Struct24) : ℝ := 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * τ.𝔞
end ConeActMulAction

structure FintypeDecidableEqImp (R : UltrafilterFilterLeAtTopImp) (a b c : ℕ → ℕ) extends ConeActMulAction R where
  fn265 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → impOmegaImp) z (α γ : σ) w (𝔭 : fn3), α ≠ γ →
    R.LocAndFilterLe Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.IsValid R →
    field33 (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ fn270, R.Pred45 (𝔭.linForm (Z α) (Z γ)) fn270) →
    ∀ ε > 0, ∃ x : X, dist x (K (Function.update Z α (𝔭.linForm (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (nrm (K Z w) ^ 2 - (totalOf R.n κ (fun j => w (α, j)) - totalOf R.n κ fun j => w (γ, j))) + D x
        - D (K Z w) - ε ≤ 𝔭.depth R * toConeActMulAction.field5 𝔭 x (ν 𝔭 (K Z w))
  good : ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.window i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.setsEqAbs ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      toConeActMulAction.And3 𝔖 P
  structSubAdd : ∀ (τ : toConeActMulAction.Struct24) x, -D x + τ.mul2 x ≤ τ.bound * nrm x
  S : X → X → X → ℝ
  leDistAddDist : ∀ x y z x' y' z', S x y z - S x' y' z' ≤ dist x x' + dist y y' + dist z z'
  fn157 : (ℕ → ℕ) → X → X → ℝ
  fn208 : X → X → ℝ
  eqMul2 : ∀ (v v' u : ℕ → ℕ) (r : ℕ) y z, (∀ i, v i = v' i * u i ^ r) → (fn3.fin u).IsValid R →
    (fn3.fin v').depth R = 0 → R.Exists2 (fn274 v') → (∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) →
    fn157 v y z = (fn3.fin u).depth R * toConeActMulAction.field5 _ y (ν (.fin u) ((r : ℝ≥0) • z))
  eqZero3 : ∀ v y z, (fn3.fin v).depth R = 0 → R.Exists2 (fn274 v) → fn157 v y z = 0
  inf2 : ∀ (u : ℕ → ℕ) (ξ : ℝ≥0) y z, (fn3.inf u).IsValid R →
    R.fn65 (fun i => Real.log (c i / a i)) = ξ * (fn3.inf u).depth R →
    fn208 y z = (fn3.inf u).depth R * toConeActMulAction.field5 _ y (ν (.inf u) (ξ • z))
  subLe2 : ∀ v y z y' z', R.Exists2 (fn274 v) → fn157 v y z - fn157 v y' z' ≤
    (fn3.fin v).depth R * (dist y y' * nrm z + nrm y' * dist z z')
  UniformBounds : ∀ (τ : toConeActMulAction.Struct24) (A₀ A₁ : ℝ≥0) (z₀ z₁ field58 y : X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ bdd A₀ → z₁ ∈ bdd A₀ → field58 ∈ bdd A₀ → y ∈ bdd A₁ →
    -D y + τ.mul2 y + fn157 a y z₀ + fn157 b y z₁ + fn157 c y field58 + fn208 y z₀ ≤
      (fn3.fin c).depth R * (nrm y * (S z₀ z₁ field58 + nrm y) + 9 * A₁ ^ 2) +
      ((D z₀ - τ.mul2 z₀) + (D z₁ - τ.mul2 z₁) + (D field58 - τ.mul2 field58)) + 2 * (3 * A₀ + A₁) * τ.bound
  κ₁ : ℝ
  finImpImpOmega : ∀ (Z : Fin 2 → impOmegaImp) z, R.LocAndFilterLe Z z → (∀ α, 0 < R.fn65 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * κ - 3 / 2 * κ₁) * R.n ≤ √(R.n * κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * κ) -
      S (toConeActMulAction.ζ 1 (Z 0)) (toConeActMulAction.ζ 1 (Z 0 + Z 1)) (toConeActMulAction.ζ 1 (Z 1)) ^ 2))

namespace FintypeDecidableEqImp
variable {R : UltrafilterFilterLeAtTopImp} {a b c : ℕ → ℕ} (W : FintypeDecidableEqImp R a b c)

structure FintypeDecidableEqImpZeroLt (R : UltrafilterFilterLeAtTopImp) where
  σ : Type
  [arg26 : Fintype σ]
  ι : Type
  [fι : Fintype ι]
  [arg54 : DecidableEq ι]
  fn170 : σ → ι
  Z : σ → impOmegaImp
  z : σ → ℕ → ℝ
  t : ι → ℝ
  zero_lt : ∀ k, 0 < t k
  card : ∀ k, (Finset.univ.filter fun α => fn170 α = k).card ≤ 2
  locAnd : ∀ k, R.LocAndFilterLe (fun α : {α // fn170 α = k} => Z α) fun α => z α
  zeroLt13 : ∀ α, 0 < R.fn65 (z α)
  isUniform : ∀ Q : ι → ℕ → ℕ, (∀ k i, 1 ≤ Q k i) → (∀ k, R.Exists2 (fn274 (Q k)) ∧ (fn3.fin (Q k)).depth R < t k) →
    R.EqGtISupMapEq Z fun α => Q (fn170 α)
attribute [instance] FintypeDecidableEqImpZeroLt.arg26 FintypeDecidableEqImpZeroLt.fι FintypeDecidableEqImpZeroLt.arg54
noncomputable def fn83 (d : FintypeDecidableEqImpZeroLt R) (x : W.X) : ℝ :=
  ∑ k, d.t k * inner_ x (W.K (fun α : {α // d.fn170 α = k} => d.Z α) fun p => top R.n 1 p.2)

end FintypeDecidableEqImp

noncomputable def mulAddMul2 (n r : ℕ) : ℝ := √(32 * n / r + 64 * n ^ 2 / r ^ 2)
noncomputable def mulSqrtMul (n r : ℕ) : ℝ := 3 * √(8 * mulAddMul2 n r + 4 * mulAddMul2 n r ^ 2)

end CoreLib.NSAbsFinEq
