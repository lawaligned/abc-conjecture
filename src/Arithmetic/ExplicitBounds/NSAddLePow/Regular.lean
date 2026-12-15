import Arithmetic.ExplicitBounds.Zero.Height

section

open scoped BigOperators
noncomputable section
namespace ExplicitBounds2.NS393.NSAddLePow
open Arithmetic2 MvPolynomial NumberField CoreLib CoreLib.JetTheory.Jet Arithmetic2.V
    NS393.Zero4
  Arithmetic2.V.EffectiveForm
open Fintype (card)

section Sec151
variable {ι S : Type} [CommRing S] {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι)

def lead (i : Fin (n + 1)) : S := (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)).det

def def2 (i : Fin n) (l : ι) : S := lead M (Function.update τ i l) i.succ
end Sec151

def FieldAbsoluteValueMatrix : Prop := ∀ (L ι : Type) [Field L] (w : AbsoluteValue L ℝ) (n : ℕ)
  (M : Matrix ι (Fin n) L) (τ₀ : Fin n ≃ ι), lead M τ₀ (Fin.last n) ≠ 0 → ∃ τ : Fin n ≃ ι,
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i : Fin n, (∀ l, w (def2 M τ i l) ≤ w (lead M τ i.succ)) ∧ ∀ B : ℝ,
      (∀ l, w (M l i) ≤ B) → w (lead M τ i.succ) ≤ 2 ^ n * B * w (lead M τ i.castSucc) ∧
        (IsNonarchimedean w → w (lead M τ i.succ) ≤ B * w (lead M τ i.castSucc))

def FieldMatrixFinImpFin : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L) (τ : Fin n → ι)
  (i : Fin n), lead M τ i.castSucc ≠ 0 → ∃ c : Fin n → L, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧
    ∀ l, def2 M τ i l = lead M τ i.castSucc * ∑ j, M l j * c j

structure ImpFinImpFinImp (ι : Type) (s s' r' : ℕ) (S : Type) where
  x : ι → S
  V : ι → Fin s → S
  A : ι → Fin s' → S
  ν : ι → Fin r' → S

def ImpFinImpFinImp.map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : ImpFinImpFinImp ι s s' r' S) :
    ImpFinImpFinImp ι s s' r' S' :=
  ⟨fun l => f (z.x l), fun l a => f (z.V l a), fun l a => f (z.A l a), fun l a => f (z.ν l a)⟩

def eqGtDivEqGt {σ ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → ℚ) (V : Matrix σ ι ℚ)
    (A : Matrix (Fin s') ι ℚ)
    (ν : Matrix (Fin r') ι ℚ) : ImpFinImpFinImp ι s s' r' ℚ :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

structure Struct7 (σ : Type) (s s' r : ℕ) where
  kind : Fin 3
  real : Bool
  e : σ ⊕ Fin r → ℤ
  i₀ : σ ⊕ Fin r
  τ : Fin (s + r) ≃ σ ⊕ Fin r
  B : Fin s' → σ ⊕ Fin r

namespace Struct7
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : Struct7 σ s s' r) {S : Type}
  [CommRing S]
  (z : ImpFinImpFinImp (σ ⊕ Fin r) s s' r' S)

def Eq14 (W : ℕ) : Prop := (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧
    (κ.kind = 1 → κ.e κ.i₀ ≠ 0)

def zeroAddMul (D W : ℕ) : ℕ := ![0, D + 2 * ∑ l, (κ.e l).natAbs, W + ∑ l, (κ.e l).natAbs] κ.kind

def fn90 : Matrix (σ ⊕ Fin r) (Fin (s + r)) S := fun l c =>
  let col := fun l => Fin.append (z.V l) (fun j => if l = .inr j then (1 : S) else 0) c
  if κ.kind = 1 ∧ l ≠ κ.i₀ then κ.e κ.i₀ * col l - κ.e l * col κ.i₀ else col l

def leadDefEq (i : Fin (s + r + 1)) : S := lead (κ.fn90 z) κ.τ i

def eqEq16 : S := (Matrix.of fun i j => z.A (κ.B i) j).det

def kindEqOne (i : ℕ) : ℤ := if κ.kind = 1 ∧ (κ.τ.symm κ.i₀ : ℕ) < i then 1 else 0

def fn22 : OptionFinOptionFinDef (σ ⊕ Fin r) r' r → S × S × ℤ × ℤ
  | .inl (.inl (.inl none)) => (1, 1, 1, 0)
  | .inl (.inl (.inl (some l))) => (z.x l, 1, -κ.e l, 0)
  | .inl (.inl (.inr l)) => (1, z.x l, κ.e l + if κ.kind = 2 then 1 else 0, 0)
  | .inl (.inr (none, .inl _)) => (0, 1, 0, 0)
  | .inl (.inr (some l, .inl a)) => ((if κ.kind = 1 then (κ.e κ.i₀ : S) else 1) *
      lead (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a))
        (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _), κ.eqEq16 z, 0, 1)
  | .inl (.inr (none, .inr j)) => (if κ.kind =
                                    1 then def2 (κ.fn90 z) κ.τ (j.natAdd s) κ.i₀ else 0,
      κ.leadDefEq z (j.natAdd s).succ, 1 - κ.kindEqOne (s + j + 1), 0)
  | .inl (.inr (some l, .inr j)) => (if κ.kind = 1 ∧ l =
                                      κ.i₀ then 0 else def2 (κ.fn90 z) κ.τ (j.natAdd s) l,
      κ.leadDefEq z (j.natAdd s).succ, κ.kindEqOne (s + j) - κ.kindEqOne (s + j + 1), 0)
  | .inr none => (1, 1, 0, 1)
  | .inr (some j) => (κ.leadDefEq z (j.natAdd s).succ,
                       (if κ.real then 2 ^ (s + r) else 1) * κ.leadDefEq z (j.natAdd s).castSucc,
      κ.kindEqOne (s + j + 1) - κ.kindEqOne (s + j), 0)

def mul2 (D W l' : ℕ) : S × S × ℤ × ℤ :=
  ((∏ l, z.x l) ^ D * κ.leadDefEq z (Fin.last _) ^ l', κ.leadDefEq z ⟨s, by omega⟩ ^ l',
    l' * (κ.kindEqOne (s + r) - κ.kindEqOne s) - κ.zeroAddMul D W, -(card (σ ⊕ Fin r) * (D + 1) : ℕ))

def Regular (W : ℕ) : Prop := κ.Eq14 W ∧ IsUnit (κ.eqEq16 z) ∧ ∀ i, IsUnit (κ.leadDefEq z i)
end Struct7

def fn147 (u : Bool × Bool → ℚˣ) (b : Bool) (y : ℚ × ℚ × ℤ × ℤ) : ℚ :=
  y.1 / y.2.1 * (u (false, b) : ℚ) ^ y.2.2.1 * (u (true, b) : ℚ) ^ y.2.2.2

def FintypeDecidableEqFintypeImp : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r r' s K k D W l' : ℕ)
    (𝓛 : FintypeImpFin σ r) (ε : Fin s ≃ σ)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (J Λ : ℝ), 0 < r → s + r ≤ K → 0 < k → l' ≤ D → D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤
      l' → 𝓛.Pred7 x V A →
  𝓛.Pred14 x A ν Λ → (8 * (K + 1) * (W + 1) ^ 2 : ℕ) * (1 + Λ) ≤ J → ∑ l,
      Height.logHeight₁ (x l) ≤ K * J →
  ExistsFinsetPrimes x V (J / k) → let z := eqGtDivEqGt ε x V A ν
  ∃ (u : Bool × Bool → ℚˣ) (arg48 : InfinitePlace ℚ → Struct7 σ s 𝓛.s r)
    (κ₁ : FinitePlace ℚ → Struct7 σ s 𝓛.s r), (∀ b, AbcStatement2.ht (u b : ℚ) ≤ (4 * K + 1) * J) ∧
        (∀ κ ∈ Set.range arg48 ∪ Set.range κ₁, κ.Regular z W) ∧
    (∀ (w : InfinitePlace ℚ) i, w (fn147 u (arg48 w).real ((arg48 w).fn22 z i)) ≤ 1) ∧
    (∀ (w : FinitePlace ℚ) i, w (fn147 u (κ₁ w).real ((κ₁ w).fn22 z i)) ≤ 1) ∧
    J ≤ ExplicitBounds2.subSumInfinitePlace (fun κ : Struct7 σ s 𝓛.s r => fn147 u κ.real (κ.mul2 z D W l')) arg48 κ₁

structure Struct22 (σ : Type) (s s' r r' : ℕ) (Φ ψ : Type) where
  ε : Fin s ≃ σ
  name : ImpFinImpFinImp (σ ⊕ Fin r) s s' r' (Option Φ)
  span : σ → Fin s' ⊕ Fin r'
  fn282 : ψ → Struct7 σ s s' r
  classes : ImpOptionImp Φ (Bool × Bool) ψ (OptionFinOptionFinDef (σ ⊕ Fin r) r' r)

def ElimOneEq {Φ S : Type} [CommRing S] (v : Φ → S) (b : Bool) (μ : Option (Φ × (Bool × Bool → ℤ)))
    (y : S × S × ℤ × ℤ) :
    Prop := μ.elim (y.1 = 0) fun μ =>
  y.2.1 * v μ.1 = y.1 ∧ μ.2 = Pi.single (false, b) y.2.2.1 + Pi.single (true, b) y.2.2.2

def Struct22.Pred4 {σ Φ ψ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r r' : ℕ} (𝓛 : FintypeImpFin σ r)
    (𝒩 : Struct22 σ s 𝓛.s r r' Φ ψ) (δ D W l' : ℕ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
    (v : Φ → S) : Prop :=
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      field3 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  ((∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, field3 c z.x (𝓛.ρ i) = 0 ∧ (NSAlgOfSize.NSAndJumpOne.subst c (𝓛.ρ i)).totalDegree ≤
        2 ^ δ) ∧
    IsUnit (eval z.x (eqGt fun i => NSAlgOfSize.NSAndJumpOne.subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, field3 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else field3 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det) ∧
  ((∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
    (∀ a, tangent (z.V · a)) ∧ (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧
      (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l,
        field3 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) =
            0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det) ∧
  ∀ f, (𝒩.fn282 f).Regular z W ∧ ElimOneEq v (𝒩.fn282 f).real (some (𝒩.classes.β f))
    ((𝒩.fn282 f).mul2 z D W l') ∧ ∀ i, ElimOneEq v (𝒩.fn282 f).real (𝒩.classes.z f i)
        ((𝒩.fn282 f).fn22 z i)

def FintypeDecidableEqFintypeImpMvPolynomial : Prop := ∀ (σ γ Φ ψ : Type) [Fintype σ] [DecidableEq σ] (s r r' K δ l y l' : ℕ)
    (𝓛 : FintypeImpFin σ r)
  (𝓜 : NSEq.MvPolynomialFinPolynomial γ 𝓛.s Φ Unit) (𝒩 : Struct22 σ s 𝓛.s r r' Φ ψ) (j : 𝓛.γ → γ)
  (I : Ideal (MvPolynomial γ ℤ)),
  let D := l + 10 * K + 10
  let W := K * 2 ^ l * D
  0 < r → s + r ≤ K → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → l' + (r - 1) * (D + 1) =
      r * (l - y - 4) →
  (∀ (S : Type) [CommRing S] (c : γ → S) T Θ (v : Φ → S), MemAevalEq I c →
      NSAlgAlgEq.IsUnitFieldAnd 𝓜 c T Θ v →
    𝒩.Pred4 𝓛 δ D W l' (c ∘ j) T v) →
  ∀ (p : ℕ) [Fact p.Prime], W < p → ∀ c, MemAevalEq I c →
      FieldAlgebraFbarWittPtStruct 𝓜 𝒩.classes p (2 ^ l + 1) c (20 * K * W)

def FintypeDecidableEqFintypeFintypeImpFin (a : ℕ) (G : ℕ → ℕ) : Prop :=
  ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' δ g D W l' : ℕ)
  (𝓛 : FintypeImpFin σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (Λ : ℝ),
  0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤ a ^ 3 → 𝓛.Pred13 g → card γ' ≤ g →
      (∀ k, AbcStatement2.ht (c' k) ≤ Λ) →
  (∀ i, (NSAlgOfSize.NSAndJumpOne.subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → 𝓛.Pred7 x V A → 𝓛.Pred14 x A
      ν Λ →
  (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) →
  (ExistsMvPolynomialNeZeroAnd (G g) (G g * (𝓛.height2 + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : NSEq.MvPolynomialFinPolynomial γ 𝓛.s Φ
      Unit)
      (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → ℚ) (j : 𝓛.γ → γ) (𝒩 : Struct22 σ s 𝓛.s r r' Φ ψ) (ϑ : ℚ) (v : Φ → ℚ), AndAnd (G g) 𝓜 I ∧
        𝒩.classes.Pred13 (G g) ∧
    MemAevalEq I c ∧ (∀ k, AbcStatement2.ht (c k) ≤ G g * (𝓛.height2 + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), MemAevalEq I c'' →
      NSAlgAlgEq.IsUnitFieldAnd 𝓜 c'' T Θ v' → 𝒩.Pred4 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    NSAlgAlgEq.IsUnitFieldAnd 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧
        (∀ f, AbcStatement2.ht (v f) ≤ G g * (𝓛.height2 + Λ + ∑ l, AbcStatement2.ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = eqGtDivEqGt ε x V A ν ∧
    ∀ κ : Struct7 σ s 𝓛.s r, κ.Regular (eqGtDivEqGt ε x V A ν) W → κ ∈ Set.range 𝒩.fn282

def FinImpZero2 : Prop := ∀ (s e m : ℕ) (J : ℝ) (t : Fin s → ℚ), 0 ≤ J →
  ExistsMvPolynomialNeZeroAnd e (J / ((m * (e + 1) ^ s : ℕ) + 1)) t → NSEq.ExistsMvPolynomialNeZeroAnd e m J t

def FieldAbsoluteImpFieldMatrix : Prop := FieldAbsoluteValueMatrix → FieldMatrixFinImpFin → FintypeDecidableEqFintypeImp
def FactPrimeImpFieldMatrix : Prop :=
  NSCommRingFin.FactPrimeField17 → FieldMatrixFinImpFin → FactPrimeField5 → FactPrimeField6 → FactPrimeField4 →
      FintypeDecidableEqFintypeImpMvPolynomial
def MvPolynomialImpAndPow : Prop := MvPolynomialLeImp → AndPowLe → ∀ a G G', NS393.Zero4.Pred28 a G G' →
    FieldNumberFieldFintype a G → FintypeDecidableEqFintypeFintypeImpFin a G'
def AndPowImpFintypeDecidable : Prop := AndPowLe → FintypeDecidableEqFintypeImp → FintypeDecidableEqFintypeImpMvPolynomial → ∀ a G G',
  NS393.Zero4.Pred28 a G G' → FintypeDecidableEqFintypeFintypeImpFin a G → FintypeMvPolynomialUnit5 a G → FintypeDecidableEqFintypeImpFinImp a G'
def AndPowImpFinImp : Prop := AndPowLe → FinImpZero2 → (∀ a, FintypeDecidableEqFintypeImpFinImp a (addPowAdd a)^[9 ^ 8]) → ZeroLtImpLePow

end ExplicitBounds2.NS393.NSAddLePow
