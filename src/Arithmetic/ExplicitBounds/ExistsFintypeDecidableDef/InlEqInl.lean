import Arithmetic.ExplicitBounds.SumInfinitePlaceMult
import Arithmetic.NSExistsComputableAnd.ExistsFintypeDecidableDef

noncomputable section
namespace ExplicitBounds2.ExistsFintypeDecidableDef
open AbcStatement2 NumberField Height MvPolynomial Module

structure System : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [arg22 : Fintype σ]
  [arg36 : DecidableEq σ]
  [arg24 : Fintype ν]
  [arg67 : DecidableEq ν]
  [arg39 : Fintype B]
  [arg63 : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

attribute [instance] System.arg22 System.arg36 System.arg24 System.arg67 System.arg39
    System.arg63

namespace System
variable (S : System)

def AevalEqZero {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) : Prop :=
  (∀ i, aeval x (S.ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧
    ∀ s i, ∑ l, v s l * aeval x (pderiv l (S.ρ i)) = 0

def eqGtOneDetDef {F : Type} [Field F] (v : S.σ → S.σ ⊕ S.ν → F) :
    {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} → F :=
  fun I => (Matrix.of fun s t => v s (I.1 t)).det

def threshold {F : Type} [Field F] [NumberField F] (ε : ℝ) (C : ℕ → ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, NSExistsComputableAnd.logHeightDivEq S.β x (S.β (.inl s)) + ε * ∑ b, NSExistsComputableAnd.logHeightDivEq S.β x b +
    C (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def Exceptional {F : Type} [Field F] (e : ℕ) (x : S.σ ⊕ S.ν → F) : Prop :=
  ∃ H : MvPolynomial S.σ ℤ, H ≠ 0 ∧ NSExistsComputableAnd.Pred11 (S.β ∘ Sum.inl) e H ∧ aeval (x ∘ Sum.inl) H = 0

def Pred66 (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.AevalEqZero x v → S.Exceptional e x ∨ logHeight (S.eqGtOneDetDef v) ≤ S.threshold ε C x

def InlEqInl (lead : S.B → S.σ) : Prop := ∀ s, S.β (.inl (lead (S.β (.inl s)))) = S.β (.inl s)

def InlNeZero {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) : Prop :=
  (∀ s, x (.inl s) ≠ 0) ∧ ∀ s, x (.inl (lead (S.β (.inl s)))) = 1

def FieldNumberFieldImp (lead : S.B → S.σ) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.AevalEqZero x v → S.InlNeZero lead x →
      S.Exceptional e x ∨ logHeight (S.eqGtOneDetDef v) ≤ S.threshold ε C x

abbrev Pred9 (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}

abbrev Frame : Type := (S.B → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) × (S.σ → Fin 3)

def oneDivOne {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (k : S.Frame)
    (t : S.Pred9 lead) : F :=
  x (k.2.1 t) / x (k.1 (S.β (.inl t))) + ((k.2.2 t : ℕ) : F)

def predEqGt {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) (k : S.Frame) : F :=
  (Matrix.of fun s t : S.Pred9 lead =>
    (v s.1 (k.2.1 t) * x (k.1 (S.β (.inl t.1))) - x (k.2.1 t) * v s.1 (k.1 (S.β (.inl t.1)))) /
      x (k.1 (S.β (.inl t.1))) ^ 2 / S.oneDivOne lead x k t).det

structure Struct30 (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  inlLeadInl : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  eqOneOr : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.Pred9 lead
  dual : ∀ j s, P.field2 j (X (.inl s)) = if (free j).1 = s then 1 else 0

def Struct30.eq3 {S : System} {lead : S.B → S.σ} (M : S.Struct30 lead) (l : S.σ ⊕ S.ν) :
    Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩

def ExistsFinImpStructFin (lead : S.B → S.σ) : Prop :=
  ∃ (k : ℕ) (M : Fin k → S.Struct30 lead), ∀ G : (j : Fin k) → Finset (M j).P.K,
    ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ), H ≠ 0 ∧ NSExistsComputableAnd.Pred11 (S.β ∘ Sum.inl) e H ∧
      ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
        S.AevalEqZero x v → S.InlNeZero lead x → aeval (x ∘ Sum.inl) H ≠ 0 →
        ∃ (j : Fin k) (z : Arithmetic2.V.Def (M j).P.K F), (∀ g ∈ G j, g ∈ z.A) ∧
          (∀ q : ℚ, (q : (M j).P.K) ∈ z.A) ∧ ∀ l, ∃ h : (M j).X l ∈ z.A, z.φ ⟨_, h⟩ = x l

end System

open ExplicitBounds2.ExistsFintypeDecidableDef.System

def SystemGtZero : Prop :=
  (∀ S : System, ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ), S.Pred66 ε e C) → NSExistsComputableAnd.ExistsFintypeDecidableDef

def SystemZeroLt : Prop := ∀ (S : System) (ε : ℝ), 0 < ε →
  (∀ lead, S.InlEqInl lead → ∃ (e : ℕ) (C : ℕ → ℝ), S.FieldNumberFieldImp lead ε e C) →
    ∃ (e : ℕ) (C : ℕ → ℝ), S.Pred66 ε e C

def _root_.Arithmetic2.V.ExistsFintypeDecidableDef.SystemFieldImp : Prop := ∀ (S : System) (F : Type) [Field F]
    (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F),
  S.AevalEqZero x v → ∀ l, (∀ s, S.β (.inl s) ≠ S.β l) → x l = 0

def Imp9 : Prop := ∀ (S : System) (lead : S.B → S.σ), S.InlEqInl lead →
  ∃ (k : ℕ) (M : Fin k → S.Struct30 lead), ∀ (F : Type) [Field F] [NumberField F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.AevalEqZero x v → S.InlNeZero lead x →
    ∃ (j : Fin k) (φ : Algebra.adjoin ℚ (Set.range (M j).X) →ₐ[ℚ] F),
      ∀ l, φ ((M j).eq3 l) = x l

def SystemLeadImp2 : Prop := ∀ (S : System) (lead : S.B → S.σ), S.InlEqInl lead →
  ∀ (M : S.Struct30 lead) (G : Finset M.P.K),
    ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ), H ≠ 0 ∧ NSExistsComputableAnd.Pred11 (S.β ∘ Sum.inl) e H ∧
      ∀ (F : Type) [Field F] [NumberField F] (φ : Algebra.adjoin ℚ (Set.range M.X) →ₐ[ℚ] F),
        aeval (fun s => φ (M.eq3 (.inl s))) H ≠ 0 →
          ∃ z : Arithmetic2.V.Def M.P.K F, (∀ g ∈ G, g ∈ z.A) ∧
          (∀ q : ℚ, (q : M.P.K) ∈ z.A) ∧ ∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = φ (M.eq3 l)

def ImpSystemLeadImp : Prop := Imp9 → SystemLeadImp2 →
  ∀ (S : System) (lead : S.B → S.σ), S.InlEqInl lead → S.ExistsFinImpStructFin lead

def SystemLeadImp : Prop := ∀ (S : System) (lead : S.B → S.σ), S.InlEqInl lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.AevalEqZero x v → S.InlNeZero lead x →
    ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.predEqGt lead x v (a w) ≠ 0 ∧ ∀ t, S.oneDivOne lead x (a w) t ≠ 0) ∧
      (∀ w, S.predEqGt lead x v (b w) ≠ 0 ∧ ∀ t, S.oneDivOne lead x (b w) t ≠ 0) ∧
      logHeight (S.eqGtOneDetDef v) ≤
        Arithmetic2.V.sumInfinitePlaceMult (S.predEqGt lead x v) (S.oneDivOne lead x) a b +
        ∑ s, NSExistsComputableAnd.logHeightDivEq S.β x (S.β (.inl s)) + c * finrank ℚ F

def FintypeDecidableEqField : Prop := ∀ (ι B F : Type) [Fintype ι] [Fintype B] [DecidableEq B] [Field F]
    [NumberField F] (β : ι → B) (x : ι → F) (m : ℕ) (y : Fin (m + 1) → F),
  y 0 = 1 → (∀ j, y j = 1 ∨ ∃ l, y j = x l) → (∀ l, x l ≠ 0 → ∃ l', β l' = β l ∧ x l' = 1) →
    logHeight y ≤ ∑ b, NSExistsComputableAnd.logHeightDivEq β x b

end ExplicitBounds2.ExistsFintypeDecidableDef
