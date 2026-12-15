import Arithmetic.ExplicitBounds.NSAddCardAdd.PairFinImp
import Arithmetic.ExplicitBounds.MemAevalEq
import Arithmetic.FintypeCardLe
import Arithmetic.V.EffectiveForm.Count
import Arithmetic.V.EffectiveForm.Tangent
import Arithmetic.V.EffectiveForm.LiftPow

noncomputable section

namespace ExplicitBounds2.NSAddCardAdd

open _root_.AbcStatement2 _root_.NumberField Height MvPolynomial Module

def FintypeCardLe7 (G : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k →
      Arithmetic2.FieldCriterion d ι κ n s k (G k) (G k)

def AddCardAdd (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ Arithmetic2.V.EffectiveForm.Bounded2 g 𝓜.dl ∧
    Arithmetic2.V.EffectiveForm.NatDegreeLeAndBounded2Coeff g 𝓜.W ∧ (∀ f, Arithmetic2.V.EffectiveForm.NatDegreeLeAndBounded2Coeff g (𝓜.el f)) ∧
      ∀ β, Arithmetic2.V.EffectiveForm.Bounded2 g (𝓜.P β)

def _root_.Arithmetic2.V.EffectiveForm.FintypeMvPolynomialIdeal7 (G : ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ) (δ C : ℝ), 0 < s → CommRingImpFin 𝓜 I →
    ExistsCommRingImp 𝓜 I → AddCardAdd g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (d g' : ℕ) (r : ℝ), g + d ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → MemAevalEq I c → (∀ g, ht (c g) ≤ ρ * J) →
          ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) → field3 c t 𝓜.dl ≠ 0 →
          field8 c t ϑ 𝓜.W = 0 → (∀ f, field3 c t 𝓜.dl * v f =
              field8 c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤
              Arithmetic2.V.sumInfinitePlaceMult (fun β => (v (𝓜.field27 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            ExplicitBounds2.ExistsMvPolynomialNeZeroAnd e (r * J) t

structure FintypeFinsetImp (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] FintypeFinsetImp.fintype

def FintypeFinsetImp.CardLeAndBounded2And {σ : Type} (S : FintypeFinsetImp σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, Arithmetic2.V.EffectiveForm.Bounded2 g (S.H j)) ∧ ∀ i, Arithmetic2.V.EffectiveForm.Bounded2 g (S.R i)

def FintypeFinsetImp.NotMemAndNotMem {σ F : Type} [Fintype σ] [Field F] (S : FintypeFinsetImp σ) (c : S.γ → F)
    (t : σ → F) : Prop :=
  Arithmetic2.V.EffectiveForm.Not_memAevalEq S.U S.H c ∧
    Arithmetic2.V.EffectiveForm.Not_memAevalEq S.T
      (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (S.R i) : MvPolynomial σ F)) t

def FintypeFinsetImp.elimEqGtEqGt {σ F : Type} (S : FintypeFinsetImp σ) (c : S.γ → F) (t : σ → F) :
    S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def ExistsInfinitePlaceImp (g : ℕ) {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] (x : ι → F) (v : σ → ι → F) : Prop :=
  ∃ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
    (∀ w, Arithmetic2.V.EffectiveForm.eqGtDiv x v (a w) ≠ 0) ∧ (∀ w, Arithmetic2.V.EffectiveForm.eqGtDiv x v (b w) ≠ 0) ∧
      (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) <
        Arithmetic2.V.sumInfinitePlaceMult (Arithmetic2.V.EffectiveForm.eqGtDiv x v) (fun I s => x (I s)) a b

def FintypeDecidableEqFintype10 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : FintypeFinsetImp σ), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, Arithmetic2.V.EffectiveForm.Bounded2 g (ρ i)) → S.CardLeAndBounded2And g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' →
      1 ≤ g' * r → ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), Arithmetic2.V.EffectiveForm.Tangent ρ x v →
        S.NotMemAndNotMem c (x ∘ .inl) → ExistsInfinitePlaceImp g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
        (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Arithmetic2.V.EffectiveForm.Exceptional (G g) (x ∘ .inl) ∨
          Arithmetic2.V.EffectiveForm.Exceptional (G g) (S.elimEqGtEqGt c (x ∘ .inl)) ∨
          ExplicitBounds2.ExistsMvPolynomialNeZeroAnd (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def _root_.Arithmetic2.V.EffectiveForm.FintypeFieldNumberField (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : FintypeFinsetImp σ) (c : S.γ → F)
    (t : σ → F), Fintype.card σ ≤ g → S.CardLeAndBounded2And g → S.NotMemAndNotMem c t →
    (Arithmetic2.V.EffectiveForm.Exceptional g (S.elimEqGtEqGt c t) → ∃ (S' : FintypeFinsetImp σ) (c' : S'.γ → F),
      S'.CardLeAndBounded2And (G g) ∧ S'.NotMemAndNotMem c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
        (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
    ∀ r : ℝ, (ExplicitBounds2.ExistsMvPolynomialNeZeroAnd g r fun i : S.T => t i) → ∃ (S' : FintypeFinsetImp σ) (c' : S'.γ → F),
      S'.CardLeAndBounded2And (G g) ∧ S'.NotMemAndNotMem c' t ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧
        S'.T.card < S.T.card

def FintypeDecidableEqFintype7 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Arithmetic2.V.EffectiveForm.Bounded2 g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
      Arithmetic2.V.EffectiveForm.Tangent ρ x v → ExistsInfinitePlaceImp g x v →
      G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
      Arithmetic2.V.EffectiveForm.Exceptional (G g) (x ∘ .inl)

def _root_.Arithmetic2.V.EffectiveForm.FieldNumberFieldFintypeImpQuotOfSize (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (w : ι → F) (x : F),
    Arithmetic2.V.EffectiveForm.QuotOfSize g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

def FintypeDecidableEqFintypeDecidableEqField (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Arithmetic2.V.EffectiveForm.Bounded2 g (ρ i)) → Arithmetic2.V.EffectiveForm.Tangent ρ x v →
    (∀ v', Arithmetic2.V.EffectiveForm.Tangent ρ x v' → v' = v) ∧ (∀ s l, Arithmetic2.V.EffectiveForm.QuotOfSize (G g) x (v s l)) ∧
      ∀ I, Arithmetic2.V.EffectiveForm.QuotOfSize (G g) x (Arithmetic2.V.EffectiveForm.eqGtDiv x v I)

def _root_.Arithmetic2.V.EffectiveForm.addDefImp (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

def _root_.Arithmetic2.V.EffectiveForm.FintypeFintypeAddDefAnd (G : ℕ → ℕ) : Prop :=
  FintypeFintypeImp G (Arithmetic2.V.EffectiveForm.addDefImp G) ∧ NSExistsComputableAnd.FintypeDecidableEqFintype2 G (Arithmetic2.V.EffectiveForm.addDefImp G) ∧
    LeImpField15 G (Arithmetic2.V.EffectiveForm.addDefImp G) ∧
    LeImpFinAddOne G G ∧ MvPolynomialOptionFin G (Arithmetic2.V.EffectiveForm.addDefImp G) ∧
      PairFinImp4 G (Arithmetic2.V.EffectiveForm.addDefImp G)

def addPowAddSumMem (B f3 : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (f3 j) + 1) * (f3 j + 1)

def jumpPowAddPow (B f3 : ℕ → ℕ) : ℕ → ℕ := Arithmetic2.V.EffectiveForm.jump^[7] (addPowAddSumMem B f3)

def ImpFintypeCardImpPowLeImp : Prop :=
  ∀ B f3 : ℕ → ℕ, Arithmetic2.FintypeCardLe2 B → Arithmetic2.PowLeAnd f3 →
    Arithmetic2.V.EffectiveForm.And3 (addPowAddSumMem B f3) ∧ FintypeCardLe7 (addPowAddSumMem B f3)

def LiftImpFintypeField : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.Lift G G' → Arithmetic2.V.EffectiveForm.FintypeFieldNumberField G'

def AndJumpImpStruct : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.AndJumpPow 3 G G' → Arithmetic2.V.EffectiveForm.Pred13.Struct52 G'

def AndJumpImpFintypeCard : Prop := ∀ G G', Arithmetic2.V.EffectiveForm.AndJumpPow 3 G G' → FintypeCardLe7 G →
    Arithmetic2.V.EffectiveForm.FintypeMvPolynomialIdeal7 G'

def AndJumpOneImp3 : Prop :=
  ∀ G G', Arithmetic2.V.EffectiveForm.AndJumpPow 1 G G' → Arithmetic2.V.EffectiveForm.Le2 G Arithmetic2.V.EffectiveForm.Pred13.Struct52 →
    Arithmetic2.V.EffectiveForm.Le2 G Arithmetic2.V.EffectiveForm.FintypeMvPolynomialIdeal7 → FintypeDecidableEqFintype10 G'

def AndJumpImpFintypeField : Prop :=
  ∀ G G', Arithmetic2.V.EffectiveForm.AndJumpPow 2 G G' → Arithmetic2.V.EffectiveForm.FintypeFieldNumberField G → FintypeDecidableEqFintype10 G → FintypeDecidableEqFintype7 G'

def AndJumpOneImpStructImp : Prop :=
  ∀ G G', Arithmetic2.V.EffectiveForm.AndJumpPow 1 G G' → Arithmetic2.V.EffectiveForm.Le2 G Arithmetic2.V.EffectiveForm.Pred13.Struct52 →
    Arithmetic2.V.EffectiveForm.Le2 G FintypeDecidableEqFintype7 → Arithmetic2.V.EffectiveForm.FintypeFintypeAddDefAnd G'

def ImpComputableImpComputable : Prop :=
  Arithmetic2.V.EffectiveForm.ImpComputableImpComputableJump → ∀ B f3 : ℕ → ℕ, Computable B → Computable f3 →
    Arithmetic2.V.EffectiveForm.FintypeFintypeAddDefAnd (jumpPowAddPow B f3) →
      Computable (jumpPowAddPow B f3) ∧ NSExistsComputableAnd.ExistsComputableAnd

section Zero4

variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem ExistsImpMonotone.at {i : ℕ} (h : Arithmetic2.V.EffectiveForm.Le2 G^[99 ^ i] P) (hG : Arithmetic2.V.EffectiveForm.And3 G) (j : ℕ)
    (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.le268 hij)

theorem ExistsImpMonotone.next {i : ℕ} (h : Arithmetic2.V.EffectiveForm.Le2 G^[99 ^ i] P) (hG : Arithmetic2.V.EffectiveForm.And3 G)
    (hi : i ≤ 99 := by norm_num) : Arithmetic2.V.EffectiveForm.Le2 (Arithmetic2.V.EffectiveForm.jump G)^[99 ^ 0] P :=
  fun _ h' => h _ fun b => (hG.pow_le_jump3 hi b).trans (h' b)

theorem NS337.pow_add_one (hG : Arithmetic2.V.EffectiveForm.And3 G) (i : ℕ)
    (h : ∀ G', Arithmetic2.V.EffectiveForm.Lift G^[99 ^ i] G' → P G') : Arithmetic2.V.EffectiveForm.Le2 G^[99 ^ (i + 1)] P :=
  fun _ h' => h _ (hG.lift_pow i h')

theorem NS337.jump_pow_zero (hG : Arithmetic2.V.EffectiveForm.And3 G)
    (h : ∀ G', Arithmetic2.V.EffectiveForm.AndJumpPow 1 G^[99 ^ 0] G' → P G') :
    Arithmetic2.V.EffectiveForm.Le2 (Arithmetic2.V.EffectiveForm.jump G)^[99 ^ 0] P :=
  fun _ h' => h _ ⟨hG, h'⟩

end Zero4

end ExplicitBounds2.NSAddCardAdd
