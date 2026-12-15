import Arithmetic.ExplicitBounds.FinFintypeSub.SizeDegreeSubst

noncomputable section
namespace ExplicitBounds2.NS393.FinFintypeSub
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm NS393.Zero4 NS393.NSAddLePow
open Fintype (card)

def mulAddOne6 (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (mulAddOne3 N s' W + 1)

def mulAddMul3 (N g W D l' : ℕ) : ℕ :=
  100 * (addMulAdd4 N W D l' + addOneMulAddDef N g + 3) * (N + 1) ^ 2 * (addOneMulAddDef N g + g + 2)

def absEqZero {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : FintypeImpFin σ r) (ε : Fin s ≃ σ)
    (W D l' : ℕ)
    (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set ℚ :=
  let z := eqGtDivEqGt ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = eq22 z k) ∨ y = aeval x (eqGt
      fun i => NSAlgOfSize.NSAndJumpOne.subst 𝓛.c (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else field3 𝓛.c (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : Struct7 σ s 𝓛.s r, κ.Regular z W ∧ (y = κ.eqEq16 z ∨ (∃ i, y = κ.leadDefEq z i) ∨
      y = (κ.mul2 z D W l').1 / (κ.mul2 z D W l').2.1 ∨ ∃ i, y =
          (κ.fn22 z i).1 / (κ.fn22 z i).2.1))}

def absInlEqGtRename {σ : Type} {r : ℕ} (𝓛 : FintypeImpFin σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)

def ImpFintypeDecidableEqFintypeFintypeImp : Prop := MvPolynomialLeImp → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ']
    (s r r' g D W l' : ℕ)
  (𝓛 : FintypeImpFin σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.Pred13 g → 𝓛.Pred7 x V A → r' ≤ card σ →
  (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) →
  let P := absEqZero 𝓛 ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ mulAddOne6 (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, QuotOfSize (mulAddMul3 (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y

def FintypeDecidableEqFintypeImpImpFin : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : FintypeImpFin σ r)
    (c' : γ' → ℚ)
  (x : σ ⊕ Fin r → ℚ) V A, 𝓛.Pred13 g → 𝓛.Pred7 x V A → (∀ i, Bounded2 g (absInlEqGtRename 𝓛 γ' i)) ∧
    Not_memAevalEq (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => NSAlgOfSize.NSAndJumpOne.subst (Sum.elim 𝓛.c c') (absInlEqGtRename 𝓛 γ' i)) x

def FintypeDecidableEqFintypeFintypeImpStruct : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : FintypeImpFin σ r) (𝒩 : Struct22 σ s 𝓛.s r r' Φ ψ) (𝓜 : NSEq.MvPolynomialFinPolynomial γ
      𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → ℚ) (f3 : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ)
  (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), CommRingImpFin 𝓜 I → q ∘ co = x →
  SizeDegreeSubst 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f) ∧ field3 (Sum.elim 𝓛.c c') x (den f) ≠ 0 ∧
    field3 (Sum.elim 𝓛.c c') x (den f) * q (sym f) = field3 (Sum.elim 𝓛.c c') x (num
        f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), MemAevalEq I
      c →
    NSAlgAlgEq.IsUnitFieldAnd 𝓜 c T Θ v → (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (field3 (c ∘ f3) (v ∘ co) (den f)) ∧
      v (sym f) * field3 (c ∘ f3) (v ∘ co) (den f) = field3 (c ∘ f3) (v ∘ co) (num
          f)) →
    (∀ h, Bounded2 (2 * (mulAddMulAddFinFintype (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      field3 (Sum.elim 𝓛.c c') x h = 0 → field3 (c ∘ f3) (v ∘ co) h = 0) →
    𝒩.Pred4 𝓛 δ D W l' (c ∘ f3 ∘ Sum.inl) T v

def FintypeDecidableImpImpFintypeImp : Prop := FintypeDecidableEqFintypeImp2 → ImpFintypeFieldImpMvPolynomial → FintypeDecidableEqStruct → MvPolynomialImpFintype →
  FintypeDecidableEqStructAbsFinite → ImpFintypeDecidableEqFintypeFintypeImp
def MvPolynomialImpImpFintypeImpImpFintype : Prop := MvPolynomialLeImp → ImpFintypeField → ImpFintypeDecidableEqCommRingFintypeImp → ImpFintypeDecidableEq2 → ImpFintypeDecidableImp →
  FintypeDecidableEqStruct → FintypeDecidableEqFintypeFintypeImpStruct

end ExplicitBounds2.NS393.FinFintypeSub
