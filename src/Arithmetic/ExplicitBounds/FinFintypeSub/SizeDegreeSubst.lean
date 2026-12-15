import Arithmetic.ExplicitBounds.FinFintypeSub.FintypeDecidableEqStruct

section

noncomputable section
namespace ExplicitBounds2.NS393.FinFintypeSub
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm NS393.Zero4 NS393.NSAddLePow
open Fintype (card)

structure SizeDegreeSubst {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : FintypeImpFin σ r)
    (𝒩 : Struct22 σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ)
    (nm : Ξ → Φ) : Prop where
  size : 𝓛.Pred13 g
  degree : ∀ i, (NSAlgOfSize.NSAndJumpOne.subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : 𝓛.Pred7 x V A
  normal : ∀ b, 𝓛.SumFieldPderiv x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = eqGtDivEqGt 𝒩.ε x V A ν
  named : ∀ k φ, eq22 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (eqGt fun i => NSAlgOfSize.NSAndJumpOne.subst 𝓛.c (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j =>
    if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0) else field3 𝓛.c (x ∘ .inl)
    (pderiv (.inr j) (𝓛.R i))).det
  span : ∃ p, q (nm p) = (Matrix.of fun i j => Sum.elim ((eqGtDivEqGt 𝒩.ε x V A ν).A (.inl i))
    ((eqGtDivEqGt 𝒩.ε x V A ν).ν (.inl i)) (𝒩.span j)).det
  field151 : ∀ f, (𝒩.fn282 f).Eq14 W
  existsEqEqEq : ∀ f, (∃ p, q (nm p) = (𝒩.fn282 f).eqEq16 (eqGtDivEqGt 𝒩.ε x V A ν)) ∧
    ∀ i, ∃ p, q (nm p) = (𝒩.fn282 f).leadDefEq (eqGtDivEqGt 𝒩.ε x V A ν) i
  classes : ∀ f, (𝒩.classes.β f).1 ∈ Set.range nm ∧ ∀ i μ, 𝒩.classes.z f i = some μ →
      μ.1 ∈ Set.range nm
  elimOneRealSome : ∀ f, ElimOneEq q (𝒩.fn282 f).real (some (𝒩.classes.β f))
      ((𝒩.fn282 f).mul2 (eqGtDivEqGt 𝒩.ε x V A ν) D W l') ∧
    ∀ i, ElimOneEq q (𝒩.fn282 f).real (𝒩.classes.z f i)
        ((𝒩.fn282 f).fn22 (eqGtDivEqGt 𝒩.ε x V A ν) i)

def ImpFintypeDecidableEqCommRingFintypeImp : Prop := MvPolynomialLeImp →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : FintypeImpFin σ r) (𝒩 : Struct22 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
  (v : Φ → S),
  SizeDegreeSubst 𝓛 𝒩 δ g W D l' x V A ν q nm →
  MvPolynomialBounded2Imp (mulAddMulAddFinFintype (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, field3 c z.x (𝓛.ρ i) = 0 ∧ (NSAlgOfSize.NSAndJumpOne.subst c (𝓛.ρ i)).totalDegree ≤
        2 ^ δ) ∧
    IsUnit (eval z.x (eqGt fun i => NSAlgOfSize.NSAndJumpOne.subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, field3 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else field3 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det

def ImpFintypeDecidableEq2 : Prop := MvPolynomialLeImp → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : FintypeImpFin σ r) (𝒩 : Struct22 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  SizeDegreeSubst 𝓛 𝒩 δ g W D l' x V A ν q nm →
  MvPolynomialBounded2Imp (mulAddMulAddFinFintype (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      field3 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
    (∀ a, tangent (z.V · a)) ∧ (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧
      (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l,
          field3 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a)
              = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def ImpFintypeDecidableImp : Prop := MvPolynomialLeImp → FintypeDecidableEqStruct →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : FintypeImpFin σ r) (𝒩 : Struct22 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  SizeDegreeSubst 𝓛 𝒩 δ g W D l' x V A ν q nm →
  MvPolynomialBounded2Imp (mulAddMulAddFinFintype (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.fn282 f).Regular z W ∧ ElimOneEq v (𝒩.fn282 f).real (some (𝒩.classes.β f))
    ((𝒩.fn282 f).mul2 z D W l') ∧ ∀ i, ElimOneEq v (𝒩.fn282 f).real (𝒩.classes.z f i)
        ((𝒩.fn282 f).fn22 z i)

end ExplicitBounds2.NS393.FinFintypeSub
