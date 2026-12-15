import Arithmetic.ExplicitBounds.FinFintypeSub.MvPolynomialImpImpFintypeImpImpFintype

section

noncomputable section
namespace ExplicitBounds2.NS393.FinFintypeSub
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm NS393.Zero4 NS393.NSAddLePow
open Fintype (card)

namespace MvPolynomialImpImpFintypeImpImpFintype

private theorem field_eq_aeval_elim {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : field3 c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl

private def elimEqGtInlElim {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)

private theorem mvPolynomial_elim_comp_elim (hB : MvPolynomialLeImp) (hIQ : ImpFintypeField) {κ γ' ι Ψ Φ S : Type}
    [Fintype Ψ]
    [CommRing S] (F e : ℕ) (f3 : κ → ℚ) (c' : γ' → ℚ) (x : ι → ℚ) (cS : κ ⊕ γ' → S) (q : Φ → ℚ)
        (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (h6 : q ∘ co = x)
    (hsym : ∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f) ∧ field3 (Sum.elim f3 c') x (den f) ≠
        0 ∧
      field3 (Sum.elim f3 c') x (den f) * q (sym f) = field3 (Sum.elim f3 c') x (num
          f))
    (hunit : ∀ f, IsUnit (field3 cS (v ∘ co) (den f)) ∧
      v (sym f) * field3 cS (v ∘ co) (den f) = field3 cS (v ∘ co) (num f))
    (h8 : ∀ h, Bounded2 (2 * (F + 1) * (card Ψ * e + 1)) h → field3 (Sum.elim f3 c') x h =
        0 →
      field3 cS (v ∘ co) h = 0) :
    MvPolynomialBounded2Imp F (Sum.elim f3 (q ∘ Sum.elim co sym))
        (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB F e ((κ ⊕ γ') ⊕ ι) Ψ ℚ S (Sum.elim (Sum.elim f3 c') x)
      (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← field_eq_aeval_elim, ← field_eq_aeval_elim]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← field_eq_aeval_elim, ← field_eq_aeval_elim, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← field_eq_aeval_elim] at h0 ⊢
      exact h8 h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim f3 c') x) (q ∘ sym) ∘ elimEqGtInlElim =
      Sum.elim f3 (q ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f
    · rfl
    · exact (congrFun h6 l).symm
    · rfl
  have hw : Sum.elim (Sum.elim cS (v ∘ co)) (v ∘ sym) ∘ elimEqGtInlElim =
      Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f <;> rfl
  intro h hb h0
  have hb' : Bounded2 F (rename (elimEqGtInlElim (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) F F h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this

private theorem elim_zero_eq (hB : MvPolynomialLeImp) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ]
    [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : FintypeImpFin σ r} {𝒩 : Struct22 σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → ℚ}
    {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
    {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ}
    {q : Φ → ℚ} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (h9 : SizeDegreeSubst 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (h6 : q ∘ co = x)
    (h8 : MvPolynomialBounded2Imp (mulAddMulAddFinFintype (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let F := mulAddMulAddFinFintype (card σ + r) g W D l'
  have hF : 2 ≤ F := by simp only [F, mulAddMulAddFinFintype]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → Bounded2 a P →
      Bounded2 b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), Bounded2 1 (X i : MvPolynomial _ ℤ) :=
      (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg ImpFinImpFinImp.x h9.names) l
  have h10 : q (co l) = x l := congrFun h6 l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim 𝓛.c (q ∘ Sum.elim co sym))
        (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact h10.trans hx.symm
    have := h8 _ (mono _ 1 F (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := h9.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : Bounded2 F P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : Bounded2 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have b1 : Bounded2 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 F hF b1
    have h0 : aeval (Sum.elim 𝓛.c (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans h10.symm)
    have := h8 P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this

end MvPolynomialImpImpFintypeImpImpFintype

open MvPolynomialImpImpFintypeImpImpFintype in
theorem mvPolynomial10 : MvPolynomialImpImpFintypeImpImpFintype := by
  intro hB hIQ hE hC x2 hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 𝒩 𝓜 I c' x3 x V A ν q num den
      co sym hM
    h6 h9 hsym S _ c T Θ v hI hP hT hunit h8
  have x4 := mvPolynomial_elim_comp_elim hB hIQ (mulAddMulAddFinFintype (card σ + r) g W D l') e 𝓛.c c' x
      (c ∘ x3) q v co sym num den
    h6 hsym hunit h8
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (elim_zero_eq hB h9 h6 x4 (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ x3 ∘ Sum.inl) T v h9 x4 hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ x3 ∘ Sum.inl) v h9 x4 hu,
    x2 hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ x3 ∘ Sum.inl) v h9 x4 hu⟩

end ExplicitBounds2.NS393.FinFintypeSub
