import Arithmetic.ExplicitBounds.NSFieldAlgebraMv.AevalElimEqRenameElim
import Arithmetic.ExplicitBounds.NSAlgOfSize.NatDegreeOptionEquivLeft

section

noncomputable section
namespace ExplicitBounds2.NS393.NSFieldAlgebraMv
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm NS393.Zero4
open Fintype (card)

open NSAevalElimEq in
theorem fieldChar4 : FieldCharImpCommRing := by
  intro _ cover a G hG inverse g s F K γ ι Ψ _ _ _ _ _ _ _ c e x θ W B A num den hs hcard _ hW hB hA
      x2 hind hx0
    hnd x3 x4 h6 hBA
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set c' : γ → K := algebraMap F K ∘ c with hc'
  set t : Fin s → K := x ∘ e with ht
  set ϑ : K := field3 c' x θ with x5
  let ev : MvPolynomial (Option (γ ⊕ Fin s)) ℤ →ₐ[ℤ] K := aeval fun o => o.elim ϑ (Sum.elim c' t)
  have hsg : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨k, x6, x7, x8⟩ : ∃ k : ℤ, (k : K) ≠ 0 ∧ ϑ + k ≠ 0 ∧ k.natAbs ≤ 2 := by
    by_cases h : ϑ + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => one_ne_zero (α := K) ?_, by norm_num⟩
      push_cast at h2
      linear_combination h2 - h
    · exact ⟨1, by norm_num, by simpa using h, by norm_num⟩
  have hW' := field_derivative_ne_zero c' t ϑ x2 x3 x4
  let N₁ := 10 * (g + 1) ^ 2
  let ExistsMemAnd : K → Prop := fun y => ∃ b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ, Bounded2 N₁ b₁ ∧
    Bounded2 N₁ b₂ ∧ ev b₂ ≠ 0 ∧ ev b₂ * y = ev b₁
  have h8 : ∀ N, Bounded2 N (1 : MvPolynomial (Option (γ ⊕ Fin s)) ℤ) := fun N => by
    simpa using NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mvPolynomial2 (σ := Option (γ ⊕ Fin s)) (g := N) (m := 1)
        (by simpa using Nat.one_le_two_pow)
  have hconst : ∀ p, Bounded2 N₁ p → ExistsMemAnd (ev p) := fun p hp => ⟨p, 1, hp, h8 N₁, by simp, by simp⟩
  have hβ : ev ((optionEquivLeft ℤ _).symm B ^ g) = field8 c' t ϑ B ^ g := by
    rw [map_pow]
    exact congrArg (· ^ g) (aeval_eq_gt_elim_optionEquivLeft_symm_eq c' t ϑ B)
  have b1 : Bounded2 N₁ ((optionEquivLeft ℤ _).symm B ^ g) :=
    NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mul_pow (bounded2_mul_add_one_optionEquivLeft_symm hB) g)
  have h9 : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 g Q → ∃ b, Bounded2 N₁ b ∧
      ev b = ev ((optionEquivLeft ℤ _).symm B ^ g) * field3 c' x Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := bounded2_mul_add_one_pow_aeval_elimOption c' x t ϑ hB hA hBA hQ
    exact ⟨_, h1, h2.trans (by rw [hβ])⟩
  have h10 : ev ((optionEquivLeft ℤ _).symm B ^ g) ≠ 0 := by rw [hβ]; exact pow_ne_zero _ h6
  have h11 : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 g Q → ExistsMemAnd (field3 c' x Q) :=
      fun Q hQ => by
    obtain ⟨b, hb, hbe⟩ := h9 Q hQ
    exact ⟨b, _, hb, b1, h10, hbe.symm⟩
  have hinv : ∀ y, ExistsMemAnd y → y ≠ 0 → ExistsMemAnd y⁻¹ := fun y ⟨b₁, b₂, h₁, h₂, h0, hy⟩ hy0 =>
    ⟨b₂, b₁, h₂, h₁, by rw [← hy]; exact mul_ne_zero h0 hy0, by
        rw [← hy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩
  let p3 : MvPolynomial (γ ⊕ ι) ℤ := ∏ i, X (Sum.inr (e i))
  have h14 : field3 c' x p3 = ∏ i, t i := by simp [p3, field3]; rfl
  let F₁ : Finset K := (Finset.univ.image x ∪ Finset.univ.image
    (fun f => field3 c' x (num f) / field3 c' x (den f)) ∪ Finset.univ.image
        fun f =>
        field3 c' x (den f)) ∪ {∏ i, t i, ϑ + k, (k : K), field8 c' t ϑ
            (Polynomial.derivative W)}
  have hF₁ : ∀ y ∈ F₁, y ≠ 0 ∧ ExistsMemAnd y := by
    intro y hy
    simp only [F₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with ((⟨l, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩) | rfl | rfl | rfl | rfl
    · refine ⟨hx0 l, (optionEquivLeft ℤ _).symm (A l), (optionEquivLeft ℤ _).symm B,
        NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (bounded2_mul_add_one_optionEquivLeft_symm (hA l)),
        NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (bounded2_mul_add_one_optionEquivLeft_symm hB), ?_, ?_⟩
      · exact (aeval_eq_gt_elim_optionEquivLeft_symm_eq c' t ϑ B).trans_ne h6
      · exact (congrArg (· * x l) (aeval_eq_gt_elim_optionEquivLeft_symm_eq c' t ϑ B)).trans
          ((hBA l).trans (aeval_eq_gt_elim_optionEquivLeft_symm_eq c' t ϑ (A l)).symm)
    · obtain ⟨hn, hd, x9, h15⟩ := hnd f
      obtain ⟨b₁, hb₁, he₁⟩ := h9 _ hn
      obtain ⟨b₂, hb₂, he₂⟩ := h9 _ hd
      refine ⟨div_ne_zero x9 h15, b₁, b₂, hb₁, hb₂, by rw [he₂]; exact mul_ne_zero h10 h15, ?_⟩
      rw [he₁, he₂]
      field_simp
    · exact ⟨(hnd f).2.2.2, h11 _ (hnd f).2.1⟩
    · refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => hx0 _, ?_⟩
      rw [← h14]
      exact h11 p3 (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (by simp; omega)
          (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mem_prod_mem Finset.univ _
              fun i _ => NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _))
    · refine ⟨x7, ?_⟩
      have := hconst (X none + C k) (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_one_add2 (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial none)
            (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mvPolynomial2 (by simpa using x8))))
      simpa [ev] using this
    · refine ⟨x6, ?_⟩
      have := hconst (C k) (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mvPolynomial2 (g := 1) (by simpa using x8)))
      simpa [ev] using this
    · refine ⟨hW', ?_⟩
      have := hconst _ (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (bounded2_mul_add_one_optionEquivLeft_symm (natDegree_mul_derivative hW)))
      rwa [aeval_eq_gt_elim_optionEquivLeft_symm_eq] at this
  let F₀ : Finset K := F₁ ∪ F₁.image (·⁻¹)
  have hF₀ : ∀ y ∈ F₀, y ≠ 0 ∧ y⁻¹ ∈ F₀ ∧ ExistsMemAnd y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨(hF₁ y h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), (hF₁ y h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact ⟨inv_ne_zero (hF₁ z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz,
        hinv z (hF₁ z hz).2 (hF₁ z hz).1⟩
  have h16 : ∀ y ∈ F₁, y ∈ F₀ := fun y hy => Finset.mem_union_left _ hy
  have h17 : F₀.card ≤ 4 * g + 8 := by
    have h₁ : F₁.card ≤ card ι + card Ψ + card Ψ + 4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_four))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_) <;> exact Finset.card_image_le.trans (by simp)
    have h₀ : F₀.card ≤ F₁.card + F₁.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega
  let N₂ := 2 * G N₁ + 1 + N₁
  have n2 : NatDegreeLeAndBounded2Coeff N₁ W := ⟨hW.1.trans (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith),
    fun j => NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (hW.2 j)⟩
  have hrep : ∀ y : {y // y ∈ F₀}, ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ)
      (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), Bounded2 N₂ D ∧ Bounded2 N₂ P ∧ field3 c' t D
          ≠ 0 ∧
          field3 c' t D * y.1 = ev P := by
    intro y
    obtain ⟨b₁, b₂, h₁, h₂, h0, hy⟩ := (hF₀ y.1 y.2).2.2
    obtain ⟨D, P, hD, hP, hD0, h18⟩ := NSAevalElimEq.mul27 inverse c' t ϑ x2 n2
        x3 x4 h₁
        h₂ h0 hy
    exact ⟨D, P, NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (by omega) hD, hP, hD0, h18⟩
  choose D P hD hP hD0 h18 using hrep
  let dl : MvPolynomial (γ ⊕ Fin s) ℤ := ∏ f, D f
  have h19 : field3 c' t dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hD0 f
  let F : Finset K := F₀ ∪ {field3 c' t dl, (field3 c' t dl)⁻¹}
  have h20 : ∀ y ∈ F, y ∈ F₀ ∨ y = field3 c' t dl ∨ y = (field3 c' t dl)⁻¹ :=
      fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => by simpa using h
  have h22 : ∀ y ∈ F₀, y ∈ F := fun y hy => Finset.mem_union_left _ hy
  have hF0 : ∀ y ∈ F, y ≠ 0 := fun y hy => by
    rcases h20 y hy with h | rfl | rfl
    · exact (hF₀ y h).1
    · exact h19
    · exact inv_ne_zero h19
  have h24 : ∀ y ∈ F, y⁻¹ ∈ F := fun y hy => by
    rcases h20 y hy with h | rfl | rfl
    · exact h22 _ (hF₀ y h).2.1
    · simp [F]
    · simp [F]
  have hcard : F.card ≤ 4 * g + 10 :=
    (Finset.card_union_le _ _).trans (by
        have := Finset.card_le_two (a := field3 c' t dl) (b := (field3 c' t
            dl)⁻¹); omega)
  let N₃ := (2 * F₀.card + 1) * N₂
  have h25 : ∀ f : {y // y ∈ F}, ∃ p, Bounded2 N₃ p ∧ field3 c' t dl * f.1 = ev p := by
    intro f
    rcases h20 f.1 f.2 with h | h | h
    · refine ⟨P ⟨f.1, h⟩ * rename some (∏ f' ∈ Finset.univ.erase ⟨f.1, h⟩, D f'),
        NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 ?_
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul (hP _)
            (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_rename2
                (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mem_prod_mem _ _ fun f' _ => hD f') some)), ?_⟩
      · have : (Finset.univ.erase (⟨f.1, h⟩ : {y // y ∈ F₀})).card ≤ F₀.card :=
          (Finset.card_erase_le).trans (by simp)
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [map_mul, ← h18, aeval_eq_gt_elim_rename_some_eq, map_prod, map_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨f.1, h⟩ : {y // y ∈ F₀}))]
        ring
    · refine ⟨rename some (dl * dl), NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 ?_
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_rename2 (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mem_prod_mem Finset.univ _ fun f' _ => hD f')
            (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mem_prod_mem Finset.univ _ fun f' _ => hD f')) some), ?_⟩
      · simp only [Finset.card_univ, Fintype.card_coe]
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [aeval_eq_gt_elim_rename_some_eq, h, map_mul]
    · refine ⟨1, h8 N₃, ?_⟩
      rw [h, mul_inv_cancel₀ h19, map_one]
  choose x10 x11 h25 using h25
  have h26 : ∀ y ∈ F₁, y ∈ F := fun y hy => h22 _ (h16 _ hy)
  have h27 : ∀ {y}, y ∈ F₁ → y⁻¹ ∈ F := fun hy => h24 _ (h26 _ hy)
  let Φ := {y // y ∈ F}
  let co : ι → Φ := fun l => ⟨x l, h26 _ (by simp [F₁])⟩
  let sym : Ψ → Φ :=
      fun f => ⟨field3 c' x (num f) / field3 c' x (den f), h26 _ (by simp [F₁])⟩
  let f3 : Ψ → Φ := fun f => ⟨(field3 c' x (den f))⁻¹, h27 (by simp [F₁])⟩
  let pt : Φ := ⟨∏ i, t i, h26 _ (by simp [F₁])⟩
  let field77 : Φ := ⟨ϑ + k, h26 _ (by simp [F₁])⟩
  let sa' : Φ := ⟨k, h26 _ (by simp [F₁])⟩
  let field80 : Φ := ⟨(field3 c' t dl)⁻¹, by simp [F]⟩
  let φ1 : Φ := ⟨(field8 c' t ϑ (Polynomial.derivative W))⁻¹, h27 (by simp [F₁])⟩
  let 𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ Unit :=
    { dl := dl
      W := W
      el := fun f => optionEquivLeft ℤ _ (x10 f)
      mp := fun _ => 1
      inv := fun f => ⟨f.1⁻¹, h24 f.1 f.2⟩
      fr := fun _ i => co (e i)
      root := ()
      par := id
      rk := fun _ => 0
      pos := fun _ => ⟨0, hs⟩
      P := fun _ => 0
      u := fun _ => pt
      u' := fun _ => pt
      field27 := fun _ => pt
      monic := ⟨x2, fun _ => Polynomial.monic_one⟩
      le18 := fun _ => Nat.zero_le _
      rootEqZero := rfl
      step := fun β h => absurd (Subsingleton.elim β ()) h }
  have hgen : ∀ f, field3 c' t 𝓜.dl * f.1 = field8 c' t ϑ (𝓜.el f) := fun f =>
    (h25 f).trans (field_optionEquivLeft_eq_aeval c' t ϑ (x10 f)).symm
  have spec : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      MemAevalEq (ExplicitBounds2.MvPolynomialFinPolynomial.kerAevalMvPolynomial c) c'' → IsUnit (field3 c'' T 𝓜.dl) →
          field8 c'' T Θ 𝓜.W = 0 →
      (∀ f, field3 c'' T 𝓜.dl * v' f = field8 c'' T Θ (𝓜.el f)) →
      ∀ H : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ, aeval (ExplicitBounds2.MvPolynomialFinPolynomial.elimEqGt c' t ϑ
          Subtype.val) H = 0 →
        aeval (ExplicitBounds2.MvPolynomialFinPolynomial.elimEqGt c'' T Θ v') H = 0 := by
    intro S _ c'' T Θ v' hc hu hΘ fn94 H hH
    exact cover K S γ (Fin s) Φ 𝓜.dl W 𝓜.el c' t ϑ Subtype.val c'' T Θ v' x2 x4 x3 hgen
      (fun f hf => field_eq_zero c t hind c'' T hc hf) hu hΘ fn94 H
          (RingHom.mem_ker.2 hH)
  let ρ : γ ⊕ ι → (γ ⊕ Fin s) ⊕ Option Φ :=
      Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))
  let Term : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ :=
    (Polynomial.derivative W).eval₂ (rename
        (Sum.inl : γ ⊕ Fin s → (γ ⊕ Fin s) ⊕ Option Φ)).toRingHom
      (X (Sum.inr none))
  have h28 : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      MemAevalEq (ExplicitBounds2.MvPolynomialFinPolynomial.kerAevalMvPolynomial c) c'' → IsUnit (field3 c'' T 𝓜.dl) →
          field8 c'' T Θ 𝓜.W = 0 →
      (∀ f, field3 c'' T 𝓜.dl * v' f = field8 c'' T Θ (𝓜.el f)) → ∀ i, v' (co (e
          i)) = T i := by
    intro S _ c'' T Θ v' hc hu hΘ fn94 i
    have h := spec S c'' T Θ v' hc hu hΘ fn94
        (X (Sum.inr (some (co (e i)))) - X (Sum.inl (Sum.inr i)))
      (by simp [ExplicitBounds2.MvPolynomialFinPolynomial.elimEqGt, co, t])
    simpa [ExplicitBounds2.MvPolynomialFinPolynomial.elimEqGt, sub_eq_zero] using h
  have hdiff : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      MemAevalEq (ExplicitBounds2.MvPolynomialFinPolynomial.kerAevalMvPolynomial c) c'' → IsUnit (field3 c'' T 𝓜.dl) →
          field8 c'' T Θ 𝓜.W = 0 →
      (∀ f, field3 c'' T 𝓜.dl * v' f = field8 c'' T Θ (𝓜.el f)) →
      v' φ1 * field8 c'' T Θ (Polynomial.derivative W) = 1 := by
    intro S _ c'' T Θ v' hc hu hΘ fn94
    have h := spec S c'' T Θ v' hc hu hΘ fn94 (X (Sum.inr (some φ1)) * Term - 1) (by
      rw [map_sub, map_mul, map_one, aeval_elimEq_eval₂_rename, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hW'))
    rwa [map_sub, map_mul, map_one, aeval_elimEq_eval₂_rename, aeval_X, sub_eq_zero] at h
  have statement_holds : CommRingImpFin 𝓜 (ExplicitBounds2.MvPolynomialFinPolynomial.kerAevalMvPolynomial c) := by
    intro S _ c'' T Θ v' hc hu hΘ fn94
    refine ⟨IsUnit.of_mul_eq_one_right _ (hdiff S c'' T Θ v' hc hu hΘ fn94), fun f => ?_,
      h28 S c'' T Θ v' hc hu hΘ fn94, ?_, fun β hβ => absurd (Subsingleton.elim β ()) hβ⟩
    · have h := spec S c'' T Θ v' hc hu hΘ fn94
          (X (Sum.inr (some f)) * X (Sum.inr (some (𝓜.inv f))) - 1)
        (by simp [ExplicitBounds2.MvPolynomialFinPolynomial.elimEqGt, 𝓜, mul_inv_cancel₀ (hF0 f.1 f.2)])
      simpa [ExplicitBounds2.MvPolynomialFinPolynomial.elimEqGt, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ fn94 (X (Sum.inr (some pt)) - ∏ i, X (Sum.inl (Sum.inr i)))
        (by simp [ExplicitBounds2.MvPolynomialFinPolynomial.elimEqGt, pt])
      simpa [ExplicitBounds2.MvPolynomialFinPolynomial.elimEqGt, sub_eq_zero] using h
  have complete : ExistsCommRingImp 𝓜 (ExplicitBounds2.MvPolynomialFinPolynomial.kerAevalMvPolynomial c) := by
    refine ⟨field77, sa', field80, φ1, fun S _ c'' T Θ v' hc hu hΘ fn94 =>
        ⟨?_, ?_, hdiff S c'' T Θ v' hc hu hΘ fn94⟩⟩
    · have h := spec S c'' T Θ v' hc hu hΘ fn94
          (X (Sum.inr (some field77)) - X (Sum.inr (some sa')) - X (Sum.inr none))
        (by simp [ExplicitBounds2.MvPolynomialFinPolynomial.elimEqGt, field77, sa'])
      simpa [ExplicitBounds2.MvPolynomialFinPolynomial.elimEqGt, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ fn94 (X (Sum.inr (some field80)) * rename Sum.inl dl - 1) (by
        rw [map_sub, map_mul, map_one, aeval_elimEq_rename_inl, aeval_X]
        exact sub_eq_zero.2 (inv_mul_cancel₀ h19))
      rwa [map_sub, map_mul, map_one, aeval_elimEq_rename_inl, aeval_X, sub_eq_zero] at h
  have h29 := le46 hG
  have hmono : ∀ b, b ≤ G b := fun b => by have := h29 b; nlinarith
  have hN₁ : N₁ ≤ G g := le_trans (Nat.mul_le_mul_right _ (by norm_num)) (h29 g)
  have h2 : G N₁ ≤ G (G g) := hG.1 hN₁
  have h12 : G g ≤ G (G g) := hmono _
  have h23 : G (G g) ≤ G (G (G g)) := hmono _
  have h30 : G (G (G g)) ≤ G^[4] g := hmono _
  have hgy : g ≤ G (G g) := (hmono g).trans h12
  have h33 : 6 * g + 11 ≤ G^[4] g :=
    le_trans (mul_add_le_mul_add_one_pow g) ((h29 g).trans (h12.trans (h23.trans h30)))
  have hN₂ : N₂ ≤ 3 * G (G g) + 1 := by show 2 * G N₁ + 1 + N₁ ≤ _; omega
  have hN₃ : N₃ ≤ G^[4] g := by
    have e1 : N₃ ≤ (8 * G (G g) + 17) * (3 * G (G g) + 1) := Nat.mul_le_mul (by omega) hN₂
    have e2 : (8 * G (G g) + 17) * (3 * G (G g) + 1) ≤ 1000 * (G (G g) + 1) ^ 2 := mul_add_mul_add_one_le_mul _
    exact e1.trans (e2.trans ((h29 _).trans h30))
  have bounded : NSAddCardAdd.AddCardAdd (G^[4] g) 𝓜 := by
    refine ⟨?_, NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 ((?_ : _ ≤ N₃).trans hN₃)
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mem_prod_mem Finset.univ _ fun f _ => hD f),
      ⟨hW.1.trans
          (by omega), fun j => NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (by omega) (hW.2 j)⟩,
      fun f => NSAlgOfSize.NS17.MvPolynomialLeImp.natDegree_optionEquivLeft3
          (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 hN₃ (x11 f)), fun _ =>
              NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_zero_mvPolynomial _⟩
    · have hΦ : Fintype.card Φ = F.card := Fintype.card_coe F
      show s + card γ + Fintype.card Φ + card Unit ≤ _
      rw [hΦ, Fintype.card_unit]
      omega
    · simp only [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Φ, inferInstance, 𝓜, Subtype.val, co, sym, ⟨statement_holds, complete, bounded⟩, rfl,
    ⟨isUnit_iff_ne_zero.2 h19, x3, hgen⟩, rfl, ?_⟩
  intro S _ c'' T Θ v' hc ⟨hu, hΘ, fn94⟩
  refine ⟨funext (h28 S c'' T Θ v' hc hu hΘ fn94), fun f => ⟨?_, ?_⟩, fun h hh => ?_⟩
  · have h := spec S c'' T Θ v' hc hu hΘ fn94 (X (Sum.inr (some (f3 f))) * rename ρ (den f) - 1) (by
      rw [map_sub, map_mul, map_one, aeval_elimEq_rename_elim, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ (hnd f).2.2.2))
    rw [map_sub, map_mul, map_one, aeval_elimEq_rename_elim, aeval_X, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · have h := spec S c'' T Θ v' hc hu hΘ fn94
        (X (Sum.inr (some (sym f))) * rename ρ (den f) - rename ρ (num f)) (by
      rw [map_sub, map_mul, aeval_elimEq_rename_elim, aeval_elimEq_rename_elim, aeval_X]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ (hnd f).2.2.2))
    rwa [map_sub, map_mul, aeval_elimEq_rename_elim, aeval_elimEq_rename_elim, aeval_X,
        sub_eq_zero] at h
  · have h' := spec S c'' T Θ v' hc hu hΘ fn94 (rename ρ h)
        (by rw [aeval_elimEq_rename_elim]; exact hh)
    rwa [aeval_elimEq_rename_elim] at h'

end ExplicitBounds2.NS393.NSFieldAlgebraMv
