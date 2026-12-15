import Arithmetic.ExplicitBounds.FinFintypeSub.MvPolynomialImpImpFintypeImpImpFintype
import Arithmetic.ExplicitBounds.FinFintypeSub.QuotOfSize

section

noncomputable section
namespace ExplicitBounds2.NS393.FinFintypeSub
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm NS393.Zero4 NS393.NSAddLePow
open Fintype (card)
open MvPolynomialImpImpFintype (field_eq_aeval_elim aeval_pderiv_subst_eq quotOfSize bounded2_zero_mvPolynomial
  bounded2_mul_pderiv2 bounded2_rename2)

namespace FintypeDecidableImpImpFintypeImp

theorem bounded2_one_mvPolynomial2 (hB : MvPolynomialLeImp) {τ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial τ ℤ) := by
  simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem bounded2_one_mvPolynomial (hB : MvPolynomialLeImp) {τ : Type} (i : τ) : Bounded2 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ Empty 1 1 0 0).2.2.1 i

theorem bounded2_card_mul_add_card_det (hB : MvPolynomialLeImp) {τ ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial τ ℤ)) (h : ∀ i j, Bounded2 g (M i j)) :
        Bounded2 (card ι * (g + card ι)) M.det :=
  (hB τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem addOne_add_one_le_mulAdd_and_le (N g W D l' : ℕ) :
    addOneMulAddDef N g + g + 1 ≤ mulAddMul3 N g W D l' ∧ ∀ n ≤ N, n * (2 * g + n) ≤
        mulAddMul3 N g W D l' := by
  have h1 : addOneMulAddDef N g + g + 1 ≤ mulAddMul3 N g W D l' := by
    unfold mulAddMul3
    have := Nat.le_mul_of_pos_left (addOneMulAddDef N g + g + 2)
      (by positivity : 0 < 100 * (addMulAdd4 N W D l' + addOneMulAddDef N g + 3) * (N + 1) ^ 2)
    omega
  refine ⟨h1, fun n hn => ?_⟩
  have h2 : n * (2 * g + n) ≤ addOneMulAddDef N g := by
    unfold addOneMulAddDef
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

theorem quotOfSize_aeval (hB : MvPolynomialLeImp) {τ : Type} {g : ℕ} (w : τ → ℚ) {P : MvPolynomial τ ℤ}
    (hP : Bounded2 g P) : QuotOfSize g w (aeval w P) :=
  ⟨P, 1, hP, bounded2_one_mvPolynomial2 hB g, by simp, by simp⟩

theorem quotOfSize2 (hB : MvPolynomialLeImp) {τ τ' : Type} {g : ℕ} (w : τ' → ℚ) (f : τ → τ') {y : ℚ}
    (hy : QuotOfSize g (w ∘ f) y) : QuotOfSize g w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨rename f a, rename f b, bounded2_rename2 hB ha f,
      bounded2_rename2 hB hb f, by rwa [aeval_rename],
    by rw [aeval_rename, aeval_rename, hab]⟩

theorem quotOfSize_add_one_div (hB : MvPolynomialLeImp) {τ : Type} {g : ℕ} {w : τ → ℚ} {y : ℚ}
    (hy : QuotOfSize g w y) (i : τ)
    (hi : w i ≠ 0) : QuotOfSize (g + 1) w (y / w i) := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  refine ⟨a, b * X i, (hB τ τ g (g + 1) a a).1 (by omega) ha,
    (hB τ τ g 1 b (X i)).2.2.2.2.2.2.1 hb ((hB τ τ 1 1 b b).2.2.1 i), ?_, ?_⟩
  · simp [h0, hi]
  · rw [map_mul, aeval_X, ← hab]
    field_simp

variable {σ γ' : Type} [Fintype σ] [DecidableEq σ] {s r r' g : ℕ} (𝓛 : FintypeImpFin σ r) (ε : Fin s ≃ σ)
  (c' : γ' → ℚ)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)

theorem quotOfSize_addOne_card_add (hB : MvPolynomialLeImp) (hT : FintypeDecidableEqFintypeImp2) (hS : 𝓛.Pred13 g)
    (p3 : 𝓛.Pred7 x V A)
    (hν : ∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) (k : Def5 (σ ⊕ Fin r) s 𝓛.s r') :
    QuotOfSize (addOneMulAddDef (card σ + r) g + g + 1) (Sum.elim (Sum.elim 𝓛.c c') x)
      (eq22 (eqGtDivEqGt ε x V A ν) k) := by
  have hc : Sum.elim 𝓛.c x = Sum.elim (Sum.elim 𝓛.c c') x ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hc' : Sum.elim c' x = Sum.elim (Sum.elim 𝓛.c c') x ∘ Sum.map Sum.inr id := by
    funext k; rcases k with k | l <;> rfl
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩
  · refine quotOfSize hB (g := 1) (by omega) ?_
    exact ⟨X (Sum.inr l), 1, (hB _ Empty 1 1 0 0).2.2.1 _,
        bounded2_one_mvPolynomial2 hB 1, by simp, by simp [eq22, eqGtDivEqGt]⟩
  · have h := (hT σ r g 𝓛 x V A hS p3 l).1 (ε a)
    rw [hc] at h
    exact quotOfSize hB (by omega) (quotOfSize_add_one_div hB (quotOfSize2 hB _ _ h) (Sum.inr l)
        (p3.ne_zero l))
  · have h := (hT σ r g 𝓛 x V A hS p3 l).2 a
    rw [hc] at h
    exact quotOfSize hB (by omega) (quotOfSize_add_one_div hB (quotOfSize2 hB _ _ h) (Sum.inr l)
        (p3.ne_zero l))
  · have h := hν a l
    rw [hc'] at h
    exact quotOfSize hB (by omega) (quotOfSize_add_one_div hB (quotOfSize2 hB _ _ h) (Sum.inr l)
        (p3.ne_zero l))

omit [DecidableEq σ] in
theorem card_def_fin_le (hs : s = card σ) (hs' : 𝓛.s ≤ card σ) (hr' : r' ≤ card σ) :
    card (Def5 (σ ⊕ Fin r) s 𝓛.s r') ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [Def5, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h1 := Nat.mul_le_mul_left (card σ + r) hs'
  have h2 := Nat.mul_le_mul_left (card σ + r) hr'
  subst hs
  nlinarith

omit [DecidableEq σ] in
theorem card_optionFin_fin_le (hr' : r' ≤ card σ) :
    card (OptionFinOptionFinDef (σ ⊕ Fin r) r' r) ≤ (card σ + r) * (card σ + r) + 4 * (card σ + r) + 2 := by
  simp only [OptionFinOptionFinDef, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have := Nat.mul_le_mul_left (card σ + r + 1) (show r' + r ≤ card σ + r by omega)
  nlinarith

theorem quotOfSize_mulAdd_card_add_elim (hB : MvPolynomialLeImp) (hT : FintypeDecidableEqFintypeImp2) (hQ : ImpFintypeFieldImpMvPolynomial)
    (hS : 𝓛.Pred13 g)
    (p3 : 𝓛.Pred7 x V A) (hν : ∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) (hr' : r' ≤ card σ)
    (W D l' b : ℕ)
    {y : ℚ} (P Q : MvPolynomial (Def5 (σ ⊕ Fin r) s 𝓛.s r') ℤ) (hP : Bounded2 b P)
    (hQb : Bounded2 b Q)
    (hb : b ≤ addMulAdd4 (card σ + r) W D l' + addOneMulAddDef (card σ + r) g)
    (h6 : y = aeval (eq22 (eqGtDivEqGt ε x V A ν)) P / aeval (eq22 (eqGtDivEqGt ε x V A ν)) Q)
    (hy : y ≠ 0) :
    QuotOfSize (mulAddMul3 (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y := by
  subst h6
  have h := hQ hB b (addOneMulAddDef (card σ + r) g + g + 1) _ (Def5 (σ ⊕ Fin r) s 𝓛.s r') ℚ
    (Sum.elim (Sum.elim 𝓛.c c') x) (eq22 (eqGtDivEqGt ε x V A ν)) (rename Sum.inr P)
        (rename Sum.inr Q)
    (quotOfSize_addOne_card_add 𝓛 ε c' x V A ν hB hT hS p3 hν) (bounded2_rename2 hB hP _)
        (bounded2_rename2 hB hQb _)
    (by rw [aeval_rename, Sum.elim_comp_inr]; intro h0; exact hy (by rw [h0, div_zero]))
  rw [aeval_rename, aeval_rename, Sum.elim_comp_inr] at h
  refine quotOfSize hB ?_ h
  have hcard := card_def_fin_le 𝓛 (by simpa using Fintype.card_congr ε)
    (by simpa using Fintype.card_le_of_embedding 𝓛.e) hr'
  generalize card (Def5 (σ ⊕ Fin r) s 𝓛.s r') = m at hcard
  unfold mulAddMul3
  generalize card σ + r = N at *
  generalize addMulAdd4 N W D l' = C at *
  generalize addOneMulAddDef N g = t at *
  have hM : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : m * (t + g + 1) + 1 ≤ 4 * (N + 1) ^ 2 * (t + g + 2) := by
    have := Nat.mul_le_mul_right (t + g + 1) hcard
    nlinarith
  have h3 : 2 * (b + 1) ≤ 2 * (C + t + 3) := by omega
  calc 2 * (b + 1) * (m * (t + g + 1) + 1) ≤ 2 * (C + t + 3) * (4 * (N + 1) ^ 2 * (t + g + 2)) :=
        Nat.mul_le_mul h3 h2
    _ = 8 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := by ring
    _ ≤ 100 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := Nat.mul_le_mul_right _ (by omega)
    _ = 100 * (C + t + 3) * (N + 1) ^ 2 * (t + g + 2) := by ring

theorem quotOfSize_mulAdd_card_add (hB : MvPolynomialLeImp) (hT : FintypeDecidableEqFintypeImp2) (hQ : ImpFintypeFieldImpMvPolynomial)
    (hN : FintypeDecidableEqStruct)
    (hC : MvPolynomialImpFintype) (hS : 𝓛.Pred13 g) (p3 : 𝓛.Pred7 x V A)
    (hν : ∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l))
    (hr' : r' ≤ card σ) (D W l' : ℕ) (κ : Struct7 σ s 𝓛.s r)
    (hκ : κ.Regular (eqGtDivEqGt ε x V A ν) W) {y : ℚ}
    (hy0 : y ≠ 0) (hy : y = κ.eqEq16 (eqGtDivEqGt ε x V A ν) ∨
      (∃ i, y = κ.leadDefEq (eqGtDivEqGt ε x V A ν) i) ∨ y =
      (κ.mul2 (eqGtDivEqGt ε x V A ν) D W l').1 / (κ.mul2 (eqGtDivEqGt ε x V A ν) D W l').2.1 ∨ ∃ i, y =
      (κ.fn22 (eqGtDivEqGt ε x V A ν) i).1 / (κ.fn22 (eqGtDivEqGt ε x V A ν) i).2.1) :
    QuotOfSize (mulAddMul3 (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y := by
  set z := eqGtDivEqGt ε x V A ν
  set gen := eqGtInlEqGt (σ ⊕ Fin r) s 𝓛.s r'
  have hgen : gen.map (aeval (eq22 z) : MvPolynomial _ ℤ →ₐ[ℤ] ℚ).toRingHom = z := by
    simp only [gen, ImpFinImpFinImp.map, eqGtInlEqGt, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rfl
  obtain ⟨h1, h2, h3, h4⟩ := hN σ s 𝓛.s r r' D W l' κ _ ℚ (aeval (eq22 z)).toRingHom gen
  rw [hgen] at h1 h2 h3 h4
  obtain ⟨mulPowLe2, mulPow2, cardFinPowLePow, addMulAddFieldAdd, fieldLePow⟩ :=
    hC hB σ s 𝓛.s r r' D W l' κ (by simpa using Fintype.card_le_of_embedding 𝓛.e) hκ.1
  have key := fun {y : ℚ} P Q hP hQb => quotOfSize_mulAdd_card_add_elim 𝓛 ε c' x V A ν hB hT hQ hS p3 hν hr' W D
      l' _ (y := y)
    P Q hP hQb (Nat.le_add_right _ _)
  rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
  · exact key _ 1 mulPow2 (bounded2_one_mvPolynomial2 hB _) (by rw [map_one, div_one]; exact h2) hy0
  · exact key _ 1 (mulPowLe2 i) (bounded2_one_mvPolynomial2 hB _) (by rw [map_one, div_one]; exact h1 i) hy0
  · exact key _ _ addMulAddFieldAdd fieldLePow (by rw [h4]; rfl) hy0
  · exact key _ _ (cardFinPowLePow i).1 (cardFinPowLePow i).2 (by rw [h3 i]; rfl) hy0

end FintypeDecidableImpImpFintypeImp

open FintypeDecidableImpImpFintypeImp in
theorem fintypeDecidable11 : FintypeDecidableImpImpFintypeImp := by
  intro hT hQ hN hC hL hB σ γ' _ _ _ s r r' g D W l' 𝓛 ε c' x V A ν span hS p3 hr' hν P
  have hs : s = card σ := by simpa using Fintype.card_congr ε
  have hs' : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨h6, x2⟩ := addOne_add_one_le_mulAdd_and_le (card σ + r) g W D l'
  set z := eqGtDivEqGt ε x V A ν with hz
  set w := Sum.elim (Sum.elim 𝓛.c c') x with hw
  have hc : Sum.elim 𝓛.c x = w ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hcR : Sum.elim 𝓛.c (x ∘ Sum.inl) = w ∘ Sum.map Sum.inl Sum.inl := by
    funext k; rcases k with k | l <;> rfl
  have poly : ∀ {n : ℕ} {y : ℚ} (PrimeWindow : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ), Bounded2 n PrimeWindow →
      n ≤ mulAddMul3 (card σ + r) g W D l' → y = aeval w PrimeWindow →
          QuotOfSize (mulAddMul3 (card σ + r) g W D l') w y := by
    rintro n y PrimeWindow hP hn rfl
    exact quotOfSize hB hn (quotOfSize_aeval hB w hP)
  obtain ⟨hfin, h8⟩ := hL σ s 𝓛.s r W
  let T : Struct7 σ s 𝓛.s r → Finset ℚ := fun κ => insert (κ.eqEq16 z)
    (insert ((κ.mul2 z D W l').1 / (κ.mul2 z D W l').2.1)
      (Finset.univ.image (κ.leadDefEq z) ∪ Finset.univ.image fun i =>
          (κ.fn22 z i).1 / (κ.fn22 z i).2.1))
  let F : Finset ℚ := (Finset.univ.image (eq22 z) ∪ {aeval x (eqGt
      fun i => NSAlgOfSize.NSAndJumpOne.subst 𝓛.c (𝓛.ρ i)),
      (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else field3 𝓛.c (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det,
      (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det}) ∪
          hfin.toFinset.biUnion T
  have hsub : P ⊆ ↑F := by
    rintro y ⟨-, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨κ, hfin.mem_toFinset.2 hκ.1, ?_⟩)
      rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem
            (fun i => (κ.fn22 z i).1 / (κ.fn22 z i).2.1) (Finset.mem_univ i))))
  have h9 : ∀ κ, (T κ).card ≤ card σ + r + 3 + card (OptionFinOptionFinDef (σ ⊕ Fin r) r' r) := by
    intro κ
    refine (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))))).trans ?_)
    simp only [Finset.card_univ, Fintype.card_fin, hs]
    omega
  have hFc : F.card ≤ card (Def5 (σ ⊕ Fin r) s 𝓛.s r') + 3 +
      hfin.toFinset.card * (card σ + r + 3 + card (OptionFinOptionFinDef (σ ⊕ Fin r) r' r)) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_le_three))
      (Finset.card_biUnion_le_card_mul _ _ _ fun κ _ => h9 κ))
  refine ⟨F.finite_toSet.subset hsub, ?_, ?_⟩
  · refine (Set.ncard_le_ncard hsub F.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    refine hFc.trans ?_
    have hK : hfin.toFinset.card ≤ mulAddOne3 (card σ + r) 𝓛.s W := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]; exact h8
    have h1 := card_def_fin_le 𝓛 hs hs' hr'
    have h2 := card_optionFin_fin_le (r := r) hr'
    have h3 : card σ + r + 3 + card (OptionFinOptionFinDef (σ ⊕ Fin r) r' r) ≤ 8 * (card σ + r + 1) ^ 2 := by
      nlinarith
    have h4 := Nat.mul_le_mul hK h3
    unfold mulAddOne6
    generalize (card σ + r + 1) ^ 2 = M at *
    generalize mulAddOne3 (card σ + r) 𝓛.s W = K at *
    have h5 : 8 * M * (K + 1) = K * (8 * M) + 8 * M := by ring
    have h10 : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · simp [h] at h3
      · exact h
    omega
  · rintro y ⟨hy0, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact quotOfSize hB h6 (quotOfSize_addOne_card_add 𝓛 ε c' x V A ν hB hT hS p3 hν k)
    · refine poly (Matrix.of fun i j : Fin r =>
        rename (Sum.map Sum.inl id) (pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))).det
        (bounded2_card_mul_add_card_det hB _ fun i j => bounded2_rename2 hB (bounded2_mul_pderiv2 hB (hS.2.2 i) _) _)
        (by simpa using x2 r (by omega)) ?_
      rw [eqGt, AlgHom.map_det, AlgHom.map_det]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_rename,
          aeval_pderiv_subst_eq, ← hc]
    · refine poly (Matrix.of fun i j : σ => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else rename (Sum.map Sum.inl Sum.inl) (pderiv (Sum.inr j) (𝓛.R i)) :
          Matrix σ σ (MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)).det
        (bounded2_card_mul_add_card_det hB _ fun i j => ?_) (x2 _ (by omega)) ?_
      · dsimp only [Matrix.of_apply]
        split_ifs
        · exact bounded2_one_mvPolynomial2 hB _
        · exact bounded2_zero_mvPolynomial hB _
        · exact bounded2_rename2 hB (bounded2_mul_pderiv2 hB (hS.2.1 i) _) _
      · rw [AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        split_ifs <;> simp [aeval_rename, field_eq_aeval_elim, ← hcR]
    · refine quotOfSize_mulAdd_card_add_elim 𝓛 ε c' x V A ν hB hT hQ hS p3 hν hr' W D l' _
        (Matrix.of fun i j : σ => Sum.elim (fun a => X (Sum.inr (Sum.inr (Sum.inl (Sum.inl i, a)))))
          (fun b => X (Sum.inr (Sum.inr (Sum.inr (Sum.inl i, b))))) (span j) :
            Matrix σ σ (MvPolynomial (Def5 (σ ⊕ Fin r) s 𝓛.s r') ℤ)).det 1
        (bounded2_card_mul_add_card_det hB (g := 1) _ fun i j => ?_) (bounded2_one_mvPolynomial2 hB _) ?_ ?_ hy0
      · dsimp only [Matrix.of_apply]
        cases span j <;> exact bounded2_one_mvPolynomial hB _
      · have := Nat.mul_le_mul (show card σ ≤ card σ + r + 1 by omega)
          (show 1 + card σ ≤ 2 * g + (card σ + r) + 2 by omega)
        unfold addOneMulAddDef
        omega
      · rw [map_one, div_one, AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        cases span j <;> simp [eq22]
    · exact quotOfSize_mulAdd_card_add 𝓛 ε c' x V A ν hB hT hQ hN hC hS p3 hν hr' D W l' κ hκ hy0 hy

end ExplicitBounds2.NS393.FinFintypeSub
