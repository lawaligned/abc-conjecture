import Arithmetic.ExplicitBounds.FinFintypeSub.SizeDegreeSubst

section

noncomputable section
namespace ExplicitBounds2.NS393.FinFintypeSub
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm NS393.Zero4 NS393.NSAddLePow
open Fintype (card)

namespace ImpFintypeDecidableEqCommRingFintypeImp

theorem bounded2_4 (hB : MvPolynomialLeImp) {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P := (hB ι ι g g' P P).1 h hP

theorem bounded2_one_mvPolynomial (hB : MvPolynomialLeImp) {ι : Type} (i : ι) : Bounded2 1 (X i : MvPolynomial ι ℤ) :=
  (hB ι ι 0 0 0 0).2.2.1 i

theorem bounded2_zero_mvPolynomial (hB : MvPolynomialLeImp) {ι : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial ι ℤ) :=
  (hB ι ι g g 0 0).2.1

theorem bounded2_one_mvPolynomial2 (hB : MvPolynomialLeImp) {ι : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial ι ℤ) := by
  simpa using (hB ι ι g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem bounded2_sub (hB : MvPolynomialLeImp) {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : Bounded2 g P) :
    Bounded2 g (-P) := (hB ι ι g g P P).2.2.2.2.1 hP

theorem bounded2_add_one_add2 (hB : MvPolynomialLeImp) {ι : Type} {g : ℕ} {P Q : MvPolynomial ι ℤ}
    (hP : Bounded2 g P)
    (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) := (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem bounded2_mul_pderiv2 (hB : MvPolynomialLeImp) {ι : Type} [DecidableEq ι] {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : Bounded2 g P) (i : ι) : Bounded2 (2 * g) (pderiv i P) := by
  convert (hB ι ι g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem bounded2_rename2 (hB : MvPolynomialLeImp) {ι τ : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (f : ι → τ)
    (hP : Bounded2 g P) : Bounded2 g (rename f P) := (hB ι τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem bounded2_card_mul_add_card_det (hB : MvPolynomialLeImp) {ι τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial ι ℤ)) (h : ∀ i j, Bounded2 g (M i j)) :
    Bounded2 (card τ * (g + card τ)) M.det := (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem bounded2_sumAlgEquiv_coeff3 (hB : MvPolynomialLeImp) {ι τ : Type} {g : ℕ} (R : MvPolynomial (ι ⊕ τ) ℤ)
    (hR : Bounded2 g R)
    (a : ι →₀ ℕ) : Bounded2 g ((sumAlgEquiv ℤ ι τ R).coeff a) :=
        (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR a

theorem le_mulAdd2 {N g W D l' : ℕ} : g ≤ mulAddMulAddFinFintype N g W D l' := by
  unfold mulAddMulAddFinFintype addOneMulAddDef
  have : g ≤ (N + 1) * (2 * g + N + 2) := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  omega

theorem mul_add_le_mulAdd {N g W D l' a : ℕ} (ha : a ≤ N) : a * (2 * g + a) + 2 ≤
    mulAddMulAddFinFintype N g W D l' := by
  unfold mulAddMulAddFinFintype addOneMulAddDef
  have : a * (2 * g + a) ≤ (N + 1) * (2 * g + N + 2) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem field_eq_aeval_elim {γ ι S : Type} [CommRing S] (c : γ → S) (y : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    field3 c y P = aeval (Sum.elim c y) P := by
  simp [field3, aeval_def, algebraMap_int_eq]

theorem aeval_elim_rename_map {γ ι Ξ S : Type} [CommRing S] (pt : ι → Ξ) (a : γ → S) (b : Ξ → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim a b) (rename (Sum.map id pt) P) =
        field3 a (b ∘ pt) P := by
  have h : Sum.elim a b ∘ Sum.map id pt = Sum.elim a (b ∘ pt) := by
    funext k
    cases k <;> rfl
  rw [aeval_rename, field_eq_aeval_elim, h]

theorem transfer {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : MvPolynomialLeImp) {G : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : MvPolynomialBounded2Imp G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : Bounded2 G P) (h0 : field3 c₀ (q ∘ pt) P
        = 0) :
    field3 c (v ∘ pt) P = 0 := by
  rw [← aeval_elim_rename_map]
  exact hI _ (bounded2_rename2 hB _ hP) (by rw [aeval_elim_rename_map]; exact h0)

theorem field_comp_eq {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : MvPolynomialLeImp) {G B : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : MvPolynomialBounded2Imp G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : Bounded2 B P) (h6 : B + 2 ≤ G) (p : Ξ)
    (hp : q p = field3 c₀ (q ∘ pt) P) : field3 c (v ∘ pt) P = v p := by
  have hb : Bounded2 (B + 1) (rename (Sum.map id pt) P) :=
    bounded2_rename2 hB _ (bounded2_4 hB (by omega) hP)
  have hX : Bounded2 (B + 1) (-X (Sum.inr p) : MvPolynomial (γ ⊕ Ξ) ℤ) :=
    bounded2_sub hB (bounded2_4 hB (by omega) (bounded2_one_mvPolynomial hB _))
  have h := hI _ (bounded2_4 hB h6 (bounded2_add_one_add2 hB hb hX)) (by
    rw [map_add, map_neg, aeval_elim_rename_map, aeval_X, Sum.elim_inr, ← hp, add_neg_cancel])
  rw [map_add, map_neg, aeval_elim_rename_map, aeval_X, Sum.elim_inr, add_neg_eq_zero] at h
  exact h

theorem subst_eq_map_aeval_toRingHom {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) :
    NSAlgOfSize.NSAndJumpOne.subst c P = map (aeval c).toRingHom (sumAlgEquiv ℤ τ γ (rename Sum.swap
        P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [NSAlgOfSize.NSAndJumpOne.subst]
  | add p q hp hq => simp only [NSAlgOfSize.NSAndJumpOne.subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [NSAlgOfSize.NSAndJumpOne.subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem subst_coeff_eq_aeval_coeff {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ)
    (m : τ →₀ ℕ) :
    (NSAlgOfSize.NSAndJumpOne.subst c P).coeff m = aeval c ((sumAlgEquiv ℤ τ γ (rename Sum.swap
        P)).coeff m) := by
  rw [subst_eq_map_aeval_toRingHom, coeff_map]
  rfl

theorem eval_subst_eq_field {γ τ S : Type} [CommRing S] (c : γ → S) (y : τ → S)
    (P : MvPolynomial (γ ⊕ τ) ℤ) :
    eval y (NSAlgOfSize.NSAndJumpOne.subst c P) = field3 c y P := by
  rw [field_eq_aeval_elim]
  induction P using MvPolynomial.induction_on with
  | C a => simp [NSAlgOfSize.NSAndJumpOne.subst]
  | add p q hp hq => simp only [NSAlgOfSize.NSAndJumpOne.subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [NSAlgOfSize.NSAndJumpOne.subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp

theorem pderiv_subst_eq_subst_pderiv_inr {γ τ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq τ] (c : γ → S) (j : τ)
    (P : MvPolynomial (γ ⊕ τ) ℤ) : pderiv j (NSAlgOfSize.NSAndJumpOne.subst c P) =
        NSAlgOfSize.NSAndJumpOne.subst c (pderiv (Sum.inr j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [NSAlgOfSize.NSAndJumpOne.subst]
  | add p q hp hq => simp only [NSAlgOfSize.NSAndJumpOne.subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [NSAlgOfSize.NSAndJumpOne.subst, map_mul, pderiv_mul, map_add] at *
    rw [hp]
    rcases k with a | b
    · simp [pderiv_X]
    · by_cases hb : b = j
      · subst hb; simp [pderiv_X]
      · simp [pderiv_X, hb]

theorem eval_eqGt_eq_gt {γ σ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq σ] {r : ℕ}
    (c : γ → S)
    (ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ) (y : σ ⊕ Fin r → S) :
    eval y (eqGt fun i => NSAlgOfSize.NSAndJumpOne.subst c (ρ i)) =
      field3 c y (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
  have h : (eqGt fun i => NSAlgOfSize.NSAndJumpOne.subst c (ρ i)) =
      NSAlgOfSize.NSAndJumpOne.subst c (Matrix.of
          fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
    rw [eqGt, show NSAlgOfSize.NSAndJumpOne.subst c (Matrix.of
        fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det =
      (aeval (Sum.elim (fun k => C (c k)) X) :
        MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ →ₐ[ℤ] MvPolynomial (σ ⊕ Fin r) S).toRingHom
        (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det from rfl, RingHom.map_det]
    congr 1
    funext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact pderiv_subst_eq_subst_pderiv_inr c (Sum.inr j) (ρ i)
  rw [h, eval_subst_eq_field]

theorem field_eq_gt_mem {γ σ S : Type} [CommRing S] [Fintype σ] [DecidableEq σ] [DecidableEq γ]
    (E : Finset σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (c : γ → S) (y : σ → S) :
    field3 c y (Matrix.of
        fun i j => if i ∈ E then (if i = j then 1 else 0) else pderiv (Sum.inr j)
      (R i)).det = (Matrix.of
          fun i j => if i ∈ E then (if i = j then 1 else 0) else field3 c y
          (pderiv (Sum.inr j) (R i))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem aux498 {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' δ g W D l' : ℕ}
    {𝓛 : FintypeImpFin σ r}
    {𝒩 : Struct22 σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ} {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ} {q : Φ → ℚ}
    {nm : Ξ → Φ}
    (h : SizeDegreeSubst 𝓛 𝒩 δ g W D l' x V A ν q nm) (l : σ ⊕ Fin r) : ∃ p, 𝒩.name.x l =
        some (nm p) := by
  have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg ImpFinImpFinImp.x h.names) l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hl
    exact absurd hl.symm (h.point.ne_zero l)
  | some φ =>
    obtain ⟨p, rfl⟩ := h.named (.inl l) φ hn
    exact ⟨p, rfl⟩

end ImpFintypeDecidableEqCommRingFintypeImp

open ImpFintypeDecidableEqCommRingFintypeImp in
theorem impFintype6 : ImpFintypeDecidableEqCommRingFintypeImp := by
  intro hB σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c T v h hI fn94 hT z
  classical
  choose pt h6 using aux498 h
  have hx : x = (q ∘ nm) ∘ pt := funext fun l => by
    have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg ImpFinImpFinImp.x h.names) l
    rw [h6 l] at hl
    exact hl.symm
  have hz : z.x = (v ∘ nm) ∘ pt := funext fun l => by
    show (𝒩.name.x l).elim 0 v = _
    rw [h6 l]
    rfl
  have hG : g ≤ mulAddMulAddFinFintype (card σ + r) g W D l' := le_mulAdd2
  refine ⟨fun l => ?_, hT, fun i => ⟨?_, ?_⟩, ?_, fun i hi => ?_, ?_⟩
  · rw [hz]
    exact fn94 _
  · rw [hz]
    exact transfer hB hI pt _ (bounded2_4 hB hG (h.size.2.2 i))
        (by rw [← hx]; exact h.point.zero i)
  · apply Finset.sup_le
    intro m hm
    by_contra hlt
    have e₀ := subst_coeff_eq_aeval_coeff 𝓛.c (𝓛.ρ i) m
    have e₁ := subst_coeff_eq_aeval_coeff c (𝓛.ρ i) m
    have h0 : aeval 𝓛.c ((sumAlgEquiv ℤ (σ ⊕ Fin r) 𝓛.γ (rename Sum.swap (𝓛.ρ i))).coeff
        m) = 0 := by
      rw [← e₀]
      by_contra h8
      exact hlt (le_trans (le_totalDegree (mem_support_iff.2 h8)) (h.degree i))
    have hQ := bounded2_sumAlgEquiv_coeff3 hB _ (bounded2_rename2 hB Sum.swap (h.size.2.2 i)) m
    have h1 := hI (rename Sum.inl _) (bounded2_4 hB hG (bounded2_rename2 hB Sum.inl hQ))
      (by rw [aeval_rename, Sum.elim_comp_inl]; exact h0)
    rw [aeval_rename, Sum.elim_comp_inl, ← e₁] at h1
    exact mem_support_iff.1 hm h1
  · obtain ⟨p, hp⟩ := h.jacobian
    have tendstoAtTop := bounded2_card_mul_add_card_det hB (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))
      (fun i _ => bounded2_mul_pderiv2 hB (h.size.2.2 i) _)
    rw [Fintype.card_fin] at tendstoAtTop
    rw [eval_eqGt_eq_gt, hz, field_comp_eq hB hI pt _ tendstoAtTop (mul_add_le_mulAdd (by omega)) p
      (by rw [← hx, ← eval_eqGt_eq_gt, ← coe_aeval_eq_eval]; exact hp)]
    exact fn94 _
  · have h0 : eval (x ∘ Sum.inl) (NSAlgOfSize.NSAndJumpOne.subst 𝓛.c (𝓛.R i)) = 0 := by
      have h0 := h.point.etale.1 i hi
      rw [aeval_def, Subsingleton.elim (algebraMap ℚ ℚ) (RingHom.id ℚ)] at h0
      exact h0
    rw [eval_subst_eq_field, hx] at h0
    rw [hz]
    exact transfer hB hI (pt ∘ Sum.inl) _ (bounded2_4 hB hG (h.size.2.1 i)) h0
  · obtain ⟨p, hp⟩ := h.etale
    have hE := bounded2_card_mul_add_card_det hB (g := 2 * g) (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then
        (if i = j then (1 : MvPolynomial (𝓛.γ ⊕ σ) ℤ) else 0) else pderiv (Sum.inr j) (𝓛.R i))
      (fun i j => by
        simp only [Matrix.of_apply]
        split_ifs
        · exact bounded2_one_mvPolynomial2 hB _
        · exact bounded2_zero_mvPolynomial hB _
        · exact bounded2_mul_pderiv2 hB (h.size.2.1 i) _)
    rw [hx] at hp
    have e := field_comp_eq hB hI (pt ∘ Sum.inl) _ hE (mul_add_le_mulAdd (by omega)) p
      (by rw [field_eq_gt_mem]; exact hp)
    rw [hz, ← field_eq_gt_mem]
    exact (congrArg IsUnit e).mpr (fn94 (nm p))

end ExplicitBounds2.NS393.FinFintypeSub
