import Arithmetic.ExplicitBounds.NSFieldAlgebraMv.AevalElimEq
import Arithmetic.ExplicitBounds.NSAlgOfSize.NatDegreeOptionEquivLeft

section

noncomputable section
namespace ExplicitBounds2.NS393.NSFieldAlgebraMv.FieldNumberFieldField
open Arithmetic2 NS393.Zero4

theorem zero_le12 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement2.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem add_pow_mul_add_le {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (b : ℕ) : (b + 2) ^ (2 * a + 4) ≤
    G b := by
  refine le_trans ?_ (hG.2 b)
  unfold addPowAdd
  calc (b + 2) ^ (2 * a + 4) ≤ (a + b + 2) ^ (2 * a + 4) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem le89 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) _) (add_pow_mul_add_le hG b)

theorem fn166 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) {x y u : ℕ} (hx : x ≤ u) (hy : y ≤ u) :
    x * y + x + y + 1 ≤ G u := by
  refine le_trans ?_ (add_pow_mul_add_le hG u)
  calc x * y + x + y + 1 = (x + 1) * (y + 1) := by ring
    _ ≤ (u + 2) * (u + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (u + 2) ^ 2 := by ring
    _ ≤ (u + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)

theorem pow_pow {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans
                   ((Nat.le_add_right _ 2).trans (le89 hG _))

theorem le46 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneAndAddPow a G) (b : ℕ) : a ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold addPowAdd
  exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)

theorem mul_one_add_le {u v : ℕ} {A X : ℝ} (hX : 1 ≤ X) (hA : A ≤ v * X) :
    (u : ℝ) * (1 + A) ≤ ((u * v + u + v + 1 : ℕ) : ℝ) * X := by
  push_cast
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have fn94 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  nlinarith [mul_le_mul_of_nonneg_left hA hu]

end ExplicitBounds2.NS393.NSFieldAlgebraMv.FieldNumberFieldField

namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V MvPolynomial Arithmetic2.V.EffectiveForm NS393.NSFieldAlgebraMv NS393.NSFieldAlgebraMv.FieldNumberFieldField
  NS393.NSFieldAlgebraMv.NSAevalElimEq2 _root_.AbcStatement2
open Fintype (card)

theorem predImp9 (relation : NSFieldAlgebraMv.ImpFieldCharImp) (derivative : NSFieldAlgebraMv.FieldCharZeroField)
    (factor : NSFieldAlgebraMv.FieldAlgebraMvPolynomial) :
    PredImpFieldNumberImpFieldChar := by
  intro a G G' h6 hquot x2 x3 g s F K γ ι _ _ _ _ _ _ c e ρ x hι hγ hρ hx hind
  classical
  have hG := h6.1
  have hB : ∀ i, G^[i + 1] g = G (G^[i] g) := fun i => Function.iterate_succ_apply' G i g
  have h8 : ∀ i {u v : ℕ}, u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[i + 1] g :=
    fun i _ _ hu fn94 => (hB i).symm ▸ NSFieldAlgebraMv.FieldNumberFieldField.fn166 hG hu fn94
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g :=
      fun h => NSFieldAlgebraMv.FieldNumberFieldField.pow_pow hG g h
  set S := ∑ k, ht (c k) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => NSFieldAlgebraMv.FieldNumberFieldField.zero_le12 (c k)
  obtain ⟨P, hPb, hP0, hPx⟩ := relation a G hG x2 g s F K γ ι c e ρ x hι hρ hx
  obtain ⟨V, μ, hVW, hV1, hμ, hVx, x4, hxl⟩ :=
      derivative s F K ι (NSAlgOfSize.NSAndJumpOne.subst c P) x (x ∘ e) hP0 hind hPx
  have h9 : (NSAlgOfSize.NSAndJumpOne.subst c P).totalDegree ≤ G^[2] g := by
    refine le_trans ?_ hPb.1
    exact NSFieldAlgebraMv.NSAevalElimEq2.aeval_totalDegree_le_totalDegree2 _ (fun j => by
      rcases j with k | j
      · exact (totalDegree_C _).le.trans zero_le_one
      · exact (totalDegree_X j).le) P
  have h10 : V.totalDegree ≤ G^[2] g := (NSFieldAlgebraMv.NSAevalElimEq2.totalDegree_le_totalDegree hP0
      hVW).trans h9
  have hs : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  have hcard : card (ι ⊕ Option (Fin s)) ≤ 2 * a + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have h11 : ∀ α, ht ((NSAlgOfSize.NSAndJumpOne.subst c P).coeff α) ≤ G (G^[2] g) * (1 + S) := by
    intro α
    rw [NSFieldAlgebraMv.NSAevalElimEq2.subst_eq_aevalElim,
        NSFieldAlgebraMv.NSAevalElimEq2.aevalElim_coeff_eq_aeval]
    exact hquot _ F γ c _ ⟨_, 1, NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_sumAlgEquiv_coeff
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_rename2 hPb Sum.swap) α,
        NSFieldAlgebraMv.NSAevalElimEq2.bounded2_one_mvPolynomial2 _, by simp,
      by simp⟩
  have x5 := x3 (G^[2] g) F (ι ⊕ Option (Fin s)) (NSAlgOfSize.NSAndJumpOne.subst c P) V _ hcard
      hP0 h9 h11 hVW hV1
  set x6 : K := ∑ l, (μ l : K) * x l with h14
  have h15 : ∀ R : MvPolynomial (ι ⊕ Option (Fin s)) F,
      aeval (fun o : Option (Fin s) => o.elim x6 (x ∘ e)) (NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq2 μ R) =
          aeval (NSFieldAlgebraMv.elimEqGt2 μ x (x ∘ e)) R := by
    intro R
    rw [NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq2, ← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun f => aeval f R) (funext fun i => ?_)
    rcases i with l | (_ | i) <;> simp [NSFieldAlgebraMv.elimEqGt2, h14]
  set V₁ := NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq2 μ V with hV₁
  have h16 : aeval (fun o : Option (Fin s) => o.elim x6 (x ∘ e)) V₁ = 0 := by
    rw [hV₁, h15]; exact hVx
  have h17 : V₁ ≠ 0 := by
    intro h0
    apply x4
    rw [← h15, ← NSFieldAlgebraMv.NSAevalElimEq2.pderiv_none_aevalElim_eq, ← hV₁, h0, map_zero, map_zero]
  obtain ⟨V₂, x7, x8, h18, h19, h20⟩ := factor s F K V₁ x6 (x ∘ e) h17 hind h16
  have h22 : V₁.totalDegree ≤ G^[2] g := (NSFieldAlgebraMv.NSAevalElimEq2.aevalElim_totalDegree_le_totalDegree μ
      V).trans h10
  have h24 : V₂.totalDegree ≤ G^[2] g := (NSFieldAlgebraMv.NSAevalElimEq2.totalDegree_le_totalDegree h17
      x7).trans h22
  have h2 : 2 ≤ G^[2] g :=
      by rw [hB 1]; exact (Nat.le_add_left 2 _).trans (NSFieldAlgebraMv.FieldNumberFieldField.le89 hG _)
  have h25 : ∀ {τ : Type} (i : τ ⊕ (ι ⊕ Option (Fin s))), Bounded2 (G^[2] g)
      ((Sum.elim (fun k => X (Sum.inl k))
        (Sum.elim (fun l => C (μ l : ℤ)) (fun o => X (Sum.inr o)))) i :
            MvPolynomial (τ ⊕ Option (Fin s)) ℤ) := by
    intro τ i
    rcases i with k | l | o
    · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4
        (by omega) (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _)
    · refine NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mvPolynomial2 ?_
      simpa using (hμ l).trans (h9.trans Nat.lt_two_pow_self.le)
    · exact NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4
        (by omega) (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _)
  have h26 : ∀ {τ : Type} {m : ℕ} {R : MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ}, Bounded2 m R →
      Bounded2 (m + m * G^[2] g) (NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq μ R) :=
          fun hR => NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul_aeval hR _ h25
  have h27 : ∀ β, ht (V₁.coeff β) ≤ G ((V.totalDegree + 1 + V.support.card) +
      (V.totalDegree + 1 + V.support.card) * G^[2] g) * (1 + ∑ α : V.support, ht (V.coeff α)) := by
    intro β
    have h28 : V₁ = NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq3
        (fun α : V.support => V.coeff α)
            (NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq μ (NSFieldAlgebraMv.NSAevalElimEq2.sumMul V id)) := by
      rw [NSFieldAlgebraMv.NSAevalElimEq2.aevalElim_eq_aevalElim,
          NSFieldAlgebraMv.NSAevalElimEq2.aevalElim_sumMul_eq V id _ (fun _ => rfl)]
    rw [h28, NSFieldAlgebraMv.NSAevalElimEq2.aevalElim_coeff_eq_aeval]
    exact hquot _ F V.support _ _ ⟨_, 1, NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_sumAlgEquiv_coeff
      (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_rename2 (h26
          (NSFieldAlgebraMv.NSAevalElimEq2.totalDegree_add_one_add_sumMul V id)) Sum.swap) β,
              NSFieldAlgebraMv.NSAevalElimEq2.bounded2_one_mvPolynomial2 _, by simp, by simp⟩
  have h29 : card (Option (Fin s)) ≤ 2 * a + 1 := by simp; omega
  obtain ⟨d, hd⟩ : ∃ d, V₂.degreeOf none = d := ⟨_, rfl⟩
  rw [hd] at h19 h20
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero h19.ne'
  have hQ₂ : (optionEquivLeft F (Fin s) V₂).natDegree = d + 1 :=
      (natDegree_optionEquivLeft F V₂).trans hd
  set c' : γ ⊕ (V.support ⊕ V₂.support) → F :=
      Sum.elim c (Sum.elim (fun α => V.coeff α) (fun β => V₂.coeff β))
    with hc'
  obtain ⟨x9, x10, x11⟩ : ∃ x9 : MvPolynomial
      ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ (ι ⊕ Option (Fin s))) ℤ,
          NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq3 c' x9 = V ∧
          Bounded2 (V.totalDegree + 1 + V.support.card) x9 :=
    ⟨NSFieldAlgebraMv.NSAevalElimEq2.sumMul V
        fun α => Sum.inr (Sum.inl α), NSFieldAlgebraMv.NSAevalElimEq2.aevalElim_sumMul_eq _ _ _
            fun _ => rfl,
        NSFieldAlgebraMv.NSAevalElimEq2.totalDegree_add_one_add_sumMul _ _⟩
  obtain ⟨W₂, h30, h33⟩ : ∃ W₂ : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ), W₂.map
          (NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq3 c').toRingHom =
        optionEquivLeft F (Fin s) V₂ ∧ NatDegreeLeAndBounded2Coeff (V₂.totalDegree + 1 + V₂.support.card) W₂ :=
    ⟨NSFieldAlgebraMv.NSAevalElimEq2.optionEquivLeft2 (NSFieldAlgebraMv.NSAevalElimEq2.sumMul V₂
        fun β => Sum.inr (Sum.inr β)), by
        rw [NSFieldAlgebraMv.NSAevalElimEq2.optionEquiv_map_aevalElim_mvPolynomial, NSFieldAlgebraMv.NSAevalElimEq2.aevalElim_sumMul_eq
            V₂ (fun β => Sum.inr (Sum.inr β)) c' fun _ => rfl],
      NSFieldAlgebraMv.NSAevalElimEq2.natDegree_optionEquiv (NSFieldAlgebraMv.NSAevalElimEq2.totalDegree_add_one_add_sumMul _
          _)⟩
  have hℓ : NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq3 c' (W₂.coeff (d + 1)) = (optionEquivLeft F (Fin
      s) V₂).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hQ₂, ← h30, Polynomial.coeff_map]; rfl
  have h34 : NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq3 c' (W₂.coeff (d + 1)) ≠ 0 := by
    rw [hℓ, Ne, Polynomial.leadingCoeff_eq_zero, EmbeddingLike.map_eq_zero_iff]
    rintro rfl
    simp at hd
  obtain ⟨h35, h36, h37⟩ : ∃ h35 : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ), h35.map
          (NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq3 c').toRingHom =
        optionEquivLeft F (Fin s) (NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq2 μ (pderiv (Sum.inr none) V)) ∧
          NatDegreeLeAndBounded2Coeff (2 * (V.totalDegree + 1 + V.support.card) + 2 *
              (V.totalDegree + 1 + V.support.card) * G^[2] g) h35 :=
    ⟨NSFieldAlgebraMv.NSAevalElimEq2.optionEquivLeft2 (NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq μ (pderiv (Sum.inr
        (Sum.inr none)) x9)),
      by rw [NSFieldAlgebraMv.NSAevalElimEq2.optionEquiv_map_aevalElim_mvPolynomial, NSFieldAlgebraMv.NSAevalElimEq2.aevalElim_eq_aevalElim,
           ← NSFieldAlgebraMv.NSAevalElimEq2.pderiv_aevalElim_eq_aevalElim, x10],
      NSFieldAlgebraMv.NSAevalElimEq2.natDegree_optionEquiv (h26
          (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mul_pderiv2 x11 _))⟩
  have hA : ∀ l, ∃ p3 : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      p3.map (NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq3 c').toRingHom =
        optionEquivLeft F (Fin s) (NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq2 μ (-pderiv (Sum.inl l) V)) ∧
          NatDegreeLeAndBounded2Coeff (2 * (V.totalDegree + 1 + V.support.card) + 2 *
              (V.totalDegree + 1 + V.support.card) * G^[2] g) p3 := fun l =>
    ⟨NSFieldAlgebraMv.NSAevalElimEq2.optionEquivLeft2 (NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq μ (-pderiv (Sum.inr
        (Sum.inl l)) x9)),
      by rw [NSFieldAlgebraMv.NSAevalElimEq2.optionEquiv_map_aevalElim_mvPolynomial, NSFieldAlgebraMv.NSAevalElimEq2.aevalElim_eq_aevalElim,
           map_neg, ← NSFieldAlgebraMv.NSAevalElimEq2.pderiv_aevalElim_eq_aevalElim, x10],
      NSFieldAlgebraMv.NSAevalElimEq2.natDegree_optionEquiv (h26
          (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_sub
              (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mul_pderiv2 x11 _)))⟩
  choose p3 h38 x12 using hA
  have he := NSFieldAlgebraMv.NSAevalElimEq2.field_algebraMap_comp_eq c' (x ∘ e)
  have h39 : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K),
      field8 (algebraMap F K ∘ c') (x ∘ e) y q =
        (q.map (NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq3 c').toRingHom).eval₂ (aeval (x ∘
            e)).toRingHom y := by
    intro q y
    rw [field8, Polynomial.eval₂_map, ← he]
  have hsum : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K)
      (D : ℕ), (q.map (NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq3 c').toRingHom).natDegree ≤ D →
        ∑ k ∈ Finset.range (D + 1), field3 (algebraMap F K ∘ c') (x ∘ e) (q.coeff k) * y ^ k
            =
          field8 (algebraMap F K ∘ c') (x ∘ e) y q := by
    intro q y D hD
    rw [h39, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hD)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he, Polynomial.coeff_map]
    rfl
  have h40 : field3 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ≠ 0 := by
    rw [he]
    exact fun h => h34 (hind (h.trans (map_zero _).symm))
  have h41 : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ))
      (D : ℕ), (q.map (NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq3 c').toRingHom).natDegree ≤ D →
        field8 (algebraMap F K ∘ c') (x ∘ e)
            (field3 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * x6)
          (NSFieldAlgebraMv.NSAevalElimEq2.rescaleBy (W₂.coeff (d + 1)) D q) =
        field3 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ^ D * field8
            (algebraMap F K ∘ c')
            (x ∘ e) x6 q := by
    intro q D hD
    rw [field8, NSFieldAlgebraMv.NSAevalElimEq2.rescaleBy_eval₂_mul_eq, hsum q x6 D hD]
  have h42 : field8 (algebraMap F K ∘ c') (x ∘ e) x6 h35 =
      aeval (NSFieldAlgebraMv.elimEqGt2 μ x (x ∘ e)) (pderiv (Sum.inr none) V) := by
    rw [h39, h36, NSFieldAlgebraMv.NSAevalElimEq2.optionEquivLeft_fin_eval₂_aeval_toRingHom_eq, h15]
  have hAv : ∀ l, field8 (algebraMap F K ∘ c') (x ∘ e) x6 (p3 l) =
      -aeval (NSFieldAlgebraMv.elimEqGt2 μ x (x ∘ e)) (pderiv (Sum.inl l) V) := by
    intro l
    rw [h39, h38, NSFieldAlgebraMv.NSAevalElimEq2.optionEquivLeft_fin_eval₂_aeval_toRingHom_eq, h15, map_neg]
  have h43 : field8 (algebraMap F K ∘ c') (x ∘ e) x6 W₂ = 0 := by
    rw [h39, h30, NSFieldAlgebraMv.NSAevalElimEq2.optionEquivLeft_fin_eval₂_aeval_toRingHom_eq]
    exact h18
  have h44 : (NSFieldAlgebraMv.NSAevalElimEq2.rescaleBy (W₂.coeff (d + 1)) d W₂).degree < ↑(d + 1) :=
    Polynomial.degree_le_natDegree.trans_lt
        (by exact_mod_cast Nat.lt_succ_of_le
              (NSFieldAlgebraMv.NSAevalElimEq2.rescaleBy_natDegree_le _ d W₂))
  have h45 : (Polynomial.X ^ (d + 1) + NSFieldAlgebraMv.NSAevalElimEq2.rescaleBy (W₂.coeff (d + 1)) d
      W₂).degree = ↑(d + 1) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
        Polynomial.degree_X_pow]
  have f3 : field8 (algebraMap F K ∘ c') (x ∘ e)
      (field3 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * x6)
      (Polynomial.X ^ (d + 1) + NSFieldAlgebraMv.NSAevalElimEq2.rescaleBy (W₂.coeff (d + 1)) d W₂) = 0 := by
    have h1 := hsum W₂ x6 (d + 1) (by rw [h30, hQ₂])
    rw [h43, Finset.sum_range_succ] at h1
    rw [field8, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
        NSFieldAlgebraMv.NSAevalElimEq2.rescaleBy_eval₂_mul_eq]
    linear_combination (field3 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1))) ^ d * h1
  have hθ : field3 (algebraMap F K ∘ c') x (rename (Sum.map id e) (W₂.coeff (d + 1)) *
      ∑ l, C (μ l : ℤ) * X (Sum.inr l)) =
          field3 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * x6 := by
    rw [map_mul, map_sum, h14]
    congr 1
    · simp [field3, eval₂_rename, Sum.elim_comp_map]
    · simp [field3]
  have hBD : (h35.map (NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq3 c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) + 2 *
          (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    Polynomial.natDegree_map_le.trans (h37.1.trans (Nat.le_add_right _ _))
  have hAD : ∀ l, ((p3 l).map (NSFieldAlgebraMv.NSAevalElimEq2.aevalElimEq3 c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) + 2 *
          (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    fun l => Polynomial.natDegree_map_le.trans ((x12 l).1.trans (Nat.le_add_right _ _))
  have hg : ∀ {i j u v : ℕ}, i + 1 = j → u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[j] g :=
    fun hij hu fn94 => hij ▸ (hB _).symm ▸ NSFieldAlgebraMv.FieldNumberFieldField.fn166 hG hu fn94
  have hfin : ∀ {i u : ℕ}, u ≤ G^[i] g → i ≤ 9 → u ≤ G' g :=
      fun hu hi => (hu.trans (hmono hi)).trans (h6.2 g)
  have h46 : V.support.card ≤ G^[3] g := by
    refine (NSFieldAlgebraMv.NSAevalElimEq2.card_le_totalDegree_add V).trans ?_
    rw [hB 2]
    refine le_trans ?_ (NSFieldAlgebraMv.FieldNumberFieldField.add_pow_mul_add_le hG _)
    calc (V.totalDegree + 1) ^ card (ι ⊕ Option (Fin s)) ≤
          (G^[2] g + 2) ^ card (ι ⊕ Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have h47 : V₂.support.card ≤ G^[3] g := by
    refine (NSFieldAlgebraMv.NSAevalElimEq2.card_le_totalDegree_add V₂).trans ?_
    rw [hB 2]
    refine le_trans ?_ (NSFieldAlgebraMv.FieldNumberFieldField.add_pow_mul_add_le hG _)
    calc (V₂.totalDegree + 1) ^ card (Option (Fin s)) ≤ (G^[2] g + 2) ^ card (Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have h23 : G^[2] g ≤ G^[3] g := hmono (by norm_num)
  have h48 : G^[2] g ≤ G^[4] g := hmono (by norm_num)
  have hn₁ : V.totalDegree + 1 + V.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (h10.trans h23) h46
    omega
  have hn₂ : V₂.totalDegree + 1 + V₂.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (h24.trans h23) h47
    omega
  set n₁ := V.totalDegree + 1 + V.support.card with x13
  set n₂ := V₂.totalDegree + 1 + V₂.support.card with x14
  have hm₁ : 2 * n₁ + 2 * n₁ * G^[2] g ≤ G^[6] g := by
    have h5 := hg (by norm_num : 4 + 1 = 5) hn₁ hn₁
    have x15 := hg (by norm_num : 5 + 1 = 6) (u := 2 * n₁) (v := G^[2] g) (by omega)
        (hmono (by norm_num))
    omega
  have hD : 2 * n₁ + 2 * n₁ * G^[2] g + n₂ ≤ G^[7] g := by
    have := hg (by norm_num : 6 + 1 = 7) hm₁ (hn₂.trans (hmono (by norm_num)))
    omega
  set D := 2 * n₁ + 2 * n₁ * G^[2] g + n₂ with h49
  have h50 : D + D + D * D ≤ G' g := hfin (i := 8)
      (by have := hg (by norm_num : 7 + 1 = 8) hD hD; omega)
    (by norm_num)
  have b1 : Bounded2 D (W₂.coeff (d + 1)) := NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4
      (by omega) (h33.2 (d + 1))
  refine ⟨γ ⊕ (V.support ⊕ V₂.support), inferInstance, c', Sum.inl,
    rename (Sum.map id e) (W₂.coeff (d + 1)) * ∑ l, C (μ l : ℤ) * X (Sum.inr l),
    Polynomial.X ^ (d + 1) + NSFieldAlgebraMv.NSAevalElimEq2.rescaleBy (W₂.coeff (d + 1)) d W₂,
    NSFieldAlgebraMv.NSAevalElimEq2.rescaleBy (W₂.coeff (d + 1)) (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
      (V₂.totalDegree + 1 + V₂.support.card)) h35,
    fun l => NSFieldAlgebraMv.NSAevalElimEq2.rescaleBy (W₂.coeff (d + 1))
        (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
      (V₂.totalDegree + 1 + V₂.support.card)) (p3 l),
    ⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, Polynomial.monic_X_pow_add h44, ?_⟩
  rotate_left 6
  · dsimp only
    rw [hθ]
    refine ⟨f3, NSFieldAlgebraMv.NSAevalElimEq2.degreeLt_algebraMap_comp_field c' (x ∘ e) x6 _ (d + 1) _ h45 h34 h20,
        ?_, fun l => ?_⟩
    · rw [h41 h35 _ hBD, h42]
      exact mul_ne_zero (pow_ne_zero _ h40) x4
    · rw [h41 h35 _ hBD, h41 (p3 l) _ (hAD l), h42, hAv l, ← hxl l]
      ring
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h4 := hg (by norm_num : 3 + 1 = 4) h46 h47
    have h51 : g ≤ G^[4] g := hmono (i := 0) (by norm_num)
    have h5 := hg (by norm_num : 4 + 1 = 5) (hγ.trans h51) (v := V.support.card + V₂.support.card)
        (le_trans (by omega) h4)
    exact hfin (i := 5) (le_trans (by omega) h5) (by norm_num)
  · have hX : (1 : ℝ) ≤ 1 + S := by linarith
    have hcast : ∀ {i j : ℕ}, i ≤ j → ((G^[i] g : ℕ) : ℝ) * (1 + S) ≤
        ((G^[j] g : ℕ) : ℝ) * (1 + S) :=
      fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast hmono h) (by linarith)
    have hV4 : ∀ α, ht (V.coeff α) ≤ (G^[4] g : ℝ) * (1 + S) := fun α =>
      (x5 α).trans ((NSFieldAlgebraMv.FieldNumberFieldField.mul_one_add_le (u := G (G^[2] g)) (v := G (G^[2] g)) hX
          le_rfl).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hg (by norm_num : 3 + 1 = 4) (hB 2).ge
                                          (hB 2).ge)
          (by linarith)))
    have x16 : ∑ α : V.support, ht (V.coeff α) ≤
        ((V.support.card * G^[4] g : ℕ) : ℝ) * (1 + S) := by
      refine (Finset.sum_le_card_nsmul (Finset.univ : Finset V.support) (fun α => ht (V.coeff α)) _
        fun α _ => hV4 α).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      push_cast
      ring
    have h52 : ∀ β, ht (V₁.coeff β) ≤ (G^[7] g : ℝ) * (1 + S) := by
      intro β
      refine (h27 β).trans ((NSFieldAlgebraMv.FieldNumberFieldField.mul_one_add_le hX x16).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      have hu : G (n₁ + n₁ * G^[2] g) ≤ G^[6] g := by
        rw [hB 5]
        refine hG.1 ?_
        have := hg (by norm_num : 4 + 1 = 5) hn₁ h48
        omega
      have fn94 : V.support.card * G^[4] g ≤ G^[6] g := by
        have := hg (by norm_num : 4 + 1 = 5) (h46.trans (hmono (by norm_num))) (le_refl (G^[4] g))
        exact le_trans (by omega) (this.trans (hmono (by norm_num)))
      exact_mod_cast hg (by norm_num : 6 + 1 = 7) hu fn94
    have h53 : ∀ β, ht (V₂.coeff β) ≤ (G^[8] g : ℝ) * (1 + S) := by
      intro β
      refine (x3 (G^[2] g) F (Option (Fin s)) V₁ V₂ _ h29 h17 h22 h52 x7 x8
          β).trans
        ((NSFieldAlgebraMv.FieldNumberFieldField.mul_one_add_le (u := G (G^[2] g)) (v := G^[7] g) hX le_rfl).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      exact_mod_cast hg (by norm_num : 7 + 1 = 8) ((hB 2).ge.trans (hmono (by norm_num))) le_rfl
    have h54 : ((G^[8] g : ℕ) : ℝ) * (1 + S) ≤ G' g * (1 + S) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (hmono (by norm_num : 8 ≤ 9)).trans (h6.2 g))
          (by linarith)
    intro k
    rcases k with k | α | β
    · have h1 : ht (c k) ≤ S := Finset.single_le_sum (fun k _ => NSFieldAlgebraMv.FieldNumberFieldField.zero_le12 (c k))
          (Finset.mem_univ k)
      have h2 : 1 ≤ G^[8] g := by
        rw [hB 7]
        exact le_trans (by omega) (NSFieldAlgebraMv.FieldNumberFieldField.le89 hG (G^[7] g))
      have h2' : (1 : ℝ) ≤ G^[8] g := by exact_mod_cast h2
      refine le_trans ?_ h54
      show ht (c k) ≤ _
      have := mul_le_mul_of_nonneg_right h2' (by linarith : (0 : ℝ) ≤ 1 + S)
      linarith
    · exact (hV4 α).trans ((hcast (by norm_num : 4 ≤ 8)).trans h54)
    · exact (h53 β).trans h54
  · have arg18 : ∀ l ∈ (Finset.univ : Finset ι), Bounded2 (G^[2] g + 1)
        (C (μ l : ℤ) * X (Sum.inr l) : MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ ι) ℤ) :=
            fun l _ =>
      NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_mvPolynomial2
          (by simpa using (hμ l).trans (h9.trans Nat.lt_two_pow_self.le)))
          (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_one_mvPolynomial _)
    refine NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 ?_ (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_mul
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_rename2 (h33.2 (d + 1)) (Sum.map id e))
      (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_add_sum_mem2 Finset.univ _ arg18))
    rw [Finset.card_univ]
    have ha4 : card ι ≤ G^[4] g := hι.trans ((NSFieldAlgebraMv.FieldNumberFieldField.le46 hG g).trans (hmono (i := 1)
        (by norm_num)))
    have h5 := hg (by norm_num : 4 + 1 = 5) h48 ha4
    have x15 := hg (by norm_num : 5 + 1 = 6) (v := G^[2] g + 1 + card ι)
        (hn₂.trans (hmono (by norm_num))) (le_trans (by omega) h5)
    exact hfin (i := 6) (le_trans (by omega) x15) (by norm_num)
  · have h55 : d + 1 ≤ G^[2] g := hd ▸ (degreeOf_le_totalDegree V₂ none).trans h24
    refine NSFieldAlgebraMv.NSAevalElimEq2.natDegree6
        (NSFieldAlgebraMv.NSAevalElimEq2.natDegree_add_one_pow
      (NSFieldAlgebraMv.NSAevalElimEq2.natDegree_add_mul_rescaleBy (D := d) h33 (h33.2 (d + 1))) (by omega)) ?_
    have h5 := hg (by norm_num : 4 + 1 = 5) (u := d) (by omega) hn₂
    exact hfin (i := 5) (by omega) (by norm_num)
  · exact NSFieldAlgebraMv.NSAevalElimEq2.natDegree6
      (NSFieldAlgebraMv.NSAevalElimEq2.natDegree_add_mul_rescaleBy
          (NSFieldAlgebraMv.NSAevalElimEq2.natDegree6 h37 (by omega)) b1) h50
  · exact fun l => NSFieldAlgebraMv.NSAevalElimEq2.natDegree6
        (NSFieldAlgebraMv.NSAevalElimEq2.natDegree_add_mul_rescaleBy
        (NSFieldAlgebraMv.NSAevalElimEq2.natDegree6 (x12 l) (by omega)) b1) h50

end ExplicitBounds2.NS393.Zero4
