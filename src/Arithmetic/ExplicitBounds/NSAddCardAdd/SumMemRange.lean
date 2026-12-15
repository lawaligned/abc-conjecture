import Arithmetic.ExplicitBounds.NSAddCardAdd.Bounded2AndNatDegree

noncomputable section
namespace ExplicitBounds2.NSAddCardAdd.NSAddLePow2

open MvPolynomial NumberField _root_.AbcStatement2
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

theorem le133 (hG : Arithmetic2.V.EffectiveForm.And3 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ (b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem add_pow_le11 (hG : Arithmetic2.V.EffectiveForm.And3 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

theorem pow_le_pow3 (hG : Arithmetic2.V.EffectiveForm.And3 G) {i j : ℕ} (b : ℕ) (h : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (le133 hG b) h

theorem add_le_pow_and (hG : Arithmetic2.V.EffectiveForm.And3 G) {x y i j m b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i < m) (hj : j < m) : x + y ≤ G^[m] b ∧ x * y ≤ G^[m] b := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hx' := hx.trans (pow_le_pow3 hG b (Nat.lt_succ_iff.mp hi))
  have hy' := hy.trans (pow_le_pow3 hG b (Nat.lt_succ_iff.mp hj))
  have h2 := add_pow_le11 hG (G^[m] b)
  rw [Function.iterate_succ_apply']
  constructor <;> nlinarith

end Bounds

section Struct23
variable {ι : Type}

theorem sum_mem_coeff_add_natAbs (P Q : MvPolynomial ι ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by simp [notMem_support_iff.mp ha]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by simp [notMem_support_iff.mp ha]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem sum_mem_sum_mem {κ : Type} (s : Finset κ) (P : κ → MvPolynomial ι ℤ) :
    ∑ a ∈ (∑ i ∈ s, P i).support, ((∑ i ∈ s, P i).coeff a).natAbs ≤
      ∑ i ∈ s, ∑ a ∈ (P i).support, ((P i).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (sum_mem_coeff_add_natAbs _ _).trans (Nat.add_le_add_left ih _)

theorem sum_mem_monomial_support (a : ι →₀ ℕ) (m : ℤ) :
    ∑ b ∈ (monomial a m).support, ((monomial a m).coeff b).natAbs ≤ m.natAbs := by
  classical
  rw [support_monomial]
  split_ifs <;> simp

theorem sum_mem_rename_some (P : MvPolynomial ι ℤ) (k : ℕ) :
    ∑ a ∈ (rename some P * X none ^ k).support, ((rename some P * X none ^ k).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  have h : rename some P * X none ^ k =
      ∑ a ∈ P.support, monomial (Finsupp.mapDomain some a + Finsupp.single none k) (P.coeff a) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, rename_monomial, Finset.sum_mul, X_pow_eq_monomial, monomial_mul_monomial,
      mul_one]
  rw [h]
  exact (sum_mem_sum_mem _ _).trans
    (Finset.sum_le_sum fun a _ => sum_mem_monomial_support _ _)

theorem bounded2_rename_some {g : ℕ} {P : MvPolynomial ι ℤ} (h : Arithmetic2.V.EffectiveForm.Bounded2 g P) :
    Arithmetic2.V.EffectiveForm.Bounded2 g (rename some P) := by
  refine ⟨(totalDegree_rename_le _ _).trans h.1, le_trans ?_ h.2⟩
  simpa using sum_mem_rename_some P 0

def sumMemRange9 (g : ℕ) (q : Polynomial (MvPolynomial ι ℤ)) : MvPolynomial (Option ι) ℤ :=
  ∑ k ∈ Finset.range (g + 1), rename some (q.coeff k) * X none ^ k

theorem bounded2_mul_sumMem {g : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (h : Arithmetic2.V.EffectiveForm.NatDegreeLeAndBounded2Coeff g q) :
    Arithmetic2.V.EffectiveForm.Bounded2 (2 * g) (sumMemRange9 g q) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_), ?_⟩
  · have hk' : k ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc (rename some (q.coeff k) * X none ^ k).totalDegree
        ≤ (rename some (q.coeff k)).totalDegree +
            (X (none : Option ι) ^ k : MvPolynomial _ ℤ).totalDegree :=
          totalDegree_mul _ _
      _ ≤ g + k :=
          Nat.add_le_add ((totalDegree_rename_le _ _).trans (h.2 k).1) (by rw [totalDegree_X_pow])
      _ ≤ 2 * g := by omega
  · calc _ ≤ ∑ k ∈ Finset.range (g + 1),
          ∑ a ∈ (rename some (q.coeff k) * X none ^ k).support,
            ((rename some (q.coeff k) * X none ^ k).coeff a).natAbs := sum_mem_sum_mem _ _
      _ ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g :=
          Finset.sum_le_sum fun k _ => (sum_mem_rename_some _ _).trans (h.2 k).2
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)
      _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

variable {γ F : Type} [Field F]

theorem aeval_eq_gt_elim_rename_some_eq (c : γ → F) (t : ι → F) (ϑ : F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (fun o : Option (γ ⊕ ι) => o.elim ϑ (Sum.elim c t)) (rename some P) =
      field3 c t P := by
  rw [aeval_rename, aeval_eq_eval₂Hom, algebraMap_int_eq]
  rfl

theorem aeval_option_eq_gt (c : γ → F) (t : ι → F) (ϑ : F) {g : ℕ}
    {q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h : q.natDegree ≤ g) :
    aeval (fun o : Option (γ ⊕ ι) => o.elim ϑ (Sum.elim c t)) (sumMemRange9 g q) =
      field8 c t ϑ q := by
  rw [field8, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le h), sumMemRange9,
      map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, aeval_eq_gt_elim_rename_some_eq, aeval_X]
  rfl

end Struct23
section Growth
variable {ι : Type}

theorem bounded2_5 {g g' : ℕ} {P : MvPolynomial ι ℤ} (hg : g ≤ g') (h : Arithmetic2.V.EffectiveForm.Bounded2 g P) :
    Arithmetic2.V.EffectiveForm.Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem natDegree7 {g g' : ℕ} {q : Polynomial (MvPolynomial ι ℤ)} (hg : g ≤ g')
    (h : Arithmetic2.V.EffectiveForm.NatDegreeLeAndBounded2Coeff g q) : Arithmetic2.V.EffectiveForm.NatDegreeLeAndBounded2Coeff g' q :=
  ⟨h.1.trans hg, fun k => bounded2_5 hg (h.2 k)⟩

theorem boundedAnd2 {γ ζ φ : Type} {g g' : ℕ} {𝒜 : MvPolynomialPolynomialMvPolynomial γ ι ζ φ} (hg : g ≤ g')
    (h : Bounded2AndNatDegree g 𝒜) : Bounded2AndNatDegree g' 𝒜 :=
  ⟨bounded2_5 hg h.1, natDegree7 hg h.2.1, fun f i => natDegree7 hg (h.2.2.1 f i),
    fun f => natDegree7 hg (h.2.2.2 f)⟩

end Growth

theorem field_div_field_le_mul_one_add {G : ℕ → ℕ} (quot : Arithmetic2.V.EffectiveForm.FieldNumberFieldFintypeImpQuotOfSize G) {γ ι F : Type} [Fintype γ]
    [Fintype ι] [Field F] [NumberField F] {g : ℕ} {J : ℝ} (tendstoAtTop : 1 ≤ J) {D : MvPolynomial (γ ⊕ ι) ℤ}
    {q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (b1 : Arithmetic2.V.EffectiveForm.Bounded2 g D)
    (hq : Arithmetic2.V.EffectiveForm.NatDegreeLeAndBounded2Coeff g q)
    {c : γ → F} {t : ι → F} {ϑ : F} (hc : ∀ j, ht (c j) ≤ g * J) (ht' : ∀ l, ht (t l) ≤ g * J)
    (h6 : ht ϑ ≤ g * J) (hD : field3 c t D ≠ 0) :
    ht (field8 c t ϑ q / field3 c t D) ≤
      ((G (2 * g) * (1 + card (Option (γ ⊕ ι)) * g) : ℕ) : ℝ) * J := by
  have hx : Arithmetic2.V.EffectiveForm.QuotOfSize (2 * g) (fun o : Option (γ ⊕ ι) => o.elim ϑ (Sum.elim c t))
      (field8 c t ϑ q / field3 c t D) := by
    refine ⟨sumMemRange9 g q, rename some D, bounded2_mul_sumMem hq,
      bounded2_5 (by omega) (bounded2_rename_some b1), ?_, ?_⟩
    · rwa [aeval_eq_gt_elim_rename_some_eq]
    · rw [aeval_eq_gt_elim_rename_some_eq, aeval_option_eq_gt c t ϑ hq.1, mul_div_cancel₀ _ hD]
  have hsum : ∑ o : Option (γ ⊕ ι), ht (o.elim ϑ (Sum.elim c t)) ≤
      card (Option (γ ⊕ ι)) * (g * J) := by
    calc ∑ o : Option (γ ⊕ ι), ht (o.elim ϑ (Sum.elim c t)) ≤ ∑ _o : Option (γ ⊕ ι), (g : ℝ) * J :=
          Finset.sum_le_sum fun o _ => by rcases o with _ | j | l; exacts [h6, hc j, ht' l]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h8 : (0 : ℝ) ≤ G (2 * g) := Nat.cast_nonneg _
  have h9 : 0 ≤ (card (Option (γ ⊕ ι)) : ℝ) * g * (J - 1) := by
    have : (0 : ℝ) ≤ J - 1 := by linarith
    positivity
  calc ht (field8 c t ϑ q / field3 c t D)
      ≤ G (2 * g) * (1 + ∑ o : Option (γ ⊕ ι), ht (o.elim ϑ (Sum.elim c t))) := quot _ _ _ _ _ hx
    _ ≤ G (2 * g) * (1 + card (Option (γ ⊕ ι)) * (g * J)) := by gcongr
    _ ≤ G (2 * g) * ((1 + card (Option (γ ⊕ ι)) * g) * J) := by gcongr; nlinarith
    _ = _ := by push_cast; ring

end ExplicitBounds2.NSAddCardAdd.NSAddLePow2
