import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa2
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Matrix Finset

variable {R : Type} [CommRing R] {n s : ℕ}

theorem strictMono2 (I : Fin (n.choose s)) : StrictMono (fn207 n s I) := by
  unfold fn207
  exact (Finset.orderEmbOfFin _ _).strictMono

theorem range_eq_equivFin_symm_one (I : Fin (n.choose s)) :
    Set.range (fn207 n s I) = (((equivFinOfCardEqCard_finset_lenCard_fin n s).symm I).1 : Set (Fin n)) := by
  unfold fn207
  exact Finset.range_orderEmbOfFin _ _

theorem fin_prod_mul_submatrix (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
  rw [← det_transpose, transpose_mul, det_apply']
  simp only [mul_apply, transpose_apply, prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← det_transpose, det_apply', mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [transpose_apply, submatrix_apply, id, prod_mul_distrib]
  ring

theorem submatrix_det_eq_zero (B : Matrix (Fin n) (Fin s) R)
    {r : Fin s → Fin n} (h : ¬ Function.Injective r) : (B.submatrix r id).det = 0 := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, h6⟩ := h
  exact det_zero_of_row_eq h6 (by funext k; simp [hij])

theorem sum_perm_fin_prod (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R)
    (f : Fin s → Fin n) :
    ∑ σ : Equiv.Perm (Fin s), (∏ i, A i (f (σ i))) * (B.submatrix (f ∘ σ) id).det =
      (A.submatrix id f).det * (B.submatrix f id).det := by
  have hs : ∀ σ : Equiv.Perm (Fin s), (B.submatrix (f ∘ σ) id).det =
      Equiv.Perm.sign σ * (B.submatrix f id).det := by
    intro σ
    rw [← det_permute σ (B.submatrix f id), submatrix_submatrix]
    rfl
  have hA : (A.submatrix id f).det =
      ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A i (f (σ i)) := by
    rw [← det_transpose, det_apply']
    rfl
  simp only [hs]
  rw [hA, sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

theorem injective_fin_perm_fin :
    Function.Injective (fun p : Fin (n.choose s) × Equiv.Perm (Fin s) => fn207 n s p.1 ∘ p.2) := by
  rintro ⟨I, σ⟩ ⟨J, τ⟩ h
  simp only at h
  have hr : Set.range (fn207 n s I) = Set.range (fn207 n s J) := by
    rw [← σ.surjective.range_comp (fn207 n s I), ← τ.surjective.range_comp (fn207 n s J), h]
  have hIJ : I = J := by
    apply (equivFinOfCardEqCard_finset_lenCard_fin n s).symm.injective
    rw [range_eq_equivFin_symm_one, range_eq_equivFin_symm_one] at hr
    exact Subtype.ext (by exact_mod_cast hr)
  subst hIJ
  have hst : σ = τ := by
    ext i
    have hi := congrFun h i
    simp only [Function.comp] at hi
    exact congrArg Fin.val ((strictMono2 I).injective hi)
  subst hst
  rfl

theorem one_comp_eq {r : Fin s → Fin n} (hr : Function.Injective r) :
    ∃ p : Fin (n.choose s) × Equiv.Perm (Fin s), fn207 n s p.1 ∘ p.2 = r := by
  classical
  have hc : (Finset.univ.image r).card = s := by
    rw [card_image_of_injective _ hr, card_univ, Fintype.card_fin]
  obtain ⟨I, hI⟩ : ∃ I, (equivFinOfCardEqCard_finset_lenCard_fin n s).symm I = ⟨Finset.univ.image r, hc⟩ :=
    ⟨_, Equiv.symm_apply_apply _ _⟩
  have hmem : ∀ i, ∃ j, fn207 n s I j = r i := by
    intro i
    have hri : r i ∈ Set.range (fn207 n s I) := by
      rw [range_eq_equivFin_symm_one, hI]
      simp
    exact hri
  choose τ hτ using hmem
  have hτi : Function.Injective τ := by
    intro i j hij
    apply hr
    rw [← hτ i, ← hτ j, hij]
  exact ⟨(I, Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτi)), funext fun i => hτ i⟩

theorem mul_det_eq_sum (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ I : Fin (n.choose s),
      (A.submatrix id (fn207 n s I)).det * (B.submatrix (fn207 n s I) id).det := by
  rw [fin_prod_mul_submatrix]
  symm
  calc ∑ I : Fin (n.choose s),
        (A.submatrix id (fn207 n s I)).det * (B.submatrix (fn207 n s I) id).det
      = ∑ I : Fin (n.choose s), ∑ σ : Equiv.Perm (Fin s),
          (∏ i, A i ((fn207 n s I ∘ σ) i)) * (B.submatrix (fn207 n s I ∘ σ) id).det := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← sum_perm_fin_prod A B (fn207 n s I)]
        rfl
    _ = ∑ p : Fin (n.choose s) × Equiv.Perm (Fin s),
          (∏ i, A i ((fn207 n s p.1 ∘ p.2) i)) * (B.submatrix (fn207 n s p.1 ∘ p.2) id).det := by
        rw [Fintype.sum_prod_type]
    _ = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
        refine Fintype.sum_of_injective _ injective_fin_perm_fin _ _ (fun r hr => ?_) (fun p => rfl)
        by_cases hi : Function.Injective r
        · obtain ⟨p, hp⟩ := one_comp_eq hi
          exact absurd ⟨p, hp⟩ hr
        · rw [submatrix_det_eq_zero B hi, mul_zero]

theorem submatrixDet_mul_eq_submatrixDet (M N : Matrix (Fin n) (Fin n) R) :
    submatrixDetDef s (M * N) = submatrixDetDef s M * submatrixDetDef s N := by
  ext I J
  simp only [submatrixDetDef, mul_apply]
  rw [submatrix_mul M N _ id _ Function.bijective_id, mul_det_eq_sum]
  simp only [submatrix_submatrix, Function.comp_id, Function.id_comp]

theorem submatrixDet_one_matrix_fin : submatrixDetDef s (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  classical
  ext I J
  simp only [submatrixDetDef]
  by_cases h : I = J
  · subst h
    have h1 : (1 : Matrix (Fin n) (Fin n) R).submatrix (fn207 n s I) (fn207 n s I) = 1 := by
      ext a b
      simp [one_apply, (strictMono2 I).injective.eq_iff]
    rw [h1, det_one, one_apply_eq]
  · rw [one_apply_ne h]
    have hsub : ¬ Set.range (fn207 n s I) ⊆ Set.range (fn207 n s J) := by
      intro hs
      rw [range_eq_equivFin_symm_one, range_eq_equivFin_symm_one, Finset.coe_subset] at hs
      apply h
      apply (equivFinOfCardEqCard_finset_lenCard_fin n s).symm.injective
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hs
        (((equivFinOfCardEqCard_finset_lenCard_fin n s).symm J).2.trans ((equivFinOfCardEqCard_finset_lenCard_fin n s).symm I).2.symm).le)
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.not_subset.mp hsub
    apply det_eq_zero_of_row_eq_zero a
    intro b
    simp only [submatrix_apply]
    exact one_apply_ne fun hab => ha ⟨b, hab.symm⟩

theorem mul_eq_mul11 (M : Matrix (Fin n) (Fin n) R) (u : Fin s → Fin n → R) :
    fn44 (fun b => M *ᵥ u b) = submatrixDetDef s M *ᵥ fn44 u := by
  funext I
  have key : fn44 (fun b => M *ᵥ u b) I =
      (M.submatrix (fn207 n s I) id * Matrix.of fun i b => u b i).det := by
    simp only [fn44]
    congr 1
  rw [key, mul_det_eq_sum]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [submatrixDetDef, fn44, submatrix_submatrix, Function.comp_id, Function.id_comp]
  rfl

theorem commRing11 : CommRingMatrixFin := fun _ _ _ _ M N =>
  ⟨submatrixDet_mul_eq_submatrixDet M N, submatrixDet_one_matrix_fin, fun u => mul_eq_mul11 M u⟩

end ExplicitBounds2.SubspaceTheorem2
