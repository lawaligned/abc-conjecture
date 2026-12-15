import Arithmetic.ExplicitBounds.Curves.LogMaxOneNormMv
import Arithmetic.ExplicitBounds.Curves.LogMaxOnePow

noncomputable section

namespace ExplicitBounds2.Curves

open NumberField Polynomial Module CoreLib Arithmetic2 Arithmetic2.D

section
variable {F : Type} [Field F] [NumberField F]

private theorem card_infinitePlace_le_finrank2 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← Embeddings.card F ℂ]
  exact Fintype.card_le_of_surjective InfinitePlace.mk fun w => ⟨w.embedding, w.mk_embedding⟩

private theorem filter_eq_gt_add (w : InfinitePlace F) (u : F) (s : Finset ℕ) :
    (s.filter fun j : ℕ => w (u + j) < 1 / 2).card ≤ 1 := by
  refine Finset.card_le_one.2 fun j₁ h₁ j₂ h₂ => ?_
  rw [Finset.mem_filter, ← w.norm_embedding_eq] at h₁ h₂
  have h : |(j₁ : ℝ) - j₂| < 1 := by
    have e : (((j₁ : ℝ) - j₂ : ℝ) : ℂ) = w.embedding (u + j₁) - w.embedding (u + j₂) := by
      simp
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
    exact (norm_sub_le _ _).trans_lt (by linarith [h₁.2, h₂.2])
  rcases abs_sub_lt_iff.1 h with ⟨h1, h2⟩
  have mulPowLe2 : j₁ < j₂ + 1 := by exact_mod_cast (by linarith : (j₁ : ℝ) < j₂ + 1)
  have mulPow2 : j₂ < j₁ + 1 := by exact_mod_cast (by linarith : (j₂ : ℝ) < j₁ + 1)
  omega

theorem aux74 (u : F) (q : F[X]) (hq : q ≠ 0) :
    ∃ j : ℕ, j ≤ finrank ℚ F + q.natDegree ∧ q.eval (-(j : F)) ≠ 0 ∧
      ∀ w : InfinitePlace F, 1 / 2 ≤ w (u + j) := by
  classical
  set S := Finset.range (finrank ℚ F + q.natDegree + 1)
  set B₁ := Finset.univ.biUnion fun w : InfinitePlace F => S.filter fun j : ℕ => w (u + j) < 1 / 2
  set B₂ := S.filter fun j : ℕ => q.eval (-(j : F)) = 0
  have h₁ : B₁.card ≤ finrank ℚ F :=
    (Finset.card_biUnion_le_card_mul _ _ 1 fun w _ => filter_eq_gt_add w u S).trans <| by
      simpa using card_infinitePlace_le_finrank2 (F := F)
  have h₂ : B₂.card ≤ q.natDegree := by
    refine le_trans ?_ ((Multiset.toFinset_card_le q.roots).trans (card_roots' q))
    refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : F)) (fun j hj => ?_) fun _ _ _ _ h => ?_
    · simpa [B₂, mem_roots hq] using (Finset.mem_filter.1 hj).2
    · simpa using h
  obtain ⟨j, x2, h6⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₂) (t := S) <| by
    rw [Finset.card_range]
    exact (Finset.card_union_le _ _).trans_lt (by omega)
  rw [Finset.mem_union, not_or] at h6
  refine ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 x2),
    fun h0 => h6.2 (Finset.mem_filter.2 ⟨x2, h0⟩), fun w => not_lt.1 fun hlt => ?_⟩
  exact h6.1 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨x2, hlt⟩⟩)

theorem le_mulAdd_mul_one {a N d : ℕ} (hd : finrank ℚ F = d)
    {finBoolCubeAdd : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MonicNatDegree_eqNatDegree a N finBoolCubeAdd) {L : ℝ} (hL : 0 ≤ L)
    (h6 : ∀ i e, Real.log (max 1 (house (((finBoolCubeAdd.coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (hDL : ∀ i e, Real.log (max 1 (house ((((derivative finBoolCubeAdd).coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (h8 : MvPolynomial.eval ![0, 1] (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd))) ≠ 0)
    {t : F} (hz : MvPolynomial.eval ![1, t] (eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd))) =
      0)
    (hw : ∀ w : InfinitePlace F, w t ≤ 2) : AbcStatement2.ht t ≤ mulAddOnePowMul a N d * (1 + L) +
      Real.log 2 := by
  have h9 : MvPolynomial.map (algebraMap (𝓞 F) F) (normMvPolynomialFinTheoremCommRing finBoolCubeAdd (derivative finBoolCubeAdd)) =
      eq52 (mapAlgebraMapAbbrev finBoolCubeAdd) (derivative (mapAlgebraMapAbbrev finBoolCubeAdd)) := by
    rw [derivative_map]
    exact ExplicitBounds2.norm_eq_norm_map (MvPolynomial.map (algebraMap (𝓞 F) F)) hG.monic (derivative finBoolCubeAdd)
  have h10 := derivative_isHomogeneous_mul_sub (covec_mapAlgebra_finBool hG)
  have hh : (normMvPolynomialFinTheoremCommRing finBoolCubeAdd (derivative finBoolCubeAdd)).IsHomogeneous (N * (a * (N - 1))) :=
    isHomogeneous RingOfIntegers.coe_injective (by rw [h9]; exact h10)
  set P := MvPolynomial.aeval (![1, X] : Fin 2 → (𝓞 F)[X]) (normMvPolynomialFinTheoremCommRing finBoolCubeAdd (derivative finBoolCubeAdd))
  have h11 : Polynomial.aeval t P = 0 := by rw [aeval_one_fin_imp_eq_eval_one, h9]; exact hz
  have htop : P.coeff (N * (a * (N - 1))) ≠ 0 := by
    intro h0
    apply h8
    rw [eval_zero_one_eq_aevalOne_coeff h10, ← h9, ← aevalOne_map_eq_aevalOne_map, coeff_map]
    exact (congrArg (algebraMap (𝓞 F) F) h0).trans (map_zero _)
  have hc0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun h => htop (by rw [h, coeff_zero])
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul P t h11)
  rw [Algebra.smul_def] at hy
  have hlc : NSFactPrimeField.logMaxOne P.leadingCoeff ≤ mulAddOnePowMul a N d * (1 + L) := by
    obtain h | ⟨e, he⟩ := aeval_one_fin_imp_coeff_eq_zero hh P.natDegree
    · exact absurd h hc0
    · unfold NSFactPrimeField.logMaxOne
      rw [leadingCoeff, show P.coeff P.natDegree = _ from he]
      exact log_max_one_normMv a N d F hd finBoolCubeAdd (derivative finBoolCubeAdd) L hL hG
        ((natDegree_derivative_le _).trans (by rw [hG.natDegree_eq]; omega))
        (fun i => (derivative_coeff_isHomogeneous_mul_sub_one_sub hG i).totalDegree_le.trans
          ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))) h6 hDL e
  linarith [le_logMax_add_log hc0 hy hw]

end

end ExplicitBounds2.Curves
