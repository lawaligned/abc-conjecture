import Arithmetic.ExplicitBounds.NSEq.MvPolynomialFinAbbrev

section

noncomputable section
namespace ExplicitBounds2.NSEq
open Polynomial
variable {s : ℕ}

private theorem le_pow11 {u : ℝ} (hu : 2 ≤ u) (N : ℕ) : (N : ℝ) ≤ u ^ N :=
  calc (N : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ u ^ N := by gcongr

private theorem eq272 {y a : algebraicClosureFractionRingAbbrev s} (hy : IsIntegral (mvPolynomialFinAbbrev s) y)
    (ha : aeval a (minpoly (mvPolynomialFinAbbrev s) y) = 0) :
    ∃ φ : algebraicClosureFractionRingAbbrev s ≃ₐ[fractionRingMvPolynomialAbbrev s] algebraicClosureFractionRingAbbrev s, φ y = a := by
  refine minpoly.exists_algEquiv_of_root' hy.tower_top.isAlgebraic ?_
  rwa [minpoly.isIntegrallyClosed_eq_field_fractions' (fractionRingMvPolynomialAbbrev s) hy, aeval_map_algebraMap]

private theorem minpoly_mvPolynomial_map_algebraMap (y : integralClosureMvPolynomialAlgebraicClosure s) :
    ∃ Z : Multiset (integralClosureMvPolynomialAlgebraicClosure s), (minpoly (mvPolynomialFinAbbrev s) y).map algebraMapMvPolynomialDef = (Z.map fun z => X - C z).prod ∧
      Multiset.card Z = (minpoly (mvPolynomialFinAbbrev s) y).natDegree ∧
      ∀ z ∈ Z, ∃ φ : algebraicClosureFractionRingAbbrev s ≃ₐ[fractionRingMvPolynomialAbbrev s] algebraicClosureFractionRingAbbrev s, φ (y : algebraicClosureFractionRingAbbrev s) = (z : algebraicClosureFractionRingAbbrev s) := by
  have h6 : IsIntegral (mvPolynomialFinAbbrev s) (y : algebraicClosureFractionRingAbbrev s) := y.2
  have h8 : minpoly (mvPolynomialFinAbbrev s) (y : algebraicClosureFractionRingAbbrev s) = minpoly (mvPolynomialFinAbbrev s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hqm : (minpoly (mvPolynomialFinAbbrev s) (y : algebraicClosureFractionRingAbbrev s)).Monic := minpoly.monic h6
  set p := (minpoly (mvPolynomialFinAbbrev s) (y : algebraicClosureFractionRingAbbrev s)).map (algebraMap (mvPolynomialFinAbbrev s) (algebraicClosureFractionRingAbbrev s)) with h9
  have hcard : Multiset.card p.roots = p.natDegree := splits_iff_card_roots.1 (IsAlgClosed.splits p)
  have h10 : ∀ a ∈ p.roots, aeval a (minpoly (mvPolynomialFinAbbrev s) (y : algebraicClosureFractionRingAbbrev s)) = 0 := fun a ha => by
    have h := (mem_roots'.1 ha).2
    rwa [IsRoot, h9, eval_map, ← aeval_def] at h
  have hint : ∀ a ∈ p.roots, IsIntegral (mvPolynomialFinAbbrev s) a := fun a ha =>
    ⟨_, hqm, by rw [← aeval_def]; exact h10 a ha⟩
  refine ⟨p.roots.attach.map fun a => ⟨a.1, hint a.1 a.2⟩, ?_, ?_, ?_⟩
  · apply Polynomial.map_injective (algebraMap (integralClosureMvPolynomialAlgebraicClosure s) (algebraicClosureFractionRingAbbrev s)) Subtype.val_injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← h8, Polynomial.map_multiset_prod,
      Multiset.map_map, Multiset.map_map, ← prod_multiset_X_sub_C_of_monic_of_roots_card_eq
        (hqm.map _) hcard, ← Multiset.attach_map_val' p.roots (fun a => X - C a)]
    congr 1
    exact Multiset.map_congr rfl fun a _ => by simp
  · rw [Multiset.card_map, Multiset.card_attach, hcard, h9, hqm.natDegree_map, h8]
  · intro z hz
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Multiset.mem_map.1 hz
    exact eq272 h6 (h10 a ha)

end ExplicitBounds2.NSEq

open Polynomial IntermediateField ExplicitBounds2.NSEq in
theorem ExplicitBounds2.NSEq.imp12 : ExplicitBounds2.NSEq.Imp10 := by
  intro Sec126 h8 h9 b N s K _ y hy hX hN hH
  obtain ⟨Z, h10, hZc, x2⟩ := minpoly_mvPolynomial_map_algebraMap y
  set q := minpoly (mvPolynomialFinAbbrev s) y with hq
  have h6 : IsIntegral (mvPolynomialFinAbbrev s) (y : algebraicClosureFractionRingAbbrev s) := y.2
  have hqm : q.Monic := minpoly.monic (integralClosure.isIntegral y)
  have hF : minpoly (fractionRingMvPolynomialAbbrev s) (y : algebraicClosureFractionRingAbbrev s) = q.map (algebraMap (mvPolynomialFinAbbrev s) (fractionRingMvPolynomialAbbrev s)) := by
    rw [hq, ← minpoly.algebraMap_eq Subtype.val_injective y]
    exact minpoly.isIntegrallyClosed_eq_field_fractions' (fractionRingMvPolynomialAbbrev s) h6
  have hK : minpoly (fractionRingMvPolynomialAbbrev s) (⟨y, hy⟩ : K) = q.map (algebraMap (mvPolynomialFinAbbrev s) (fractionRingMvPolynomialAbbrev s)) := by
    rw [← hF]
    exact (minpoly.algebraMap_eq (algebraMap K (algebraicClosureFractionRingAbbrev s)).injective ⟨y, hy⟩).symm
  have h11 : IsIntegral (fractionRingMvPolynomialAbbrev s) (⟨y, hy⟩ : K) := IsIntegral.of_finite _ _
  have h14 : q.natDegree ≤ N := by
    have h := minpoly.natDegree_le (A := fractionRingMvPolynomialAbbrev s) (⟨y, hy⟩ : K)
    rw [hK, hqm.natDegree_map] at h
    exact h.trans hN
  have h15 : ∀ z ∈ Z, RingHomOneLe h9 b z := by
    intro z hz
    obtain ⟨φ, hφ⟩ := x2 z hz
    have hint : IsIntegral (mvPolynomialFinAbbrev s) (φ (y : algebraicClosureFractionRingAbbrev s)) := hφ ▸ z.2
    have e : (⟨φ (y : algebraicClosureFractionRingAbbrev s), hint⟩ : integralClosureMvPolynomialAlgebraicClosure s) = z := Subtype.ext hφ
    exact e ▸ (Sec126 s h9 b b y y hX).2.2.2.2.2.2 φ hint hH
  have h16 : ∀ χ : integralClosureMvPolynomialAlgebraicClosure s →+* ℂ, (q.map algebraMapMvPolynomialDef).map χ = ((Z.map χ).map fun w => X - C w).prod := by
    intro χ
    rw [h10, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => by simp)
  have hu : ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ≤ h9 * r := fun r hr => by
    have : (2 : ℝ) ≤ h9 := by exact_mod_cast hX
    nlinarith
  have hbound : ∀ (χ : integralClosureMvPolynomialAlgebraicClosure s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (algebraMapMvPolynomialDef (MvPolynomial.X i))‖ ≤ r) →
      ∀ w ∈ Z.map χ, ‖w‖ ≤ ((h9 : ℝ) * r) ^ b := by
    intro χ r hr hχ w hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
    exact h15 z hz χ r hr hχ
  have hcoeff : ∀ k, RingHomOneLe h9 (N * b + N) (algebraMapMvPolynomialDef (q.coeff k)) := by
    intro k χ r hr hχ
    set P := ((Z.map χ).map fun w => X - C w).prod
    have h17 : P.natDegree = q.natDegree := by
      rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, hZc]
    have hu1 : 1 ≤ ((h9 : ℝ) * r) ^ b := one_le_pow₀ (by linarith [hu r hr])
    have h := coeff_le_of_roots_le (f := RingHom.id ℂ) k (monic_multiset_prod_of_monic _ _
      fun w _ => monic_X_sub_C w) (by rw [Polynomial.map_id]; exact IsAlgClosed.splits _)
      (by rw [Polynomial.map_id, roots_multiset_prod_X_sub_C]; exact hbound χ r hr hχ)
    rw [Polynomial.map_id, h17] at h
    rw [← coeff_map, ← coeff_map, h16]
    calc ‖P.coeff k‖ ≤ (((h9 : ℝ) * r) ^ b) ^ (q.natDegree - k) * q.natDegree.choose k := h
      _ ≤ (((h9 : ℝ) * r) ^ b) ^ N * ((h9 : ℝ) * r) ^ N := by
        refine mul_le_mul (pow_le_pow_right₀ hu1 ((Nat.sub_le _ _).trans h14)) ?_ (by positivity)
          (by positivity)
        calc (q.natDegree.choose k : ℝ) ≤ 2 ^ N := by
              exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos h14)
          _ ≤ ((h9 : ℝ) * r) ^ N := by gcongr; exact hu r hr
      _ = ((h9 : ℝ) * r) ^ (N * b + N) := by rw [← pow_mul, ← pow_add, mul_comm b]
  refine ⟨⟨h14.trans ?_, fun k => ?_⟩, h14, ?_, ?_⟩
  · exact (Nat.le_add_left N (N * b)).trans (Nat.le_mul_of_pos_left _ s.succ_pos)
  · have e : (s + 1) * (N * b + N) = N * b + N + s * (N * b + N) := by ring
    exact e ▸ (h8 h9 (N * b + N) s _ hX (hcoeff k)).2.2
  ·
    refine ⟨(Module.finrank (fractionRingMvPolynomialAbbrev s)⟮(⟨y, hy⟩ : K)⟯ K : mvPolynomialFinAbbrev s) * -q.nextCoeff, ?_, ?_⟩
    · rw [trace_eq_finrank_mul_minpoly_nextCoeff, hK,
        nextCoeff_map (IsFractionRing.injective (mvPolynomialFinAbbrev s) (fractionRingMvPolynomialAbbrev s)), map_mul, map_neg, map_natCast]
    intro χ r hr hχ
    have h18 : Module.finrank (fractionRingMvPolynomialAbbrev s)⟮(⟨y, hy⟩ : K)⟯ K * q.natDegree ≤ N := by
      have : Module.Free (fractionRingMvPolynomialAbbrev s) (fractionRingMvPolynomialAbbrev s)⟮(⟨y, hy⟩ : K)⟯ := Module.Free.of_divisionRing _ _
      have : Module.Free (fractionRingMvPolynomialAbbrev s)⟮(⟨y, hy⟩ : K)⟯ K := Module.Free.of_divisionRing _ _
      have := Module.finrank_mul_finrank (fractionRingMvPolynomialAbbrev s) (fractionRingMvPolynomialAbbrev s)⟮(⟨y, hy⟩ : K)⟯ K
      rw [IntermediateField.adjoin.finrank h11, hK, hqm.natDegree_map] at this
      rw [mul_comm, this]
      exact hN
    have hnext : χ (algebraMapMvPolynomialDef q.nextCoeff) = -(Z.map χ).sum := by
      rw [← nextCoeff_map_eq_of_isUnit_leadingCoeff algebraMapMvPolynomialDef (hqm.leadingCoeff ▸ isUnit_one),
        ← nextCoeff_map_eq_of_isUnit_leadingCoeff χ ((hqm.map algebraMapMvPolynomialDef).leadingCoeff ▸ isUnit_one),
        h16, multiset_prod_X_sub_C_nextCoeff]
    have hs : ‖(Z.map χ).sum‖ ≤ q.natDegree * ((h9 : ℝ) * r) ^ b := by
      refine (norm_multiset_sum_le _).trans ?_
      have := Multiset.sum_le_card_nsmul ((Z.map χ).map norm) _ fun t ht => by
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 ht
        exact hbound χ r hr hχ w hw
      simpa [hZc] using this
    simp only [map_mul, map_neg, map_natCast, hnext, neg_neg, norm_mul, Complex.norm_natCast]
    calc (Module.finrank (fractionRingMvPolynomialAbbrev s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ‖(Z.map χ).sum‖
        ≤ (Module.finrank (fractionRingMvPolynomialAbbrev s)⟮(⟨y, hy⟩ : K)⟯ K * q.natDegree : ℕ) * ((h9 : ℝ) * r) ^ b := by
          push_cast; rw [mul_assoc]; gcongr
      _ ≤ ((h9 : ℝ) * r) ^ N * ((h9 : ℝ) * r) ^ b := by
        gcongr
        exact (Nat.cast_le.2 h18).trans (le_pow11 (hu r hr) N)
      _ = ((h9 : ℝ) * r) ^ (b + N) := by rw [← pow_add, add_comm]
  ·
    by_cases hy0 : y = 0
    · have h0 : ∀ c, RingHomOneLe h9 c (0 : integralClosureMvPolynomialAlgebraicClosure s) := fun c χ r hr _ => by
        rw [map_zero, norm_zero]
        exact pow_nonneg (by linarith [hu r hr]) _
      exact ⟨0, 0, by simp, by simp [hy0], fun h => absurd hy0 h, by rw [map_zero]; exact h0 _,
        h0 _⟩
    have h19 : 0 < q.natDegree := minpoly.natDegree_pos (integralClosure.isIntegral y)
    refine ⟨q.coeff 0, -aeval y (divX q), ?_, ?_, fun _ h => ?_,
      (Sec126 s h9 (N * b + N) (2 * (N * b + N)) (algebraMapMvPolynomialDef (q.coeff 0)) y hX).1 (hcoeff 0) (by omega), ?_⟩
    · have e : ((aeval y (divX q) : integralClosureMvPolynomialAlgebraicClosure s) : algebraicClosureFractionRingAbbrev s) =
          K.val (aeval (⟨y, hy⟩ : K) ((divX q).map (algebraMap (mvPolynomialFinAbbrev s) (fractionRingMvPolynomialAbbrev s)))) := by
        rw [← aeval_algHom_apply, aeval_map_algebraMap]
        exact (aeval_algHom_apply (integralClosureMvPolynomialAlgebraicClosure s).val y _).symm
      exact neg_mem (e ▸ (aeval (⟨y, hy⟩ : K) _).2)
    · have h := congrArg (aeval y) (divX_mul_X_add q)
      rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C] at h
      linear_combination h
    · have h20 : IsIntegral (fractionRingMvPolynomialAbbrev s) (y : algebraicClosureFractionRingAbbrev s) := h6.tower_top
      have h1 := minpoly.coeff_zero_ne_zero h20 fun h' => hy0 (Subtype.ext h')
      rw [hF, coeff_map, h, map_zero] at h1
      exact h1 rfl
    intro χ r hr hχ
    have hsum : aeval y (divX q) =
        ∑ i ∈ Finset.range q.natDegree, algebraMapMvPolynomialDef (q.coeff (i + 1)) * y ^ i := by
      rw [aeval_eq_sum_range' (n := q.natDegree)
        (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_divX, Algebra.smul_def]
    rw [hsum, map_neg, map_sum, norm_neg]
    calc ‖∑ i ∈ Finset.range q.natDegree, χ (algebraMapMvPolynomialDef (q.coeff (i + 1)) * y ^ i)‖
        ≤ ∑ i ∈ Finset.range q.natDegree,
            ((h9 : ℝ) * r) ^ (N * b + N) * ((h9 : ℝ) * r) ^ (N * b) := by
          refine norm_sum_le_of_le _ fun i hi => ?_
          rw [map_mul, map_pow, norm_mul, norm_pow]
          refine mul_le_mul (hcoeff (i + 1) χ r hr hχ) ?_ (by positivity) (by positivity)
          calc ‖χ y‖ ^ i ≤ (((h9 : ℝ) * r) ^ b) ^ i := by gcongr; exact hH χ r hr hχ
            _ ≤ (((h9 : ℝ) * r) ^ b) ^ N := by
              gcongr
              · exact one_le_pow₀ (by linarith [hu r hr])
              · have := Finset.mem_range.1 hi; omega
            _ = ((h9 : ℝ) * r) ^ (N * b) := by rw [← pow_mul, mul_comm b]
      _ ≤ ((h9 : ℝ) * r) ^ N * (((h9 : ℝ) * r) ^ (N * b + N) * ((h9 : ℝ) * r) ^ (N * b)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        gcongr
        exact (Nat.cast_le.2 h14).trans (le_pow11 (hu r hr) N)
      _ = ((h9 : ℝ) * r) ^ (2 * (N * b + N)) := by rw [← pow_add, ← pow_add]; ring_nf
