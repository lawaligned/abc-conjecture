import Arithmetic.ExplicitBounds.NSGlobalSystemDegree.SubLogMul
import Arithmetic.CoreLib.NSAuxTruncLe.CastMatEqBinaryMonomialsOne
import Arithmetic.CoreLib.NSAbsLeBinary.AuxBinaryMonomialsAddOne

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSGlobalSystemDegree
open CoreLib CoreLib.GlobalSystem CoreLib.ProjLine MetricCone CoreLib.LatticeSystem.Sub CoreLib.Closed2

theorem add_one_le_aux {A : GlobalSystem} {k : ℕ} (E : Data2FinImpMatrixFin A k) (s : ℤ) (j : ℕ) (hk : 2 ≤ k)
    (hs : E.Pred49 ((s : ℚ), 1)) :
    E.fn138 (j + 1) ≤ aux23 (ProjLine.linFactorZeroPow !![1, -s; 0, 1] (j + 1))
      (ProjLine.boxProd fun i : Fin (j + 1) => (E.eq20 ((s : ℚ),
        1)).step ((E.eq_add : ℝ) - j - (i : ℕ) * k)) := by
  set g : Matrix (Fin 2) (Fin 2) ℚ := castMat ℚ !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, castMat, Matrix.det_fin_two]
  have pt : subZeroOne g = ((s : ℚ), 1) := by simp [hg, castMat, subZeroOne]
  have idx : E.fn248 ((E.eq_add : ℝ) - j) = j + 1 := by
    rw [Data2.fn248, show ((E.eq_add : ℝ) - j : ℝ) = ((E.eq_add - j : ℤ) : ℝ) by push_cast; rfl,
      Int.ceil_intCast]
    omega
  have fn125 := ExistsFinFintypeEq.step_le_boxProd_fin E.toData2 hk det (pt ▸ hs) ((E.eq_add : ℝ) - j) (j + 1)
  rw [pt, E.eq502 hs,
    show E.eqGtTheoremPred.step ((E.eq_add : ℝ) - j) = E.theoremPredEq (j + 1) from congrArg E.theoremPredEq idx] at fn125
  have one : trunc ℚ (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.fn138 (j + 1)).pullback (linFactorZeroPow g (j + 1)) ≤ (E.theoremPredEq (j + 1)).fn125 g (j + 1) :=
    le_iSup_of_le (j + 1)
      (by rw [one, LatticeSystem.Sub.map_one_matrix_eq]; exact aux293 _ (E.le_add16 le_rfl))
  have unit := (linFactor_det_ne_zero det (j + 1)).isUnit
  rw [aux23, NSAbsLeBinary.castMat_linFactor_eq_linFactor, ← hg]
  have back : E.fn138 (j + 1) =
      ((E.fn138 (j + 1)).pullback (linFactorZeroPow g (j + 1))).map (linFactorZeroPow g (j + 1)) := by
    rw [map_eq_pullback (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit),
      pullback_eq_pullback_mul, Matrix.mul_nonsing_inv _ unit, pullback_one_matrix_eq]
  refine back.le.trans (map_le_map2 _ ((low.trans fn125).trans (boxProd_le_boxProd fun i => RFiltration.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem rel_inclOf_zero_one {A : GlobalSystem} {k : ℕ} (E : Data2FinImpMatrixFin A k) (ℓ : Nat.Primes) (s u : ℤ)
    (j G : ℕ) (hk : 2 ≤ k) (hs : s ≠ 0) (hu : u ∣ s) (h₀ : E.Pred49 (0, 1))
      (hs' : E.Pred49 ((s : ℚ), 1)) :
    (A.pl ℓ).T.rel (A.inclOf ℓ ((E.eq20 (0, 1)).step ((E.eq_add : ℝ) - j)))
        ((A.pl ℓ).T.window ((G : ℝ) * padicValInt ℓ u)
          (A.inclOf ℓ ((E.eq20 ((s : ℚ), 1)).step ((E.eq_add : ℝ) - j - G * k)))) ≤
      A.relInclOfMap ℓ (NSAuxTruncLe.ev 0 (j + 1)) (E.fn138 (j + 1)) := by
  have := Fact.mk ℓ.2
  set T := (A.pl ℓ).T
  set V : Fin (j + 1) → A.M.Sub Unit :=
    fun i => (E.eq20 ((s : ℚ), 1)).step ((E.eq_add : ℝ) - j - (i : ℕ) * k)
  set Z := T.window ((G : ℝ) * padicValInt ℓ u)
    (A.inclOf ℓ ((E.eq20 ((s : ℚ), 1)).step ((E.eq_add : ℝ) - j - G * k)))
  have e0 : aux23 (NSAuxTruncLe.ev 0 (j + 1)) (E.fn138 (j + 1)) = (E.eq20 (0, 1)).step ((E.eq_add : ℝ) - j) := by
    have q : oneNamespaceGlobalSystem ((0 : ℤ), (1 : ℤ)) = ((0 : ℚ), 1) := by simp [oneNamespaceGlobalSystem]
    have := NSAbsLeBinary.aux_binaryMonomials_add_one E (p := ((0 : ℤ), (1 : ℤ))) (q ▸ h₀) j
    rw [q] at this
    simpa using this
  have h6 : (padicValInt ℓ u : ℝ) ≤ padicValInt ℓ s := by
    have h := (padicValInt_dvd_iff (p := ℓ) (padicValInt ℓ u) s).1 ((padicValInt_dvd u).trans hu)
    exact_mod_cast h.resolve_left hs
  have term : ∀ i : Fin (j + 1), T.powerOf ((i : ℕ) * padicValInt ℓ s) (A.inclOf ℓ (V i)) ≤ Z := by
    intro i
    have hC := (A.fintypeSubMemAnd ℓ (V i)).1
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · refine le_trans ?_ le_sup_left
      have h1 : T.powerOf ((i : ℕ) * padicValInt ℓ s) (A.inclOf ℓ (V i)) ≤ A.inclOf ℓ (V i) := by
        have := powerOf_le_powerOf2 (T := T) (mul_nonneg (Nat.cast_nonneg (i : ℕ))
          (Nat.cast_nonneg (padicValInt ℓ s))) hC.1
        rwa [powerOf_zero_eq2 hC.1] at this
      refine h1.trans ((A.inclOf ℓ).mono (RFiltration.anti _ ?_))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have h8 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · refine le_trans ?_ le_sup_right
      refine ((powerOf_le_powerOf_iff _ hC.1 mem54).2 hC.2.1).trans (powerOf_le_powerOf2 ?_ mem54)
      have : (G : ℝ) ≤ (i : ℕ) := by exact_mod_cast hi
      have h0 : (0 : ℝ) ≤ padicValInt ℓ u := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      nlinarith
  have key : (A.inclOf ℓ (E.fn138 (j + 1))).map (NSAuxTruncLe.ev 0 (j + 1)) ≤ Z := by
    have split := NSAbsLeBinary.linFactor_adjugate_mul_linFactor (g := !![1, -s; 0, 1])
      (by simp [Matrix.det_fin_two]) (j + 1)
    refine (map_le_map2 _ ((A.inclOf ℓ).mono (add_one_le_aux E s j hk hs'))).trans ?_
    rw [inclOf_aux_eq_inclOf ℓ split, LatticeSystem.Sub.map_eq_map_mul, NSAuxTruncLe.ev, binaryMonomials_mul_linFactor_eq]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add]
    rw [← NSAuxTruncLe.ev, inclOf_boxProd_eq_inf]
    refine NSAuxTruncLe.inf_eq_gt_pullback_eqOne_unit_eq _ _ fun i => ?_
    rw [NSAuxTruncLe.eq199, A.fn87 ℓ _ (A.fintypeSubMemAnd ℓ _).1.1 _ (pow_ne_zero _ (neg_ne_zero.2 hs)),
      NSAuxTruncLe.padicValInt_pow_eq_mul ℓ, show padicValInt ℓ (-s) = padicValInt ℓ s by simp [padicValInt]]
    exact term i
  calc T.rel (A.inclOf ℓ ((E.eq20 (0, 1)).step ((E.eq_add : ℝ) - j))) Z
      ≤ T.rel (A.inclOf ℓ (aux23 (NSAuxTruncLe.ev 0 (j + 1)) (E.fn138 (j + 1))))
          ((A.inclOf ℓ (E.fn138 (j + 1))).map (NSAuxTruncLe.ev 0 (j + 1))) +
        T.rel ((A.inclOf ℓ (E.fn138 (j + 1))).map (NSAuxTruncLe.ev 0 (j + 1))) Z := by
        rw [e0]
        exact LatticeSystemRelFintypeSubImp.rel_le_rel_add_rel _ _ _ _
    _ = A.relInclOfMap ℓ (NSAuxTruncLe.ev 0 (j + 1)) (E.fn138 (j + 1)) := by
        rw [T.rel2 key, add_zero]
        rfl

end ExplicitBounds2.NSGlobalSystemDegree
