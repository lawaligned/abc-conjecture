module

public import Arithmetic.CoreLib.NSAbsLeBinary.AuxBinaryMonomialsAddOne
import Arithmetic.CoreLib.RFiltration.SmulAverageEqSmul

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace NSAbsLeBinary
open GlobalSystem ProjLine LatticeSystem.Sub Closed2
variable {A : GlobalSystem} (ℓ : Nat.Primes)

theorem powerOf_mul_inclOf_step {z : A.M.F} (hz : A.RangeStepFinite z) (q : ℕ) (R j : ℝ) :
    (A.pl ℓ).T.powerOf (j * q) (A.inclOf ℓ (z.step (R - j))) ≤
      (A.pl ℓ).T.powerOf (R * q) ((A.pl ℓ).rFiltrationImp ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [RFiltration.zero_rFiltration_step_zero]
    · rw [RFiltration.smul_step_step (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.inclOf ℓ S ∈ (A.pl ℓ).T.C Unit := fun S => (A.fintypeSubMemAnd ℓ S).1.1
  have lub := ((A.pl ℓ).rFiltrationRangeStep _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, powerOf_add_powerOf _ _ (mem _),
    powerOf_le_powerOf_iff _ ((A.pl ℓ).T.fintypeMemPowerOf _ _ (mem _)) ((A.pl ℓ).T.fintypeLe _ ((A.pl ℓ).rFiltrationImp _).pt.2)]
  refine le_trans ((powerOf_le_powerOf_iff _ (mem _) (mem _)).2 ((A.inclOf ℓ).mono step)) ?_
  rwa [A.inclOfEqInclOf]

theorem inclOf_boxProd_fin_eq {z : A.M.F} (hz : A.RangeStepFinite z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.inclOf ℓ (boxProd fun j : Fin e => z.step (R - j))).map (binaryMonomials (u, u') e) ≤
      (A.pl ℓ).T.powerOf (R * padicValInt ℓ u) ((A.pl ℓ).rFiltrationImp ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine eq_gt_mem_one3 (i := ()) fun j => mul_smul_mem_one (a := u ^ (j : ℕ)) (powerOf_mul_inclOf_step ℓ hz _ R j ?_) _
  rw [inclOf_boxProd_eq_inf] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.inclOf ℓ (z.step (R - j))).1 :=
    mem_pullback_eqOne_one.1 (mem_inf_one_iff.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
  rw [val, ← A.fn87 ℓ _ (A.fintypeSubMemAnd ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact smul_mem_map_smul coord _

variable {k : ℕ} (E : Data2FinImpMatrixFin A k) {p : ℤ × ℤ}

theorem inclOf_map_binaryMonomials_le (hp : E.Pred49 (oneNamespaceGlobalSystem p)) (v : Fin k) (e : ℕ) :
    (A.inclOf ℓ (E.fn138 e)).map (binaryMonomials p e) ≤ (A.pl ℓ).T.powerOf (E.R v * padicValInt ℓ (E.u v p))
      ((A.pl ℓ).rFiltrationImp ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)).pt.1 := by
  have le : E.fn138 e ≤ aux23 (linFactorZeroPow (E.field40 v) e) (boxProd fun j : Fin e => (E.z v).step (E.R v - j)) := by
    rw [aux23, castMat_linFactor_eq_linFactor, ← E.cast]
    exact iInf_le _ v
  refine (map_le_map2 _ ((A.inclOf ℓ).mono le)).trans ?_
  rw [inclOf_aux_eq_inclOf ℓ (linFactor_adjugate_mul_linFactor (E.one v) e), map_eq_map_mul, binaryMonomials_mul_linFactor_eq]
  exact inclOf_boxProd_fin_eq ℓ (E.fin v) (ne_zero45 E hp v) _ _ e

theorem mul25 (d : DegreeFn A) {ι : Type} [Fintype ι] {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.Struct70 S)
    {n : A.X ℓ} {ϑ : ℝ} (h : (A.inclOf ℓ S).map t ≤ (A.pl ℓ).T.powerOf ϑ n.pt.1) :
    ϑ * FinSystem.dimOf (aux23 t S) - A.inclOfOneDef ℓ (aux23 t S) n ≤ A.relInclOfMapCastMatInclOf ℓ t S := by
  obtain ⟨pure, rk⟩ := A.fintypeSubMemAnd ℓ (aux23 t S)
  have low := le_limUnder (φ := 0) pure (powerOf_mem ϑ n.pt.2) (h.trans_eq (LatticeSystem.Sub.pow_unit_eq2 _).symm)
    (by rw [neg_zero, powerOf_zero_eq2 pure.1]; exact A.field76 ℓ t S) (relIncl_ne ℓ (d.summable t S hS))
  have shift := limUnder_powerOf_sub_eq pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, fn248, (A.pl ℓ).T.rel2 (A.field76 ℓ t S), ENNReal.toReal_zero] at low
  rw [inclOfOneDef, relInclOfMapCastMatInclOf]
  linarith

theorem sub_average_mul_padicValInt (d : DegreeFn A) (hp : E.Pred49 (oneNamespaceGlobalSystem p)) (v : Fin k) (e : ℕ) :
    (E.R v - (E.z v).average) * padicValInt ℓ (E.u v p) * FinSystem.dimOf (aux23 (binaryMonomials p e) (E.fn138 e)) -
      A.inclOfOneDef ℓ (aux23 (binaryMonomials p e) (E.fn138 e)) ((A.pl ℓ).eq55 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
    A.relInclOfMapCastMatInclOf ℓ (binaryMonomials p e) (E.fn138 e) := by
  refine mul25 ℓ d (struct40 _ E.fin e) ((inclOf_map_binaryMonomials_le ℓ E hp v e).trans_eq ?_)
  rw [Place2.one_eq_powerOf_average, ← powerOf_add_powerOf _ _ ((A.pl ℓ).T.fintypeLe _ ((A.pl ℓ).rFiltrationImp _).pt.2), RFiltration.smul_average_eq_mul, NNReal.coe_natCast]
  congr 1
  ring

theorem aux376 (u : ℤ) (y z : A.M.F) :
    |A.logMulPadicValInt ℓ u y z| ≤ padicValInt ℓ u * Real.log ℓ * (nrm z.average2 * nrm y.average2) := by
  have h := (A.pl ℓ).abs_le_mul_dist y ((A.pl ℓ).eq55 ((padicValInt ℓ u : ℝ≥0) • z))
  rw [Place2.dist_eq_nrm_average, RFiltration.smul_average_eq_smul, nrm_smul_eq_mul_nrm, NNReal.coe_natCast] at h
  rw [logMulPadicValInt, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h (Real.log_natCast_nonneg _)).trans_eq (by ring)

end NSAbsLeBinary
end CoreLib
