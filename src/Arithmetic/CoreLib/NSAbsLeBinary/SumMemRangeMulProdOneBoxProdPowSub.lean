module

public import Arithmetic.CoreLib.NSAbsLeBinary.SubAverageMulPadicValInt
public import Arithmetic.CoreLib.NSAbsLeBinary.EqLogAbs

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone
namespace NSAbsLeBinary
open GlobalSystem ProjLine
variable {A : GlobalSystem} (d : DegreeFn A) {k : ℕ} (E : Data2FinImpMatrixFin A k) {p : ℤ × ℤ} (ν : Struct24 A) {𝔓 : Fin k → Finset Nat.Primes}

theorem aux504 (hc : IsCoprime p.1 p.2) (hp : E.Pred49 (oneNamespaceGlobalSystem p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (j : ℕ) :
    d.degAddSum ν (E.fn138 (j + 1)) - d.degAddSum ν (E.fn138 j) + FinSystem.dimOf (E.fn138 j) * ht p - 2 * mulLogMul (2 * j + 1) +
      (∑ v, (E.R v - (E.z v).average) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
        FinSystem.dimOf ((E.eq20 (oneNamespaceGlobalSystem p)).step (E.eq_add - j)) -
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.inclOfOneDef ℓ ((E.eq20 (oneNamespaceGlobalSystem p)).step (E.eq_add - j))
        ((A.pl ℓ).eq55 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) -
      d.fn269 (E.fn138 (j + 1)) (binaryMonomials p (j + 1)) ≤ d.degAddSum ν ((E.eq20 (oneNamespaceGlobalSystem p)).step (E.eq_add - j)) := by
  classical
  have fn269 := d.degAdd_sub_degAdd_botEq ν (binaryMonomials p (j + 1)) (struct40 _ E.fin (j + 1)) (Finset.univ.biUnion 𝔓)
    ((Finset.disjoint_biUnion_left _ _ _).2 fun v _ => hν v)
  have div := degAdd_aux_eqAdd_sub d ν hc (struct40 _ E.fin j)
  have tau := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (sub_average_mul_padicValInt ℓ E d hp v (j + 1)) (Real.log_natCast_nonneg ℓ)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h, botEq_binaryMonomials_add_one E hp, aux_binaryMonomials_add_one E hp] at fn269
  simp only [aux_binaryMonomials_add_one E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tau
  have main : (∑ v, (E.R v - (E.z v).average) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
      FinSystem.dimOf ((E.eq20 (oneNamespaceGlobalSystem p)).step (E.eq_add - j)) = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ *
        ((E.R v - (E.z v).average) * padicValInt ℓ (E.u v p) * FinSystem.dimOf ((E.eq20 (oneNamespaceGlobalSystem p)).step (E.eq_add - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  linarith

theorem sum_le7 (hc : IsCoprime p.1 p.2) (hp : E.Pred49 (oneNamespaceGlobalSystem p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (V : ℕ → ℝ)
    (hV : ∀ j < 2 * E.eq_add, d.fn269 (E.fn138 (j + 1)) (binaryMonomials p (j + 1)) ≤
      j * ht p * FinSystem.dimOf ((E.eq20 (oneNamespaceGlobalSystem p)).step (E.eq_add - j)) + V j + 3 * mulLogMul (4 * E.eq_add + 1)) :
    d.degAddSum ν (E.fn138 (2 * E.eq_add)) + ht p * (nrm (E.eq20 (oneNamespaceGlobalSystem p)) ^ 2 - E.eq_add ^ 2) +
      (E.eq_add + (E.eq20 (oneNamespaceGlobalSystem p)).average) * ∑ v, (E.R v - (E.z v).average) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ -
      200 * E.eq_add ^ 2 * Real.log (2 * E.eq_add) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v, A.logMulPadicValInt ℓ (E.u v p) (E.eq20 (oneNamespaceGlobalSystem p)) (E.z v) + ∑ j ∈ Finset.range (2 * E.eq_add), V j -
      d.subSumMem ν (E.eq20 (oneNamespaceGlobalSystem p)) := by
  have int := integralIn13 E hp
  set y := E.eq20 (oneNamespaceGlobalSystem p)
  set L := ∑ v, (E.R v - (E.z v).average) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.inclOfOneDef ℓ (y.step (E.eq_add - j))
    ((A.pl ℓ).eq55 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.eq_add), ((d.degAddSum ν (E.fn138 (j + 1)) - d.degAddSum ν (E.fn138 j)) +
      ht p * (FinSystem.dimOf (E.fn138 j) - j * FinSystem.dimOf (y.step (E.eq_add - j))) + FinSystem.dimOf (y.step (E.eq_add - j)) * L -
      5 * mulLogMul (4 * E.eq_add + 1)) ≤ ∑ j ∈ Finset.range (2 * E.eq_add), (b j + V j + d.degAddSum ν (y.step (E.eq_add - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [aux504 d E ν hc hp hd hν j, hV j hj, monotone_mulLog (show 2 * j + 1 ≤ 4 * E.eq_add + 1 by omega)]
  have h6 : ∑ j ∈ Finset.range (2 * E.eq_add), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, A.logMulPadicValInt ℓ (E.u v p) y (E.z v) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [logMulPadicValInt, eq_sum_mem_ioc ℓ int _ ((A.pl ℓ).of_dist_le _ 0).2.1, ← Finset.mul_sum,
      sum_mem_ioc_sub_eq_sum_mem _ fun a => A.inclOfOneDef ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.eq_add), d.degAddSum ν (y.step (E.eq_add - j)) = -d.subSumMem ν y := by
    rw [d.subSum_eq_sub_sum ν (rangeStep2 _ E.fin _) int, neg_neg, sum_mem_ioc_sub_eq_sum_mem _ fun a => d.degAddSum ν (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * mulLogMul _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => d.degAddSum ν (E.fn138 j), LatticeSystem.Sub.eq250 (E.fn138 0) ⊥, d.degAdd_bot_sub_eq,
    sum_mem_range_mul_eqAdd_dimOf_sub E hp, sum_mem_range_mul_dimOf_step int, h6, height, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at steps
  linarith [mul_one_le_mul E.eq_add]

theorem add_one_binaryMonomials_add (hc : IsCoprime p.1 p.2) (hp : E.Pred49 (oneNamespaceGlobalSystem p)) {j : ℕ} (hj : j < 2 * E.eq_add) :
    d.fn269 (E.fn138 (j + 1)) (binaryMonomials p (j + 1)) ≤
      j * ht p * FinSystem.dimOf ((E.eq20 (oneNamespaceGlobalSystem p)).step (E.eq_add - j)) + 0 + 3 * mulLogMul (4 * E.eq_add + 1) := by
  have fn269 := binaryMonomials_add_one_le_mul_dimOf_aux d hc (struct40 _ E.fin (j + 1))
  rw [aux_binaryMonomials_add_one E hp] at fn269
  linarith [monotone_mulLog (show j + 2 ≤ 4 * E.eq_add + 1 by omega), zero_le_mulLog (4 * E.eq_add + 1)]

theorem add_one_binaryMonomials_add_one_le_mul (hp : E.Pred49 (oneNamespaceGlobalSystem p)) {v : Fin k} (fn94 : E.field40 v = 1) (h : p.1.natAbs < p.2.natAbs) {j : ℕ}
    (hj : j < 2 * E.eq_add) :
    d.fn269 (E.fn138 (j + 1)) (binaryMonomials p (j + 1)) ≤ j * ht p * FinSystem.dimOf ((E.eq20 (oneNamespaceGlobalSystem p)).step (E.eq_add - j)) +
      (d.prodOnePullbackDef (boxProdEqGtStepSub (E.z v) (E.R v)) (powSubDef (p.2 / p.1) (E.R v)) ((E.eq20 (oneNamespaceGlobalSystem p)).step (E.eq_add - j)) -
        FinSystem.dimOf ((E.eq20 (oneNamespaceGlobalSystem p)).step (E.eq_add - j)) * (E.R v * Real.log |((p.2 / p.1 : ℚ) : ℝ)|)) +
      3 * mulLogMul (4 * E.eq_add + 1) := by
  have h₀ : p.1 ≠ 0 := by simpa [Data2FinImpMatrixFin.u, fn94] using ne_zero45 E hp v
  have range : E.R v ≤ E.eq_add := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have fn269 := binaryMonomials_add_one_le d h₀ h (E.fin v) (E.int v) (struct40 _ E.fin (j + 1)) (le_boxProd_fin_eq_gt E fn94 _)
  rw [aux_binaryMonomials_add_one E hp] at fn269
  linarith [monotone_mulLog (show 2 * E.R v + 1 + (j + 1) ≤ 4 * E.eq_add + 1 by omega)]

theorem sum_mem_range_mul_prodOne_boxProd_powSub {y : A.M.F} {R' : ℕ} (hy : IntegralIn y R') (z : A.M.F) (R : ℕ) (x : ℚ) :
    ∑ j ∈ Finset.range (2 * R'), (d.prodOnePullbackDef (boxProdEqGtStepSub z R) (powSubDef x R) (y.step (R' - j)) -
      FinSystem.dimOf (y.step (R' - j)) * (R * Real.log |(x : ℝ)|)) =
    d.fn229 y z R' R x - (R' + y.average) * ((R - z.average) * Real.log |(x : ℝ)|) := by
  rw [DegreeFn.fn229, sum_mem_ioc_sub_eq_sum_mem _ fun a => d.prodOnePullbackDef (boxProdEqGtStepSub z R) (powSubDef x R) (y.step a) -
    FinSystem.dimOf (y.step a) * (z.average * Real.log |(x : ℝ)|)]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_mem_range_mul_dimOf_step hy]
  ring

end NSAbsLeBinary
end CoreLib
