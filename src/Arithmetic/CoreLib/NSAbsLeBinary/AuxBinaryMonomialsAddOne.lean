module

public import Arithmetic.CoreLib.DegreeFn.DataFinStructMul
public import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing
import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports
import Arithmetic.CoreLib.RFiltration.AverageEqZero
import Arithmetic.CoreLib.RFiltration.DistAuxEqAbs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib
open MetricCone
namespace NSAbsLeBinary
open GlobalSystem ProjLine LatticeSystem.Sub

theorem mul_eqAdd_eq_one {α β : ℤ} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ, s * eqAddOne α β e = 1 := by
  have low : ((eqAddOne α β e).submatrix Fin.castSucc id).det = β ^ e := by
    rw [Matrix.det_of_isLowerTriangular _ fun i j hij => ?_]
    · simp [eqAddOne]
    · have : (i : ℕ) < j := hij
      simp [eqAddOne, this.ne, show (i : ℕ) ≠ j + 1 by omega]
  have high : ((eqAddOne α β e).submatrix Fin.succ id).det = α ^ e := by
    rw [Matrix.det_of_isUpperTriangular fun i j hij => ?_]
    · simp [eqAddOne]
    · have : (j : ℕ) < i := hij
      simp [eqAddOne, this.ne', show (i : ℕ) + 1 ≠ j by omega]
  obtain ⟨a, b, hab⟩ := h.pow (m := e) (n := e)
  have eqGt15 : ∀ f : Fin e → Fin (e + 1), ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ,
      s * eqAddOne α β e = ((eqAddOne α β e).submatrix f id).det • (1 : Matrix (Fin e) (Fin e) ℤ) := fun f =>
    ⟨_, (Matrix.mul_assoc (Matrix.adjugate _) (eqOneZeroTheoremCommRing ℤ f) _).trans (by rw [eqOne_mul_eq_submatrix, Matrix.adjugate_mul])⟩
  obtain ⟨s, hs⟩ := eqGt15 Fin.succ
  obtain ⟨s', hs'⟩ := eqGt15 Fin.castSucc
  refine ⟨a • s + b • s', ?_⟩
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hs, hs', low, high, smul_smul, smul_smul, ← add_smul, hab,
    one_smul]

theorem linFactor_adjugate_mul_linFactor {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (e : ℕ) :
    linFactorZeroPow g.adjugate e * linFactorZeroPow g e = 1 := by
  rw [← linFactor_mul_eq_linFactor_mul_linFactor, Matrix.mul_adjugate, hg, one_smul, linFactor_one_matrix_fin_eq_one]

theorem castMat_binaryMonomials_eq_binaryMonomials (p : ℤ × ℤ) (e : ℕ) : castMat ℚ (binaryMonomials p e) = binaryMonomials (oneNamespaceGlobalSystem p) e :=
  binaryMonomials_map_eq_binaryMonomials (Int.castRingHom ℚ) p e

theorem castMat_eqAdd_eq_eqAdd2 (α β : ℤ) (e : ℕ) : castMat ℚ (eqAddOne α β e) = eqAddOne (α : ℚ) β e :=
  eqAdd_map_eq_eqAdd (Int.castRingHom ℚ) α β e

theorem castMat_linFactor_eq_linFactor (g : Matrix (Fin 2) (Fin 2) ℤ) (e : ℕ) : castMat ℚ (linFactorZeroPow g e) = linFactorZeroPow (castMat ℚ g) e :=
  linFactor_map_eq_linFactor_map (Int.castRingHom ℚ) g e

theorem eq_gt_mem_one3 {R : Type} [CommRing R] {M : LatticeSystem.{0} R} {ι κ : Type} [Fintype ι] {t : Matrix κ ι R} {x : ι → M.W}
    {N : M.Sub Unit} {i : κ} (h : ∀ j, (t i j • fun _ : Unit => x j) ∈ N.1) :
    (fun _ : Unit => actOn M.W t x i) ∈ N.1 := by
  have sum : (fun _ : Unit => actOn M.W t x i) = ∑ j, t i j • fun _ : Unit => x j := by
    funext
    simp [actOn_eq_sum_smul]
  exact sum ▸ N.1.sum_mem fun j _ => h j

theorem mul_smul_mem_one {R : Type} [CommRing R] {M : LatticeSystem.{0} R} {N : M.Sub Unit} {a : R} {x : Unit → M.W}
    (h : a • x ∈ N.1) (b : R) : (a * b) • x ∈ N.1 := by
  rw [mul_comm, mul_smul]
  exact N.1.smul_mem b h

theorem smul_mem_map_smul {R : Type} [CommRing R] {M : LatticeSystem.{0} R} {N : M.Sub Unit} {x : Unit → M.W} (h : x ∈ N.1) (a : R) :
    a • x ∈ (N.map (a • (1 : Matrix Unit Unit R))).1 :=
  ⟨x, h, by rw [smul_eq_smul40, actOn_one_matrix_eq2]⟩

variable {A : GlobalSystem} {k : ℕ} (E : Data2FinImpMatrixFin A k) {p : ℤ × ℤ}

theorem eq_mulSum_oneNamespace (v : Fin k) (p : ℤ × ℤ) : (E.u v p : ℚ) = E.mulSum v (oneNamespaceGlobalSystem p) := by
  simp [Data2FinImpMatrixFin.u, Data2.mulSum, E.cast, castMat, oneNamespaceGlobalSystem]

theorem ne_zero45 (hp : E.Pred49 (oneNamespaceGlobalSystem p)) (v : Fin k) : E.u v p ≠ 0 := fun h =>
  hp.2 v (by rw [← eq_mulSum_oneNamespace, h, Int.cast_zero])

theorem botEq_binaryMonomials_add_one (hp : E.Pred49 (oneNamespaceGlobalSystem p)) (j : ℕ) :
    botEq (binaryMonomials p (j + 1)) (E.fn138 (j + 1)) = aux23 (eqAddOne p.2 (-p.1) j) (E.fn138 j) := by
  have off : E.Pred49 (((-p.1 : ℤ) : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
    · simpa [oneNamespaceGlobalSystem, Prod.ext_iff] using h
    · simp only [Data2.mulSum, oneNamespaceGlobalSystem, Int.cast_neg] at h ⊢
      linarith
  rw [botEq, aux23, castMat_binaryMonomials_eq_binaryMonomials, pullback_eq_tov747052_binaryMonomials hp.1, castMat_eqAdd_eq_eqAdd2, ← E.add_one_pullback_eqAdd2 off j, pullback_map_eq, inf_comm,
    Int.cast_neg]
  rfl

theorem aux_binaryMonomials_add_one (hp : E.Pred49 (oneNamespaceGlobalSystem p)) (j : ℕ) :
    aux23 (binaryMonomials p (j + 1)) (E.fn138 (j + 1)) = (E.eq20 (oneNamespaceGlobalSystem p)).step (E.eq_add - j) := by
  have idx : E.fn248 (E.eq_add - j) = j + 1 := by
    rw [Data2.fn248, show (E.eq_add - j : ℝ) = ((E.eq_add - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [E.step_eq_map_binaryMonomials hp, aux23, castMat_binaryMonomials_eq_binaryMonomials]
  exact congrArg (fun e => (E.fn138 e).map (binaryMonomials (oneNamespaceGlobalSystem p) e)) idx.symm

theorem integralIn13 (hp : E.Pred49 (oneNamespaceGlobalSystem p)) : IntegralIn (E.eq20 (oneNamespaceGlobalSystem p)) E.eq_add := E.eq502 hp ▸ E.integralIn13 hp.1

theorem average_eq_sum_average (hp : E.Pred49 (oneNamespaceGlobalSystem p)) : (E.eq20 (oneNamespaceGlobalSystem p)).average = ∑ v, (E.z v).average :=
  E.eq502 hp ▸ E.average_eq_sum_average hp.1

theorem sum_mem_ioc_sub_eq_sum_mem (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem sum_mem_range_mul_dimOf_step {y : A.M.F} {R : ℕ} (hy : IntegralIn y R) :
    ∑ j ∈ Finset.range (2 * R), FinSystem.dimOf (y.step (R - j)) = R + y.average := by
  rw [← hy.average_eq2, A.mass, mul_one, add_comm]

theorem sum_mem_range_sum_mem_range (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_mem_range_mul_eqAdd_dimOf_sub (hp : E.Pred49 (oneNamespaceGlobalSystem p)) :
    ∑ j ∈ Finset.range (2 * E.eq_add), (FinSystem.dimOf (E.fn138 j) - j * FinSystem.dimOf ((E.eq20 (oneNamespaceGlobalSystem p)).step (E.eq_add - j))) =
      nrm (E.eq20 (oneNamespaceGlobalSystem p)) ^ 2 - E.eq_add ^ 2 := by
  simp only [E.dimOf_eq_sum_mem_range_dimOf_step hp.1, E.eq502 hp]
  rw [(integralIn13 E hp).nrm_pow_eq, A.mass, mul_one, add_sub_cancel_left, Finset.sum_sub_distrib, sum_mem_range_sum_mem_range,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem abs_average_abs_le {y : A.M.F} {R : ℕ} (hy : IntegralIn y R) : |y.average| ≤ R := by
  have sum := sum_mem_range_mul_dimOf_step hy
  have low : 0 ≤ ∑ j ∈ Finset.range (2 * R), FinSystem.dimOf (y.step (R - j)) :=
    Finset.sum_nonneg fun _ _ => FinSystem.zero_le_dimOf _
  have high := Finset.sum_le_card_nsmul (Finset.range (2 * R)) (fun j => FinSystem.dimOf (y.step (R - j))) 1
    fun _ _ => (FinSystem.dimOf_le_dimOf2 le_top).trans_eq A.mass
  rw [Finset.card_range, nsmul_one, Nat.cast_mul, Nat.cast_two] at high
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem nrm_average_le {y : A.M.F} {R : ℕ} (hy : IntegralIn y R) : nrm y.average2 ≤ R := by
  have hy' := stepEq_one_iff_integralIn.2 hy
  have aux241 : y.Eq5 R := ⟨fun _ ha => top_le_iff.1 (hy'.2.1 ▸ y.anti ha), hy'.2.2⟩
  have one : totalOf (A.M.Sub Unit) = 1 := A.mass
  exact (RFiltration.nrm_average_le one y).trans (aux241.nrm_le2 R.cast_nonneg one.le)

end NSAbsLeBinary
end CoreLib
