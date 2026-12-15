module

public import Arithmetic.CoreLib.ModP.SumMemRangeSum
public import Arithmetic.CoreLib.ProjLine.IInfPullbackSelMat

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP
namespace NSDef2
open MetricCone Convexity ProjLine LatticeSystem.Sub FinSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K} {n : ℕ}

abbrev MvPolynomialFinDef (K : Type) [Field K] : Type := MvPolynomial (Fin 3) K
def mulSum (l : Fin 3 → K) : MvPolynomialFinDef K := ∑ i, MvPolynomial.C (l i) * MvPolynomial.X i
def prodPowDefAuxField (g : Matrix (Fin 3) (Fin 3) K) (m : Fin 3 → ℕ) : MvPolynomialFinDef K := ∏ r, mulSum (g r) ^ m r
def aux18 (K : Type) [Field K] (m : Fin 3 → ℕ) : MvPolynomialFinDef K := ∏ r, MvPolynomial.X r ^ m r
def coeffSymmOne {ι : Type} (f : ι → MvPolynomialFinDef K) (n : ℕ) : Matrix (Mon n) ι K := fun m j =>
  (f j).coeff (Finsupp.equivFunOnFinite.symm m.1)

theorem prodSum_eq_coeffSymm_mon (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : prodSumMul g n = coeffSymmOne (fun m : Mon n => prodPowDefAuxField g m.1) n :=
  rfl

theorem one_one_one_eq (m : Mon n) : m.1 0 + m.1 1 + m.1 2 = n := by
  simpa [Fin.sum_univ_three] using (Finset.mem_piAntidiag.1 m.2).1

theorem aux_eq_monomial_symm (m : Fin 3 → ℕ) : aux18 K m = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp [aux18]

theorem mulSum_isHomogeneous_one (l : Fin 3 → K) : (mulSum l).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ i

theorem mulSum_pow_isHomogeneous (l : Fin 3 → K) (j : ℕ) : (mulSum l ^ j).IsHomogeneous j := by
  simpa using (mulSum_isHomogeneous_one l).pow j

theorem prodPow_one_isHomogeneous (g : Matrix (Fin 3) (Fin 3) K) (m : Mon n) : (prodPowDefAuxField g m.1).IsHomogeneous n := by
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ (fun r => mulSum (g r) ^ m.1 r) m.1
    fun r _ => mulSum_pow_isHomogeneous (g r) _
  rwa [(Finset.mem_piAntidiag.1 m.2).1] at h

theorem eq_sum_mon_coeff {F : MvPolynomialFinDef K} (hF : F.IsHomogeneous n) :
    F = ∑ m : Mon n, F.coeff (Finsupp.equivFunOnFinite.symm m.1) • aux18 K m.1 := by
  ext d
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, aux_eq_monomial_symm, MvPolynomial.coeff_monomial, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Equiv.symm_apply_eq]
  by_cases hd : d.degree = n
  · have hm : (d : Fin 3 → ℕ) ∈ Finset.piAntidiag Finset.univ n := by
      simpa [Finsupp.degree_eq_sum] using hd
    rw [Finset.sum_eq_single (⟨d, hm⟩ : Mon n)
      (fun m _ h => ite_eq_right fun e => h (by exact Subtype.ext e)) (by simp)]
    rw [ite_eq_left (by rfl), Finsupp.equivFunOnFinite_symm_coe]
  · rw [hF.coeff_eq_zero hd]
    refine (Finset.sum_eq_zero fun m _ => ite_eq_right fun e => hd ?_).symm
    have := (Finset.mem_piAntidiag.1 m.2).1
    rw [e] at this
    simpa [Finsupp.degree_eq_sum] using this

theorem sum_mon_aux_one (T : MvPolynomialFinDef K →ₗ[K] K) {F : MvPolynomialFinDef K} (hF : F.IsHomogeneous n) :
    ∑ m : Mon n, T (aux18 K m.1) * F.coeff (Finsupp.equivFunOnFinite.symm m.1) = T F := by
  conv_rhs => rw [eq_sum_mon_coeff hF]
  simp [mul_comm]

theorem aeval_aux_eq_prod {A : Type} [CommRing A] [Algebra K A] (f : Fin 3 → A) (m : Fin 3 → ℕ) :
    MvPolynomial.aeval f (aux18 K m) = ∏ r, f r ^ m r := by
  simp [aux18]

theorem aeval_eq_gt_mulSum (γ : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) :
    MvPolynomial.aeval (fun r => mulSum (γ r)) (mulSum l) = mulSum (Matrix.vecMul l γ) := by
  simp only [mulSum, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
    Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem prodSum_mul_eq_prodSum_mul_prodSum (g γ : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : prodSumMul (g * γ) n = prodSumMul γ n * prodSumMul g n := by
  ext m m'
  have h := sum_mon_aux_one ((MvPolynomial.lcoeff K (Finsupp.equivFunOnFinite.symm m.1)) ∘ₗ
    (MvPolynomial.aeval fun r => mulSum (γ r)).toLinearMap) (prodPow_one_isHomogeneous g m')
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, aeval_aux_eq_prod, MvPolynomial.lcoeff_apply] at h
  refine Eq.trans ?_ h.symm
  simp only [prodPowDefAuxField, map_prod, _root_.map_pow, aeval_eq_gt_mulSum]
  rfl

theorem prodSum_one_matrix_fin_eq_one (n : ℕ) : prodSumMul (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  have : prodPowDefAuxField (1 : Matrix (Fin 3) (Fin 3) K) m'.1 = aux18 K m'.1 := by
    simp [prodPowDefAuxField, aux18, mulSum, Matrix.one_apply, apply_ite MvPolynomial.C]
  rw [prodSum_eq_coeffSymm_mon, coeffSymmOne, this, aux_eq_monomial_symm, MvPolynomial.coeff_monomial, Matrix.one_apply]
  exact if_congr ((Equiv.injective _).eq_iff.trans (Subtype.ext_iff.symm.trans eq_comm)) rfl rfl

theorem pullback_prodSum_bot_sub {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (n : ℕ) :
    pullback (prodSumMul g n) (⊥ : M.Sub (Mon n)) = ⊥ :=
  pullback_bot_sub_eq2 (s := prodSumMul g⁻¹ n) (by rw [← prodSum_mul_eq_prodSum_mul_prodSum, Matrix.mul_nonsing_inv g hg.isUnit, prodSum_one_matrix_fin_eq_one])

theorem sum_mon_one_zero (f : ℕ → ℝ) (n : ℕ) :
    ∑ m : Mon n, f (m.1 0) = ∑ d ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (d + 1), f j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun m _ => ⟨m.1 0 + m.1 1, m.1 0⟩)
    (fun a ha => ⟨![a.2, a.1 - a.2, n - a.1], ?_⟩) (fun m _ => ?_) (by simp) (fun m _ => ?_) (fun a ha => ?_)
    fun _ _ => rfl
  · simp only [Finset.mem_sigma, Finset.mem_range] at ha
    simp only [Finset.mem_piAntidiag, Fin.sum_univ_three, Finset.mem_univ, implies_true, and_true]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · have := one_one_one_eq m
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · have := one_one_one_eq m
    ext r
    fin_cases r <;> simp
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at ha
    obtain ⟨d, j⟩ := a
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Sigma.mk.injEq, heq_eq_eq, and_true] at ha ⊢
    omega

theorem card_mon_eq_add (n : ℕ) : (Fintype.card (Mon n) : ℝ) = ((n + 2).choose 2 : ℕ) := by
  have h := sum_mon_one_zero (fun _ => 1) n
  simp only [Finset.sum_const, Finset.card_univ, Finset.card_range, nsmul_eq_mul, mul_one] at h
  rw [h, Nat.cast_choose_two]
  push_cast
  rw [Finset.sum_add_distrib, sum_mem_range_eq_mul_sub_one]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem dimOf_top_sub_mon {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : IntegralIn z R)
    (hn : 2 * R ≤ n + 1) :
    dimOf (⊤ : M.Sub (Mon n)) - dimOf (boxProdMonEq g z R n) = (n + 1) * mulTotalOfSub z R - nrmPowSub z R := by
  have h := sum_mem_range_sum3 hz hn
  rw [← sum_mon_one_zero fun j => M.totalOf - dimOf (z.step (R - j)), Finset.sum_sub_distrib] at h
  rw [boxProdMonEq, NSDegNatDegree.dimOf_eq_map_eq_dimOf (pullback_prodSum_bot_sub hg n), dimOf_boxProd_eq_sum_dimOf, dimOf_top_sub_eq]
  simpa using h

end NSDef2
end CoreLib.ModP
