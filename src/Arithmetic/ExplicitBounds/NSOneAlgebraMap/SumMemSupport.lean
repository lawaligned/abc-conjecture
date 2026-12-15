import Arithmetic.ExplicitBounds.NSOneAlgebraMap.FinrankAlgebraicNumbers2Def

noncomputable section
namespace ExplicitBounds2.NSOneAlgebraMap
open Arithmetic2 Arithmetic2.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {F : Type} [Field F]

def sumMemSupport3 (D : ℕ) (p : F[X]) : mvPolynomialFinSection F :=
  ∑ k ∈ p.support, MvPolynomial.monomial (Finsupp.single 0 (D - k) + Finsupp.single 1 k) (p.coeff k)

private def fn141 (D k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (D - k) + Finsupp.single 1 k

private lemma one_eq18 (D k : ℕ) : fn141 D k 1 = k := by
  simp [fn141]

private lemma injective9 (D : ℕ) : Function.Injective (fn141 D) := fun j k h => by
  simpa [one_eq18] using congrArg (· 1) h

private lemma sumMem_coeff_eq_coeff4 (D : ℕ) (p : F[X]) (k : ℕ) :
    (sumMemSupport3 D p).coeff (fn141 D k) = p.coeff k := by
  classical
  rw [sumMemSupport3, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  change ∑ j ∈ p.support, (if fn141 D j = fn141 D k then p.coeff j else 0) = p.coeff k
  simp_rw [(injective9 D).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Polynomial.notMem_support_iff.mp h).symm

private lemma sumMem_coeff_eq_zero2 (D : ℕ) (p : F[X]) {m : Fin 2 →₀ ℕ}
    (hm : ∀ k, fn141 D k ≠ m) : (sumMemSupport3 D p).coeff m = 0 := by
  classical
  rw [sumMemSupport3, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
  exact fun h => absurd h (hm k)

private lemma sumMem_support_eq_map (D : ℕ) (p : F[X]) :
    (sumMemSupport3 D p).support = p.support.map ⟨fn141 D, injective9 D⟩ := by
  ext m
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, MvPolynomial.mem_support_iff,
    Polynomial.mem_support_iff]
  constructor
  · intro h
    by_contra h6
    simp only [not_exists, not_and] at h6
    refine h (sumMem_coeff_eq_zero2 D p fun k hk => ?_)
    subst hk
    exact h6 k (by rwa [sumMem_coeff_eq_coeff4] at h) rfl
  · rintro ⟨k, hk, rfl⟩
    rwa [sumMem_coeff_eq_coeff4]

theorem sumMem_isHomogeneous2 {D : ℕ} {p : F[X]} (hp : p.natDegree ≤ D) :
    (sumMemSupport3 D p).IsHomogeneous D := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => MvPolynomial.isHomogeneous_monomial _ ?_
  have hk : k ≤ D := (Polynomial.le_natDegree_of_mem_supp k hk).trans hp
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single, Nat.sub_add_cancel hk]

theorem eval₂Hom_one_sumMem_eq {S : Type} [CommRing S] (φ : F →+* S) (t : S) (D : ℕ) (p : F[X]) :
    MvPolynomial.eval₂Hom φ ![1, t] (sumMemSupport3 D p) = p.eval₂ φ t := by
  rw [sumMemSupport3, map_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp

theorem sumMem_eq_sum_mem_support_coeff [NumberField F] (D : ℕ) (p : F[X]) :
    hP3 (sumMemSupport3 D p) = ∑ k ∈ p.support, AbcStatement2.ht (p.coeff k) := by
  rw [hP3, sumMem_support_eq_map, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, sumMem_coeff_eq_coeff4]

end ExplicitBounds2.NSOneAlgebraMap
