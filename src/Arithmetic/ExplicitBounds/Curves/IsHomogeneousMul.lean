import Arithmetic.ExplicitBounds.NormEqNormMap
import Arithmetic.D.HP

noncomputable section
namespace ExplicitBounds2.Curves
open Polynomial Arithmetic2.D

section Weight
variable {K : Type} [Field K]

private theorem isWeightedHomogeneous_eq_gt_one {σ : Type} (p : MvPolynomial σ K) (n : ℕ) :
    p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) n ↔ p.IsHomogeneous n := by
  have hw (d : σ →₀ ℕ) :
      Finsupp.weight (fun _ => (1 : ℤ)) d = (Finsupp.weight (1 : σ → ℕ) d : ℤ) := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · exact_mod_cast (hw d).symm.trans (h hd)
  · rw [hw, h hd]

def CoeffIsWeightedHomogeneousEq (a : ℕ) (n : ℤ) (u : (mvPolynomialFinSection K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace CoeffIsWeightedHomogeneousEq
variable {a : ℕ}

theorem trivObj (n : ℤ) : CoeffIsWeightedHomogeneousEq a n (0 : (mvPolynomialFinSection K)[X]) := fun i => by
  rw [coeff_zero]
  exact MvPolynomial.isWeightedHomogeneous_zero K _ _

theorem mul {n m : ℤ} {u v : (mvPolynomialFinSection K)[X]} (hu : CoeffIsWeightedHomogeneousEq a n u) (fn94 : CoeffIsWeightedHomogeneousEq a m v) :
    CoeffIsWeightedHomogeneousEq a (n + m) (u * v) := fun k => by
  rw [coeff_mul]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun x hx => ?_
  convert (hu x.1).mul (fn94 x.2) using 1
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
  push_cast
  ring

theorem aux36 {n : ℤ} {u v : (mvPolynomialFinSection K)[X]} (hu : CoeffIsWeightedHomogeneousEq a n u) (fn94 : CoeffIsWeightedHomogeneousEq a n v) :
    CoeffIsWeightedHomogeneousEq a n (u - v) := fun i => by
  rw [coeff_sub]
  exact (hu i).sub (fn94 i)

theorem add {n : ℤ} {u v : (mvPolynomialFinSection K)[X]} (hu : CoeffIsWeightedHomogeneousEq a n u) (fn94 : CoeffIsWeightedHomogeneousEq a n v) :
    CoeffIsWeightedHomogeneousEq a n (u + v) := fun i => by
  rw [coeff_add]
  exact (hu i).add (fn94 i)

theorem pow6 (j : ℕ) : CoeffIsWeightedHomogeneousEq a (a * (j : ℤ)) (X ^ j : (mvPolynomialFinSection K)[X]) := fun i => by
  rw [coeff_X_pow]
  split_ifs with h
  · rw [h, sub_self]
    exact MvPolynomial.isWeightedHomogeneous_one K _
  · exact MvPolynomial.isWeightedHomogeneous_zero K _ _

private theorem sub_mul_and {N : ℕ} {n : ℤ} {G u : (mvPolynomialFinSection K)[X]} (hG : G.Monic)
    (hN : G.natDegree = N) (hw : CoeffIsWeightedHomogeneousEq a (a * (N : ℤ)) G) (hu : CoeffIsWeightedHomogeneousEq a n u) :
    ∃ f r : (mvPolynomialFinSection K)[X], CoeffIsWeightedHomogeneousEq a (n - a * (N : ℤ)) f ∧ CoeffIsWeightedHomogeneousEq a n r ∧
      r.degree < G.degree ∧ r + G * f = u := by
  obtain ⟨k, hk⟩ : ∃ k, u.natDegree = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing u with
  | _ k ih =>
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, trivObj _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have h6 : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have h8 : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact h8 hb
  have hlc : u.coeff k ≠ 0 := hk ▸ leadingCoeff_ne_zero.mpr hu0
  set c : (mvPolynomialFinSection K)[X] := C (u.coeff k) * X ^ (k - N) with hc
  have c3 : CoeffIsWeightedHomogeneousEq a (n - a * (N : ℤ)) c := fun i => by
    rw [hc, coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h, show n - a * (N : ℤ) - a * ((k - N : ℕ) : ℤ) = n - a * k by
        rw [Nat.cast_sub h6]; ring]
      exact hu k
    · exact MvPolynomial.isWeightedHomogeneous_zero K _ _
  have c4 : CoeffIsWeightedHomogeneousEq a n (u - c * G) := hu.aux36 (by simpa using c3.mul hw)
  by_cases hu' : u - c * G = 0
  · exact ⟨c, 0, c3, trivObj _, by simpa [bot_lt_iff_ne_bot] using h8,
      by linear_combination -hu'⟩
  have h9 : (c * G).degree = u.degree := by
    rw [hG.degree_mul, hc, degree_C_mul_X_pow _ hlc, degree_eq_natDegree h8,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel h6]
  have hlead : u.leadingCoeff = (c * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, hc, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - c * G).natDegree < k :=
    hk ▸ natDegree_lt_natDegree hu' (degree_sub_lt_left h9.symm hu0 hlead)
  obtain ⟨f, r, hf, hr, hrd, he⟩ := ih _ hlt c4 rfl
  exact ⟨f + c, r, hf.add c3, hr, hrd, by linear_combination he⟩

theorem mod2 {N : ℕ} {n : ℤ} {G u : (mvPolynomialFinSection K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : CoeffIsWeightedHomogeneousEq a (a * (N : ℤ)) G) (hu : CoeffIsWeightedHomogeneousEq a n u) : CoeffIsWeightedHomogeneousEq a n (u %ₘ G) := by
  obtain ⟨f, r, -, hr, hrd, he⟩ := sub_mul_and hG hN hw hu
  rwa [(div_modByMonic_unique f r hG ⟨he, hrd⟩).2]

end CoeffIsWeightedHomogeneousEq

theorem NS408.coeffIs_mul {a N : ℕ} {G : (mvPolynomialFinSection K)[X]} (hG : Covec a N G) :
    CoeffIsWeightedHomogeneousEq a (a * (N : ℤ)) G := fun i => by
  by_cases hi : i ≤ N
  · have he : a * (N : ℤ) - a * (i : ℤ) = ((a * (N - i) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hi]
      ring
    rw [he, isWeightedHomogeneous_eq_gt_one]
    exact hG.hom i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    exact MvPolynomial.isWeightedHomogeneous_zero K _ _

theorem isHomogeneous_mul {a N w : ℕ} {G H : (mvPolynomialFinSection K)[X]} (hG : Covec a N G)
    (hH : ∀ i, (H.coeff i).IsHomogeneous (w - a * i)) (h6 : ∀ i, w < a * i → H.coeff i = 0) :
    (eq52 G H).IsHomogeneous (N * w) := by
  have c3 : CoeffIsWeightedHomogeneousEq a (w : ℤ) H := fun i => by
    by_cases hi : a * i ≤ w
    · rw [← Nat.cast_mul, ← Nat.cast_sub hi, isWeightedHomogeneous_eq_gt_one]
      exact hH i
    · rw [h6 i (by omega)]
      exact MvPolynomial.isWeightedHomogeneous_zero K _ _
  have hdim : (AdjoinRoot.powerBasis' hG.monic).dim = N := by
    rw [AdjoinRoot.powerBasis'_dim, hG.deg]
  rw [← isWeightedHomogeneous_eq_gt_one, eq52,
    Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG.monic).basis, Matrix.det_apply']
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [← map_intCast (MvPolynomial.C : K →+* mvPolynomialFinSection K)]
  refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
  have hsum : ∑ i, ((w : ℤ) + a * ((i : Fin (AdjoinRoot.powerBasis' hG.monic).dim) : ℕ) -
      a * ((σ i : Fin _) : ℕ)) = ((N * w : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun i : Fin (AdjoinRoot.powerBasis' hG.monic).dim => (a : ℤ) * (i : ℕ)),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim]
    push_cast
    ring
  rw [← hsum]
  refine MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ => ?_
  rw [leftMulMatrix_powerBasis'_basis_eq_mul_pow_mod]
  exact CoeffIsWeightedHomogeneousEq.mod2 hG.monic hG.deg (NS408.coeffIs_mul hG)
    (c3.mul (CoeffIsWeightedHomogeneousEq.pow6 i)) (σ i)

end Weight

end ExplicitBounds2.Curves
