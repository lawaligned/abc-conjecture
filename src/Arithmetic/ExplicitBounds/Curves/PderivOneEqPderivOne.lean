import Arithmetic.ExplicitBounds.IsWeightedHomogeneousEqGtIff
import Arithmetic.ExplicitBounds.Curves.AevalOneDefEqMap

noncomputable section
namespace ExplicitBounds2.Curves

variable {K : Type} [Field K]

theorem pderivOne_eq_pderiv_one (p : ℕ) (u : mvPolynomialFinDefEqGtCommRing K) :
    pderivOneFin p K u = MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) u -
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ (p - 1) * MvPolynomial.pderiv ((1 : Fin 3),
        (1 : Fin 2)) u := by
  simp [pderivOneFin]

private theorem pderivOne_isWeightedHomogeneous_eq_gt {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {u : mvPolynomialFinDefEqGtCommRing K}
    {n : ℤ} (hu : u.IsWeightedHomogeneous (fun v => (eqZeroOneMulOne a p v : ℤ)) n) :
    (pderivOneFin p K u).IsWeightedHomogeneous (fun v => (eqZeroOneMulOne a p v : ℤ)) (n - a) := by
  have e0 : (eqZeroOneMulOne a p ((1 : Fin 3), (0 : Fin 2)) : ℤ) = a := by
    simp [eqZeroOneMulOne, oneDefEqZero]
  have e1 : (eqZeroOneMulOne a p ((1 : Fin 3), (1 : Fin 2)) : ℤ) = p * a := by
    simp [eqZeroOneMulOne, oneDefEqZero]
  have h0 := pderiv_isWeightedHomogeneous_sub hu ((1 : Fin 3), (0 : Fin 2))
  have h1 := ((MvPolynomial.isWeightedHomogeneous_X K _ ((1 : Fin 3), (0 : Fin 2))).pow
    (p - 1)).mul (pderiv_isWeightedHomogeneous_sub hu ((1 : Fin 3), (1 : Fin 2)))
  rw [e0] at h0 h1
  rw [e1] at h1
  rw [pderivOne_eq_pderiv_one]
  refine sub_isWeightedHomogeneous h0 ?_
  convert h1 using 1
  rw [nsmul_eq_mul, Nat.cast_sub hp]
  ring

private theorem absZero_pderivOne_add_one {p : ℕ} (hp : 1 ≤ p) (a : ℕ)
    {g u : mvPolynomialFinDefEqGtCommRing K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (eqZeroOneMulOne a p v : ℤ)) eg)
    (hu : u.IsWeightedHomogeneous (fun v => (eqZeroOneMulOne a p v : ℤ)) e) (j : ℕ) :
    (absZeroEq23 (pderivOneFin p K) g u (j + 1)).IsWeightedHomogeneous
      (fun v => (eqZeroOneMulOne a p v : ℤ)) (e + j * eg - (j + 1) * a) := by
  induction j with
  | zero => simpa [absZeroEq23] using pderivOne_isWeightedHomogeneous_eq_gt hp a hu
  | succ j ih =>
    have h1 := hg.mul (pderivOne_isWeightedHomogeneous_eq_gt hp a ih)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C _ ((2 * j + 1 : ℕ) : K)).mul
      ((pderivOne_isWeightedHomogeneous_eq_gt hp a hg).mul ih)
    rw [map_natCast] at h2
    refine sub_isWeightedHomogeneous ?_ ?_
    · convert h1 using 1
      push_cast
      ring
    · convert h2 using 1
      push_cast
      ring

theorem powMul_pderivOne_field_isWeightedHomogeneous {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {g field7 u : mvPolynomialFinDefEqGtCommRing K}
    {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (eqZeroOneMulOne a p v : ℤ)) eg)
    (hw : field7.IsWeightedHomogeneous (fun v => (eqZeroOneMulOne a p v : ℤ)) (eg + a))
    (hu : u.IsWeightedHomogeneous (fun v => (eqZeroOneMulOne a p v : ℤ)) e) :
    (powMulAddSumMem p (pderivOneFin p K) g field7 u).IsWeightedHomogeneous (fun v => (eqZeroOneMulOne a p v : ℤ))
      (e + 2 * p * eg) := by
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ (sum_mem_isWeightedHomogeneous _ _ ?_)
  · convert (hg.pow (2 * p)).mul hu using 1
    ring
  · intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by grind⟩
    have hk : 2 * (k + 1) ≤ 2 * p + 1 := by grind
    have h := ((((sub_isWeightedHomogeneous2 hw).pow (k + 1)).mul
      (MvPolynomial.isWeightedHomogeneous_C _ (((k + 1).factorial : K)⁻¹))).mul
      (hg.pow (2 * p + 1 - 2 * (k + 1)))).mul (absZero_pderivOne_add_one hp a hg hu k)
    rw [MvPolynomial.algebraMap_eq]
    convert h using 1
    simp only [nsmul_eq_mul, Nat.cast_sub hk]
    push_cast
    ring

end ExplicitBounds2.Curves
