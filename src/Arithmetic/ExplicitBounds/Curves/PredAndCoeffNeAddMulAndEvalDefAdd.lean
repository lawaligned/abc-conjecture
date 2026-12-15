import Arithmetic.ExplicitBounds.Curves.PredAndCoeffNeAddMul
import Arithmetic.ExplicitBounds.Curves.SumEqCoeffEqDerivative
import Arithmetic.ExplicitBounds.Curves.MkSubMulEq

noncomputable section
namespace ExplicitBounds2.Curves
open Polynomial

section
variable {K : Type} [Field K]

private theorem evalDef_mod_eq_evalDef {G : K[X][X]} {t0 s0 : K} (h0 : evalDefEq G t0 s0 = 0)
    (u : K[X][X]) : evalDefEq (u %ₘ G) t0 s0 = evalDefEq u t0 s0 := by
  conv_rhs => rw [← modByMonic_add_div u G]
  simp only [evalDefEq, eval_add, eval_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

private theorem Pred52.mod2 {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs k1 R R' : K[X][X]} (h : Pred52 p G b c Δ q qs k1 R R') :
    Pred52 p G b c Δ q qs k1 (R %ₘ G) (R' %ₘ G) := by
  constructor
  · convert dvd_sub h.1 (dvd_modByMonic_sub R G) using 1
    ring
  · convert dvd_sub h.2 (dvd_modByMonic_sub R' G) using 1
    ring

private theorem eq_mul_add_and_coeff_eq_coeff (h : K[X]) (u : K[X][X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  classical
  have key (f : K[X] → K[X]) (hf : f 0 = 0) (i : ℕ) :
      (∑ j ∈ u.support, monomial j (f (u.coeff j))).coeff i = f (u.coeff i) := by
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hi
    · rfl
    · rw [not_not.mp hi, hf]
  refine ⟨∑ j ∈ u.support, monomial j (u.coeff j / h), _, ?_, key (· % h) (by simp)⟩
  ext1 i
  rw [coeff_add, coeff_C_mul, key (· / h) (by simp), key (· % h) (by simp)]
  exact (EuclideanDomain.div_add_mod _ _).symm

private theorem coeffNe_natDegree_add_mul {a N : ℕ} {h : K[X]} (hh : h ≠ 0) {u ρ : K[X][X]}
    (hu : u.natDegree < N) (hρ : ∀ i, ρ.coeff i = u.coeff i % h) :
    CoeffNeZero a (h.natDegree + a * N - a - 1) ρ := by
  intro i hi
  have hui : u.coeff i ≠ 0 := fun h0 => hi (by rw [hρ, h0, EuclideanDomain.zero_mod])
  have upperEndToNNRealDefToNNGe : (i : ℤ) + 1 ≤ N := by exact_mod_cast (le_natDegree_of_ne_zero hui).trans_lt hu
  have h6 : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ h.natDegree := by
    exact_mod_cast natDegree_lt_natDegree hi (hρ i ▸ degree_mod_lt _ hh)
  nlinarith [mul_le_mul_of_nonneg_left upperEndToNNRealDefToNNGe (Int.natCast_nonneg a)]

private theorem mul_eq_algebraMap_norm {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Free R S] [Module.Finite R S] (x : S) :
    ∃ y : S, x * y = algebraMap R S (Algebra.norm R x) := by
  classical
  let b := Module.Free.chooseBasis R S
  set χ := (Algebra.leftMulMatrix b x).charpoly
  have hχ : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  refine ⟨-((-1) ^ Fintype.card (Module.Free.ChooseBasisIndex R S) * aeval x χ.divX), ?_⟩
  have e := congrArg (aeval x) (X_mul_divX_add χ)
  rw [hχ, map_add, map_mul, aeval_X, aeval_C] at e
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff]
  simp only [map_mul, map_pow, map_neg, map_one]
  linear_combination (-(-1 : S) ^ Fintype.card (Module.Free.ChooseBasisIndex R S)) * e

private theorem ne_zero_and_exists {G H : K[X][X]} (hG : G.Monic) (hirr : Irreducible G)
    (hH : ¬ G ∣ H) : ∃ h : K[X], h ≠ 0 ∧ ∃ k2 : K[X][X], G ∣ C h - H * k2 := by
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hirr.prime
  let pb := AdjoinRoot.powerBasis' hG
  have : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis pb.basis
  have : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis pb.basis
  refine ⟨Algebra.norm K[X] (AdjoinRoot.mk G H), ?_, ?_⟩
  · rwa [Ne, Algebra.norm_eq_zero_iff, AdjoinRoot.mk_eq_zero]
  · obtain ⟨y, hy⟩ := mul_eq_algebraMap_norm (R := K[X]) (AdjoinRoot.mk G H)
    obtain ⟨k2, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨k2, AdjoinRoot.mk_eq_mk.mp ?_⟩
    rw [map_mul, hy, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

private theorem CoeffNeZero.sub_mul_mul_sub {a N : ℕ} {G u : K[X][X]} {n : ℤ}
    (hu : CoeffNeZero a n u) (hG : CoeffNeZero a (a * N) G) :
    CoeffNeZero a (n + a * N - a - 1) (sub_mul_mul_sub G u) :=
  CoeffNeZero.aux36 ((hG.coeffNe_sub_derivative.mul hu.coeffNe_sub_one_sumEq).mono (by linarith))
    ((hG.coeffNe_sub_one_sumEq.mul hu.coeffNe_sub_derivative).mono (by linarith))

private theorem coeffNe_sub_natDegree_mod {a N : ℕ} {G Y Z : K[X][X]} {h : K[X]} {n : ℤ}
    (hG : G.Monic) (hN : G.natDegree = N) (hwG : CoeffNeZero a (a * N) G) (hh : h ≠ 0)
    (hd : G ∣ C h * Y - Z) (eqGt5 : CoeffNeZero a n Z) : CoeffNeZero a (n - h.natDegree) (Y %ₘ G) := by
  have e : C h * (Y %ₘ G) = Z %ₘ G := by
    rw [← smul_eq_C_mul, ← smul_modByMonic, smul_eq_C_mul]
    exact modByMonic_eq_of_dvd_sub hG hd
  have hw := (CoeffNeZero.coeffNe_mod_and_coeffNe hG hN hwG eqGt5).1
  rw [← e] at hw
  exact (CoeffNeZero.coeffNe_add_natDegree_mul hh).mp (hw.mono (by linarith))

end

theorem pred_and_coeffNe_addMul_and_evalDef_add {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : One_leOneLe p a N G b c Δ)
    (hp : 12 * a * N ^ 2 < p) {t0 s0 t1 : K} (h8 : evalDefEq G t0 s0 = 0) (hΔ : Δ.eval t0 ≠ 0) :
    ∃ q qs k1 R R' : K[X][X], Pred52 p G b c Δ q qs k1 R R' ∧
      CoeffNeMulSub p a N (addMulSub p N : ℤ) R R' ∧
      evalDefEq R t0 s0 + evalDefEq R' t0 s0 * t1 ≠ 0 := by
  obtain ⟨q, qs, k1, R, R', hrep, ⟨h9, h10⟩, hR'⟩ := pred_and_coeffNe_addMul hA hp
  have h11 : (1 : ℤ) ≤ a := by exact_mod_cast hA.one_le
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.two_le
  have haN : (1 : ℤ) ≤ a * N - a := by nlinarith
  have hp1 : ((p - 1 : ℕ) : ℤ) + 1 = p := by have := (Fact.out : p.Prime).pos; omega
  have hk : ((addMulSub p N + 2 * a * N : ℕ) : ℤ) =
      addMulSub p N + 2 * a * N := by push_cast; ring
  rw [hk] at h9 h10
  have c3 : CoeffNeZero a ((p - 1 : ℕ) : ℤ) (powSubOneStructureOneLe p : K[X][X]) := by
    have := CoeffNeZero.coeffNe_add_mul_pow (K := K) (a := a) (p - 1) 0
    rwa [pow_zero, mul_one, mul_zero, add_zero] at this
  have x2 := (h9.sub_mul_mul_sub hA.coeffNeMul).aux36
    (((hA.coeffNeMul.coeffNe_sub_derivative.mul c3).mul h10).mono (by linarith))
  have x3 := h10.sub_mul_mul_sub hA.coeffNeMul
  have h14 := hrep.sub_mul_mul_sub hA
  obtain ⟨h, hh, k2, hHs⟩ := ne_zero_and_exists hA.monic hA.irreducible
    (not_dvd_mul_subMul hA hp hR')
  have h15 : G ≠ 1 := fun e => by
    have h1 := hA.natDegree_eq
    rw [e, natDegree_one] at h1
    have := hA.two_le
    omega
  have h6 (u : K[X][X]) : (u %ₘ G).natDegree < N :=
    hA.natDegree_eq ▸ natDegree_modByMonic_lt u hA.monic h15
  obtain ⟨m1, x4, hA1, x5⟩ :=
    eq_mul_add_and_coeff_eq_coeff h ((C (Δ ^ p) * k2 * R') %ₘ G)
  obtain ⟨x6, x7, hA2, x8⟩ :=
    eq_mul_add_and_coeff_eq_coeff h ((-(C (Δ ^ p) * k2 * sub_mul_mul_sub G R')) %ₘ G)
  have x9 := coeffNe_natDegree_add_mul (a := a) hh (h6 _) x5
  have x10 := coeffNe_natDegree_add_mul (a := a) hh (h6 _) x8
  have d1 : G ∣ C h * m1 + x4 - C (Δ ^ p) * k2 * R' := hA1 ▸ dvd_modByMonic_sub _ _
  have d2 : G ∣ C h * x6 + x7 + C (Δ ^ p) * k2 * sub_mul_mul_sub G R' := by
    simpa only [hA2, sub_neg_eq_add] using dvd_modByMonic_sub
      (-(C (Δ ^ p) * k2 * sub_mul_mul_sub G R')) G
  have x11 := ((pred_one_zero_pow.add (h14.mul23 (-m1))).add (hrep.mul23 (-x6))).mod2
  set x12 := sub_mul_mul_sub G R - derivative G * powSubOneStructureOneLe p * R'
  have dX : G ∣ C h * (C (Δ ^ p) + -m1 * x12 + -x6 * R) - (x4 * x12 + x7 * R) := by
    convert dvd_sub (dvd_sub (dvd_mul_of_dvd_right hHs (C (Δ ^ p)))
      (dvd_mul_of_dvd_right d1 x12)) (dvd_mul_of_dvd_right d2 R) using 1
    ring
  have h16 : G ∣ C h * (0 + -m1 * sub_mul_mul_sub G R' + -x6 * R') -
      (x4 * sub_mul_mul_sub G R' + x7 * R') := by
    convert dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right d1 (sub_mul_mul_sub G R')))
      (dvd_mul_of_dvd_right d2 R') using 1
    ring
  have x13 := coeffNe_sub_natDegree_mod hA.monic hA.natDegree_eq hA.coeffNeMul hh dX
    ((x9.mul x2).add ((x10.mul h9).mono (by linarith)))
  have x14 := coeffNe_sub_natDegree_mod hA.monic hA.natDegree_eq hA.coeffNeMul hh h16
    ((x9.mul x3).add ((x10.mul h10).mono (by linarith)))
  by_cases fn94 : evalDefEq R t0 s0 + evalDefEq R' t0 s0 * t1 = 0
  swap
  · exact ⟨q, qs, k1, R, R', hrep, ⟨h9.mono (by linarith), h10.mono (by linarith)⟩, fn94⟩
  by_cases h17 : evalDefEq x12 t0 s0 + evalDefEq (sub_mul_mul_sub G R') t0 s0 * t1 = 0
  swap
  · exact ⟨_, _, _, _, _, h14, ⟨x2.mono (by linarith), x3.mono (by linarith)⟩, h17⟩
  refine ⟨_, _, _, _, _, x11, ⟨x13.mono (by linarith), x14.mono (by linarith)⟩, ?_⟩
  rw [evalDef_mod_eq_evalDef h8, evalDef_mod_eq_evalDef h8]
  intro hz
  apply pow_ne_zero p hΔ
  simp only [evalDefEq, eval_add, eval_mul, eval_neg, eval_C, eval_pow, eval_zero] at hz fn94 h17
  linear_combination hz + ((m1.eval (C s0)).eval t0) * h17 + ((x6.eval (C s0)).eval t0) * fn94

end ExplicitBounds2.Curves
