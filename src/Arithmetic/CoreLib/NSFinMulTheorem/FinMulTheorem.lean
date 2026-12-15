module

public import Arithmetic.CoreLib.DegreeFn.SubSumTrivEq
import Arithmetic.CoreLib.LatticeSystem.EqOneZeroTheoremCommRing
import Arithmetic.CoreLib.FinSystem.MemIInfOneIff

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib
namespace NSFinMulTheorem
open ProjLine LatticeSystem.Sub
variable {k : ℕ}

abbrev FinMulTheorem (R : Fin k → ℕ) : Type := Σ v, Fin (2 * R v)

theorem card_finMul_eq_mul (R : Fin k → ℕ) : Fintype.card (FinMulTheorem R) = 2 * ∑ v, R v := by
  simp [Finset.mul_sum]

def co (field40 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) (e : ℕ) : Matrix (FinMulTheorem R) (Fin e) ℤ :=
  fun i j => (trunc ℤ (2 * R i.1) e * linFactorZeroPow (field40 i.1).adjugate e) i.2 j

section Field
variable {K : Type} [Field K] {M : FinSystem.{0} K}

def lam (z : Fin k → M.F) (R : Fin k → ℕ) : M.Sub (FinMulTheorem R) := boxProd fun i => (z i.1).step (R i.1 - i.2)

theorem castMat_trunc_mul_linFactor {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (q e : ℕ) :
    castMat K (trunc ℤ q e * linFactorZeroPow g.adjugate e) = truncMulInv (castMat K g) q e := by
  have inv : linFactorZeroPow g.adjugate e * linFactorZeroPow g e = 1 := by
    rw [← linFactor_mul_eq_linFactor_mul_linFactor, Matrix.mul_adjugate, hg, one_smul, linFactor_one_matrix_fin_eq_one]
  have h6 := congrArg (fun t => t.map (Int.castRingHom K)) inv
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), linFactor_map_eq_linFactor_map _ g] at h6
  have cut : (trunc ℤ q e).map (Int.castRingHom K) = trunc K q e := by
    ext i j
    simp [trunc]
  rw [truncMulInv, ← cut]
  exact (Matrix.map_mul (f := Int.castRingHom K)).trans (congrArg _ (Matrix.inv_eq_left_inv h6).symm)

variable (D : Data2 M k) {field40 : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem castMat_field_eq_gt (hg : ∀ v, D.g v = castMat K (field40 v)) (one : ∀ v, (field40 v).det = 1) (e : ℕ) :
    castMat K (co field40 D.R e) = Matrix.of fun i j => truncMulInv (D.g i.1) (2 * D.R i.1) e i.2 j := by
  ext i j
  rw [Matrix.of_apply, hg, ← castMat_trunc_mul_linFactor (one i.1)]
  rfl

theorem eq554 (hg : ∀ v, D.g v = castMat K (field40 v)) (one : ∀ v, (field40 v).det = 1) (e : ℕ) :
    D.fn138 e = (lam D.z D.R).pullback (castMat K (co field40 D.R e)) := by
  refine eq213 fun x => ?_
  simp only [D.eq_iInf_boxProd_pullback, castMat_field_eq_gt D hg one, FinSystem.mem_iInf_one_iff, mem_pullback_one_iff_actOn_mem_one, boxProdFinMulEqGt, lam, mem_boxProd_one_iff_eq_gt_mem, Sigma.forall]
  rfl

theorem top_sub_fin_map (hg : ∀ v, D.g v = castMat K (field40 v)) (one : ∀ v, (field40 v).det = 1) {e : ℕ} (he : 2 * D.eq_add ≤ e) :
    (⊤ : M.Sub (Fin e)).map (castMat K (co field40 D.R e)) = ⊤ := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + ∑ v, 2 * D.R v :=
    ⟨e - 2 * D.eq_add, by rw [← Finset.mul_sum]; exact (Nat.sub_add_cancel he).symm⟩
  rw [castMat_field_eq_gt D hg one]
  exact (matrix_fin_add_sum D.g D.det D.field16 (fun v => 2 * D.R v) e).1
end Field

theorem abs_mul_add_coeff {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (i : ℕ) : |(p * (C a * X + C b)).coeff i| ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  have term : ∀ {c : ℤ} (_ : |c| ≤ H) j, |p.coeff j * c| ≤ B * H := fun hc j =>
    (abs_mul _ _).trans_le (mul_le_mul (hp j) hc (abs_nonneg _) hB)
  have fn128 : |(p * C a * X).coeff i| ≤ B * H := by
    cases i with
    | zero => simpa using mul_nonneg hB ((abs_nonneg _).trans ha)
    | succ i => simpa only [coeff_mul_X, coeff_mul_C] using term ha i
  rw [mul_add, ← mul_assoc, coeff_add, coeff_mul_C]
  linarith [abs_add_le ((p * C a * X).coeff i) (p.coeff i * b), term hb i]

theorem abs_mul_add_pow {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (n i : ℕ) : |(p * (C a * X + C b) ^ n).coeff i| ≤ B * (2 * H) ^ n := by
  induction n generalizing i with
  | zero => simpa using hp i
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact abs_mul_add_coeff ih ha hb i

theorem aux206 {g : Matrix (Fin 2) (Fin 2) ℤ} {H : ℤ} (hg : ∀ i j, |g i j| ≤ H) (e : ℕ) (i j : Fin e) :
    |linFactorZeroPow g e i j| ≤ (2 * H) ^ (e - 1) := by
  have one : ∀ i, |(1 : ℤ[X]).coeff i| ≤ 1 := fun i => by
    rw [coeff_one]
    split_ifs <;> simp
  have h := abs_mul_add_pow (abs_mul_add_pow one (hg 0 0) (hg 0 1) j) (hg 1 0) (hg 1 1) (e - 1 - j) i
  rwa [one_mul, one_mul, ← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt j.2)] at h

open GlobalSystem hiding X
variable {A : GlobalSystem} (E : Data2FinImpMatrixFin A k)

theorem abs_field_abs_le (v : Fin k) (i j : Fin 2) : |E.field40 v i j| ≤ E.H := by
  have le : (E.field40 v i j).natAbs ≤ supEqGtOneNatAbs (E.field40 v) :=
    Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.field40 v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)

theorem one_le13 (hR : 1 ≤ E.eq_add) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero : E.field40 v = 0 := by
    ext i j
    simpa [h] using abs_field_abs_le E v i j
  simpa [zero] using E.one v

theorem absLe_castMat_field_mul (e : ℕ) : AbsLeDef (castMat ℚ (co E.field40 E.R e)) ((2 * E.H) ^ (e - 1)) := by
  rintro ⟨v, i⟩ j
  have adj : ∀ a b, |(E.field40 v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using abs_field_abs_le E v _ _
  have int : |co E.field40 E.R e ⟨v, i⟩ j| ≤ (2 * E.H) ^ (e - 1) := by
    rw [co, Matrix.mul_apply]
    by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using aux206 adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  simp only [Matrix.map_apply]
  exact_mod_cast int

theorem struct_lam : A.Struct70 (lam E.z E.R) := struct_boxProd2 fun i => (E.fin i.1).2 _

theorem red_lam_eq_lam (P : Nat.Primes) : A.red P (lam E.z E.R) = lam (fun v => A.pushforwardEqRes P (E.z v)) E.R := red_boxProd_eq_boxProd P _

theorem sum_mem_ioc_sub_eq_sum_mem2 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem degAdd_lam_eq_sum (d : DegreeFn A) (ν : Struct24 A) : d.degAddSum ν (lam E.z E.R) = ∑ v, -d.subSumMem ν (E.z v) := by
  rw [lam, d.degAdd_boxProd_eq_sum ν fun i : FinMulTheorem E.R => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [d.subSum_eq_sub_sum ν (E.fin v) (E.int v), neg_neg, sum_mem_ioc_sub_eq_sum_mem2 _ fun a => d.degAddSum ν ((E.z v).step a),
    Finset.sum_range]

end NSFinMulTheorem
end CoreLib
