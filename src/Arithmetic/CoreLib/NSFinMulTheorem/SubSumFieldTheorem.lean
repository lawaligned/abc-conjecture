module

public import Arithmetic.CoreLib.NSFinMulTheorem.CastMatSubSumEqSubSum
public import Arithmetic.CoreLib.NSFinMulTheorem.FinMulTheorem

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib
namespace NSFinMulTheorem
open GlobalSystem ProjLine LatticeSystem.Sub

theorem mul_one_le_mul {e R H m : ℕ} (he : e ≤ 3 * m) (hR : R ≤ m) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    mul_mul_add e (2 * R) ((2 * H) ^ (e - 1)) ≤ 90 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have h6 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have le24 : (2 * m : ℝ) ≤ 2 * H * m := by nlinarith
  have h8 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have h9 : Real.log (2 * H) ≤ Real.log (2 * H * m) := Real.log_le_log (by positivity) (by nlinarith)
  have h10 : Real.log (2 * (7 * m : ℕ)) ≤ 4 * Real.log (2 * H * m) := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) le24 4))
    rw [mul_pow]
    push_cast
    linarith [le_self_pow₀ hm' four_ne_zero]
  have count : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 6 * m ^ 2 := by
    have : 2 * R * (e - 1) ≤ 2 * m * (3 * m) := Nat.mul_le_mul (by omega) (by omega)
    exact (by exact_mod_cast this : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 2 * m * (3 * m)).trans_eq (by ring)
  have first := mul_le_mul count h9 h8 (by positivity)
  have second : mulLogMul (e + 2 * (2 * R)) ≤ 28 * m ^ 2 * Real.log (2 * H * m) := by
    refine (monotone_mulLog (show e + 2 * (2 * R) ≤ 7 * m by omega)).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left h10 (Nat.cast_nonneg (7 * m))
    have h₂ := mul_le_mul_of_nonneg_right (le_self_pow₀ hm' two_ne_zero) (h8.trans h9)
    rw [mulLogMul]
    push_cast at h₁ ⊢
    linarith
  rw [mul_mul_add, Real.log_pow, ← mul_assoc]
  linarith

variable {A : GlobalSystem} {k : ℕ} (E : Data2FinImpMatrixFin A k)

abbrev fn245 (e : ℕ) : A.M.Sub (Fin e ⊕ FinMulTheorem E.R) := aux51 ⊤ (lam E.z E.R)
abbrev subSumFieldTheorem (e : ℕ) : Matrix (FinMulTheorem E.R) (Fin e ⊕ FinMulTheorem E.R) ℤ := sub_sumLog (co E.field40 E.R e)

theorem eq517 (e : ℕ) : E.fn138 e = (lam E.z E.R).pullback (castMat ℚ (co E.field40 E.R e)) :=
  eq554 E.toData2 E.cast E.one e

theorem eq_red_lam_pullback {P : Nat.Primes} {E' : Data2 (A.res P).M k} (h : E.EqCastMatAnd P E') (e : ℕ) :
    E'.fn138 e = (A.red P (lam E.z E.R)).pullback (castMat _ (co E.field40 E.R e)) := by
  rw [eq554 E' h.1 E.one, red_lam_eq_lam, h.2.2, funext h.2.1]

theorem red_le {P : Nat.Primes} {E' : Data2 (A.res P).M k} (h : E.EqCastMatAnd P E') (e : ℕ) :
    A.red P (E.fn138 e) ≤ E'.fn138 e := by
  rw [eq517, eq_red_lam_pullback E h, ← top_inf_eq (pullback _ (lam E.z E.R))]
  exact (red_pullback_castMat_le P _ ⊤ _).trans inf_le_right

variable (d : DegreeFn A)

include d in
theorem dimOf_sub_dimOf_le_relIncl_subSum {P : Nat.Primes} {E' : Data2 (A.res P).M k} (h : E.EqCastMatAnd P E') (e : ℕ) :
    FinSystem.dimOf (E'.fn138 e) - FinSystem.dimOf (E.fn138 e) ≤ A.relInclOfMapCastMatInclOf P (subSumFieldTheorem E e) (fn245 E e) := by
  rw [eq517, eq_red_lam_pullback E h]
  exact dimOf_eq_res_red _ d (struct_lam E) P

theorem sum_sub_subSum_sub_degAdd_aux_subSum (ν : Struct24 A) {e m : ℕ} (hR : 1 ≤ E.eq_add) (he : e ≤ 3 * m) (hm : E.eq_add ≤ m)
    (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    ∑ v, -d.subSumMem ν (E.z v) - d.degAddSum ν (aux23 (subSumFieldTheorem E e) (fn245 E e)) + ∑ ℓ ∈ s, Real.log ℓ * A.relInclOfMapCastMatInclOf ℓ (subSumFieldTheorem E e) (fn245 E e) -
      90 * m ^ 2 * Real.log (2 * E.H * m) ≤ d.degAddSum ν (E.fn138 e) := by
  have hH := one_le13 E hR
  have one : (1 : ℝ) ≤ (2 * E.H) ^ (e - 1) := one_le_pow₀ (by linarith [(Nat.one_le_cast (α := ℝ)).2 hH])
  have law := degAdd_sub_degAdd_aux (co E.field40 E.R e) d ν (struct_lam E) one (absLe_castMat_field_mul E e) s hs
  rw [degAdd_lam_eq_sum, Fintype.card_fin, card_finMul_eq_mul, ← Data2.eq_add, ← eq517] at law
  linarith [mul_one_le_mul he hm (hR.trans hm) hH]

theorem sum_sub_subSum_sub (ν : Struct24 A) {e : ℕ} (he : 2 * E.eq_add ≤ e) :
    ∑ v, -d.subSumMem ν (E.z v) - 90 * e ^ 2 * Real.log (2 * E.H * e) ≤ d.degAddSum ν (E.fn138 e) := by
  rcases Nat.eq_zero_or_pos E.eq_add with hR | hR
  · have empty : IsEmpty (FinMulTheorem E.R) := Fintype.card_eq_zero_iff.1 (by rw [card_finMul_eq_mul, ← Data2.eq_add, hR])
    have top : lam E.z E.R = ⊤ := by rw [lam, ← boxProd_eq_gt_top, Subsingleton.elim (fun _ : FinMulTheorem E.R => _) _]
    have log : 0 ≤ Real.log (2 * E.H * e) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * e)
    rw [← degAdd_lam_eq_sum, eq517, top, top_sub_pullback_eq_top, d.degAdd_top_sub_eq, d.degAdd_top_sub_eq, zero_sub, neg_nonpos]
    positivity
  · have law := sum_sub_subSum_sub_degAdd_aux_subSum E d ν (e := e) (m := e) hR (by omega) (by omega) ∅ (Finset.disjoint_empty_left _)
    rwa [aux23, castMat_subSum_eq_subSum, top_sub_oplus_map _ _ (top_sub_fin_map E.toData2 E.cast E.one he), d.degAdd_top_sub_eq, sub_zero,
      Finset.sum_empty, add_zero] at law

theorem sum_sub_add_sum (hR : 1 ≤ E.eq_add) {e : ℕ} (he : e ≤ 2 * E.eq_add + 1) (s : Finset Nat.Primes) :
    ∑ v, -d.D (E.z v) + ∑ P ∈ s, A.relInclOfMapCastMatInclOf P (subSumFieldTheorem E e) (fn245 E e) * Real.log P -
      90 * E.eq_add ^ 2 * Real.log (2 * E.H * E.eq_add) ≤ d.deg (E.fn138 e) := by
  have law := sum_sub_subSum_sub_degAdd_aux_subSum E d (Struct24.triv A) (e := e) hR (by omega) le_rfl s (Finset.disjoint_empty_right _)
  simp only [d.degAdd_triv_eq_deg, d.subSum_triv_eq, mul_comm (Real.log _) (A.relInclOfMapCastMatInclOf _ _ _)] at law
  linarith [d.nonpos _ (struct_map_sub (castMat ℚ (subSumFieldTheorem E e)) (struct_aux2 struct_top_sub (struct_lam E)))]

end NSFinMulTheorem
end CoreLib
