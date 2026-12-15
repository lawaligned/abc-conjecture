module

public import Arithmetic.CoreLib.DegreeFn.DataFinStructMul
public import Arithmetic.CoreLib.NSDef.WordNonnegZero
import Arithmetic.CoreLib.NSDef.OneStepEqAddSub
import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelToRealEqDimOf

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CoreLib
namespace NSDef3
open GlobalSystem ProjLine

theorem mulLog_le_mul_mul_mul {n H m : ℕ} (hn : n ≤ 4 * m ^ 2) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    mulLogMul n ≤ 12 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have h6 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have le24 : (2 * m : ℝ) ≤ 2 * H * m := by nlinarith
  have log : Real.log (2 * (4 * m ^ 2 : ℕ)) ≤ 3 * Real.log (2 * H * m) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) le24 3))
    rw [mul_pow]
    push_cast
    linarith [pow_le_pow_right₀ hm' (show 2 ≤ 3 by norm_num)]
  refine (monotone_mulLog hn).trans ((mul_le_mul_of_nonneg_left log (Nat.cast_nonneg _)).trans_eq ?_)
  push_cast
  ring

theorem zero_le12 (p : ℤ × ℤ) : 0 ≤ ht p := Real.log_natCast_nonneg _

theorem add_one_mul_add_one_add_mul {j R H : ℕ} (hj : j < 2 * R) (hH : 1 ≤ H) (p : ℤ × ℤ) :
    fn97 ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1)) (j + 1 + 2 * R) 1 +
        fn97 (j + 1 + (j + 1 + 2 * R)) (j + 1 + 2 * R) ((2 * H) ^ (2 * R)) +
        fn97 (j + 1 + (j + 1 + 2 * R)) (j + 1) 1 + fn97 (j + 1) 1 ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) ≤
      104 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) + 2 * (R + 1) * ht p := by
  have h6 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hj' : (j : ℝ) + 1 ≤ 2 * R := by exact_mod_cast hj
  have mul_mul_add : ∀ n ≤ 4 * (R + 1) ^ 2, mulLogMul n ≤ 12 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) := fun n hn => by
    exact_mod_cast mulLog_le_mul_mul_mul hn (Nat.le_add_left 1 R) hH
  have sq : ∀ n : ℕ, n ≤ 10 * R → n ≤ 4 * (R + 1) ^ 2 := fun n hn => by nlinarith
  have m₁ := mul_mul_add ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1) + (j + 1 + 2 * R)) (by
    rw [Nat.add_sub_cancel_left]
    nlinarith)
  have m₂ := mul_mul_add _ (sq (j + 1 + (j + 1 + 2 * R) + (j + 1 + 2 * R)) (by omega))
  have m₃ := mul_mul_add _ (sq (j + 1 + (j + 1 + 2 * R) + (j + 1)) (by omega))
  have m₄ := mul_mul_add _ (sq (j + 1 + 1) (by omega))
  have mul11 : (j + 1 + 2 * R) * (2 * R) * Real.log (2 * H) ≤ 8 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) :=
    mul_le_mul (by nlinarith) (Real.log_le_log (by positivity) (by nlinarith)) (Real.log_nonneg (by linarith))
      (by positivity)
  have ev : j * ht p ≤ 2 * (R + 1) * ht p := mul_le_mul_of_nonneg_right (by linarith) (zero_le12 p)
  simp only [fn97, Real.log_one, Real.log_pow, ← ht.eq_1]
  push_cast
  linarith

variable {A : GlobalSystem} (d : DegreeFn A) {k : ℕ} (E : Data2FinImpMatrixFin A k)

abbrev Def3 (P : Nat.Primes) : Type := {E' : Data2 (A.res P).M k // E.EqCastMatAnd P E'}

def eqEq16 (C : ℝ) : ℝ := ∑ v, d.D (E.z v) + C * E.eq_add ^ 2 * Real.log (2 * E.H * E.eq_add)

theorem wordNonneg_def_eq_gt {C : ℝ} (hC : d.DataFinLeMul C) {e : ℕ} (he : e ≤ 2 * E.eq_add + 1) (hR : 1 ≤ E.eq_add) :
    ∃ ε, WordNonnegZero d (E.fn138 e) (fun P (E' : Def3 E P) => E'.1.fn138 e) ε (2 * eqEq16 d E C) := by
  obtain ⟨deg, δ, nonneg, sum, imp2⟩ := hC E e he hR
  rw [Finset.sum_neg_distrib] at deg
  refine ⟨δ, struct40 E.toData2 E.fin e, nonneg, fun s => ?_, fun P E' => ?_⟩
  · rw [eqEq16]
    linarith [sum s]
  · rw [ModularVal.spread_eq_spread2, FinSystem.spread_eq_sub (red_le E P E'.1 E'.2 e), A.fintypeSubDimOfEq]
    linarith [imp2 P E'.1 E'.2, nonneg P]

theorem one_ne_zero3 (K : Type) [Field K] {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) : ((p.1 : K), (p.2 : K)) ≠ 0 :=
  fun h => (hp.map (Int.castRingHom K)).ne_zero_or_ne_zero.elim (· (congrArg Prod.fst h)) (· (congrArg Prod.snd h))

theorem eqAdd_eq_eqAdd {P : Nat.Primes} (E' : Def3 E P) : E'.1.eq_add = E.eq_add := by rw [Data2.eq_add, E'.2.2.2, Data2.eq_add]

def heightFn (C : ℝ) (p : ℤ × ℤ) : ℝ := (2 * E.eq_add + 1) * (2 * eqEq16 d E C) +
  (104 * (E.eq_add + 1) ^ 2 * Real.log (2 * E.H * (E.eq_add + 1)) + 2 * (E.eq_add + 1) * ht p)

theorem wordNonneg_oneNamespace_step_eqAdd {C : ℝ} (hC : d.DataFinLeMul C) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) {j : ℕ} (hj : j < 2 * E.eq_add) :
    ∃ ε, WordNonnegZero d ((E.eqGtTheoremPred.eq20 (oneNamespaceGlobalSystem p)).step (E.eq_add - j))
      (fun P (E' : Def3 E P) => (E'.1.eqGtTheoremPred.eq20 (p.1, p.2)).step (E.eq_add - j)) ε (heightFn d E C p) := by
  have hR : 1 ≤ E.eq_add := by omega
  have hH := NSFinMulTheorem.one_le13 E hR
  have size : (1 : ℝ) ≤ (2 * E.H) ^ (2 * E.eq_add) := one_le_pow₀ (by linarith [(Nat.one_le_cast (α := ℝ)).2 hH])
  have height : (1 : ℝ) ≤ (max p.1.natAbs p.2.natAbs : ℕ) ^ j := one_le_pow₀ (Nat.one_le_cast.2 (by
    rcases hp.ne_zero_or_ne_zero with h | h
    exacts [le_max_of_le_left (Int.natAbs_pos.2 h), le_max_of_le_right (Int.natAbs_pos.2 h)]))
  obtain ⟨_, start⟩ := wordNonneg_def_eq_gt d E hC (e := j + 1) (by omega) hR
  obtain ⟨_, middle⟩ := ((start.aux10 _).aux23 _ le_rfl (absLe_castMat_struct_one (j + 1) (j + 1 + 2 * E.eq_add))).pullback _ size
    (absLe_castMat_mulMatrix_prodLin E (j + 1) _)
  have x2 := middle.aux23 _ height (absLe_binaryMonomials_add_one_max_one p j)
  rw [oneNamespaceGlobalSystem, one_step_eqAdd_sub E.toData2 E.cast (one_ne_zero3 ℚ hp) hj]
  refine ⟨_, (x2.congr fun P E' => ?_).mono ?_⟩
  · have step := one_step_eqAdd_sub E'.1 E'.2.1 (one_ne_zero3 _ hp) (j := j) (by rwa [eqAdd_eq_eqAdd])
    rwa [E'.2.2.2, eqAdd_eq_eqAdd] at step
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have count : ((j + 1 + 2 * E.eq_add - (j + 1) + 1 : ℕ) : ℝ) = 2 * E.eq_add + 1 := by
    rw [Nat.add_sub_cancel_left]
    push_cast
    rfl
  rw [heightFn, count]
  linarith [add_one_mul_add_one_add_mul hj hH p]

end NSDef3
end CoreLib
