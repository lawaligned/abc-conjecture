module

public import Arithmetic.CoreLib.ModP.ImpEndImp

@[expose] public section

open Polynomial
noncomputable section
namespace CoreLib.ModP.NSAlg
variable {K : Type} [Field K]

abbrev fn30 : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
abbrev genPt (c : K) : RatFunc K := RatFunc.X - RatFunc.C c

theorem sub_eq_genPt (c : K) : fn30 (X - C c) = genPt c := by simp
theorem ne_zero43 {p : K[X]} (h : p ≠ 0) : fn30 p ≠ 0 := RatFunc.algebraMap_ne_zero h
theorem genPt_ne_zero (c : K) : genPt c ≠ 0 := sub_eq_genPt c ▸ ne_zero43 (X_sub_C_ne_zero c)
theorem denom_mul_eq_num (r : RatFunc K) : fn30 r.denom * r = fn30 r.num := by
  have h := ne_zero43 r.denom_ne_zero
  rw [mul_comm, ← eq_div_iff h, r.num_div_denom]

theorem onePoint_div {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : Eq15 (c : OnePoint K) (fn30 p / fn30 q) :=
  fun h => hq (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h)

theorem infty_iff_intDegree_le {r : RatFunc K} : Eq15 OnePoint.infty r ↔ r.intDegree ≤ 0 := Iff.rfl

theorem mul13 {s : OnePoint K} {r r' : RatFunc K} (h : Eq15 s r) (h' : Eq15 s r') : Eq15 s (r * r') := by
  induction s using OnePoint.rec with
  | infty =>
    rw [infty_iff_intDegree_le] at *
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    rcases eq_or_ne r' 0 with rfl | hr'
    · simp
    rw [RatFunc.intDegree_mul hr hr']; omega
  | coe c =>
    intro h₀
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd r r') h₀
    rw [eval_mul] at this
    exact mul_ne_zero h h' this

theorem add6 {s : OnePoint K} {r r' : RatFunc K} (h : Eq15 s r) (h' : Eq15 s r') : Eq15 s (r + r') := by
  induction s using OnePoint.rec with
  | infty =>
    rw [infty_iff_intDegree_le] at *
    rcases eq_or_ne r' 0 with rfl | hr'
    · simpa using h
    rcases eq_or_ne (r + r') 0 with h₀ | h₀
    · simp [h₀]
    exact (RatFunc.intDegree_add_le hr' h₀).trans (max_le h h')
  | coe c =>
    intro h₀
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd r r') h₀
    rw [eval_mul] at this
    exact mul_ne_zero h h' this

theorem aux281 (s : OnePoint K) (a : K) : Eq15 s (RatFunc.C a) := by
  induction s using OnePoint.rec with
  | infty => simp [infty_iff_intDegree_le]
  | coe c => simp [Eq15]

def Alg (s : OnePoint K) : Subalgebra K (RatFunc K) where
  carrier := {r | Eq15 s r}
  mul_mem' := mul13
  add_mem' := add6
  algebraMap_mem' := aux281 s

theorem mem_alg_iff {s : OnePoint K} {r : RatFunc K} : r ∈ Alg s ↔ Eq15 s r := Iff.rfl
theorem mem_alg_onePoint (c : K) (p : K[X]) : fn30 p ∈ Alg (c : OnePoint K) := by simp [mem_alg_iff, Eq15]
theorem genPt_mem_alg_onePoint (c c' : K) : genPt c' ∈ Alg (c : OnePoint K) := sub_eq_genPt c' ▸ mem_alg_onePoint c _
theorem div_mem_alg_onePoint {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : fn30 p / fn30 q ∈ Alg (c : OnePoint K) :=
  onePoint_div p hq
theorem inv_mem2 {c : K} {q : K[X]} (hq : q.eval c ≠ 0) : (fn30 q)⁻¹ ∈ Alg (c : OnePoint K) := by
  simpa using div_mem_alg_onePoint 1 hq
theorem genPt_pow_mem_alg (c : K) {a : ℤ} (ha : 0 ≤ a) : genPt c ^ a ∈ Alg (c : OnePoint K) := by
  lift a to ℕ using ha
  rw [zpow_natCast]
  exact pow_mem (genPt_mem_alg_onePoint c c) a

theorem pow_ratFunc_intDegree_eq (a : ℤ) : (RatFunc.X ^ a : RatFunc K).intDegree = a := by
  have h (n : ℕ) : (RatFunc.X ^ n : RatFunc K).intDegree = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  rcases a with n | n
  · simpa using h n
  · rw [zpow_negSucc, RatFunc.intDegree_inv, h]; rfl

theorem pow_mul_div_mem_alg_infty_onePoint (a : ℤ) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    RatFunc.X ^ a * (fn30 p / fn30 q) ∈ Alg (OnePoint.infty : OnePoint K) ↔ a + p.natDegree ≤ q.natDegree := by
  rw [mem_alg_iff, infty_iff_intDegree_le, RatFunc.intDegree_mul (zpow_ne_zero _ RatFunc.X_ne_zero)
    (div_ne_zero (ne_zero43 hp) (ne_zero43 hq)), RatFunc.intDegree_div (ne_zero43 hp) (ne_zero43 hq),
    pow_ratFunc_intDegree_eq, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega
theorem pow_mul_div_mem (a : ℤ) {p q : K[X]} (hq : q ≠ 0) (h : a + p.natDegree ≤ q.natDegree) :
    RatFunc.X ^ a * (fn30 p / fn30 q) ∈ Alg (OnePoint.infty : OnePoint K) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · exact (pow_mul_div_mem_alg_infty_onePoint a hp hq).2 h
theorem pow_mem_alg_infty {a : ℤ} (ha : a ≤ 0) : RatFunc.X ^ a ∈ Alg (OnePoint.infty : OnePoint K) := by
  rwa [mem_alg_iff, infty_iff_intDegree_le, pow_ratFunc_intDegree_eq]

theorem sub_pow_dvd2 {c : K} {p : K[X]} {j : ℕ} {r : RatFunc K} (hr : r ∈ Alg (c : OnePoint K))
    (h : fn30 p = genPt c ^ j * r) : (X - C c) ^ j ∣ p := by
  have hc : IsCoprime ((X - C c) ^ j) r.denom :=
    ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun hd => hr (dvd_iff_isRoot.1 hd)).pow_left
  refine hc.dvd_of_dvd_mul_left ⟨r.num, RatFunc.algebraMap_injective K ?_⟩
  rw [map_mul, map_mul, map_pow, sub_eq_genPt, h, ← denom_mul_eq_num r]
  ring

theorem eq_zero11 {c : K} {e : ℕ} (a : Fin e → K) (j : Fin e)
    (h : (X - C c) ^ ((j : ℕ) + 1) ∣ ∑ i : Fin e, a i • (X - C c) ^ (i : ℕ)) : a j = 0 := by
  have h' := _root_.map_dvd (taylorAlgHom c) h
  simp only [map_pow, map_sum, map_smul, map_sub, taylorAlgHom_apply, taylor_X, taylor_C, add_sub_cancel_right] at h'
  have := X_pow_dvd_iff.1 h' j (Nat.lt_succ_self _)
  simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this

section Sec129
variable {k : ℕ} (b : Fin k → K) (n : Fin k → ℕ)
def prodSubPow : K[X] := ∏ v, (X - C (b v)) ^ n v
theorem prodSub_monic : (prodSubPow b n).Monic := monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
theorem prodSub_ne_zero : prodSubPow b n ≠ 0 := (prodSub_monic b n).ne_zero
theorem prodSub_natDegree_eq_sum : (prodSubPow b n).natDegree = ∑ v, n v := by
  rw [prodSubPow, natDegree_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _]
  simp [natDegree_pow]
variable {b}
theorem prodSub_eval_ne_zero {s : K} (hs : ∀ v, s ≠ b v) : (prodSubPow b n).eval s ≠ 0 := by
  rw [prodSubPow, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun v _ => by simp [sub_eq_zero, hs v]
theorem eval_ne_zero_and (hb : Function.Injective b) (v : Fin k) :
    ∃ q : K[X], q.eval (b v) ≠ 0 ∧ prodSubPow b n = (X - C (b v)) ^ n v * q := by
  refine ⟨∏ w ∈ Finset.univ.erase v, (X - C (b w)) ^ n w, ?_, (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm⟩
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
  simp [sub_eq_zero, hb.eq_iff, (Finset.ne_of_mem_erase hw).symm]
end Sec129

end CoreLib.ModP.NSAlg
