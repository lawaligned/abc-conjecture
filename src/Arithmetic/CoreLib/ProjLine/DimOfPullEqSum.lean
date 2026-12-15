module

public import Arithmetic.CoreLib.ProjLine.DegNatDegreeLe

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib
namespace ProjLine
namespace NSDegNatDegree
open LatticeSystem.Sub FinSystem
variable {K : Type} [Field K] {M : FinSystem.{0} K} {ι : Type} {q : ℕ}

abbrev fn115 (q r e : ℕ) : ℕ := (e + q - 1 - r) / q

theorem lt_iff_mul_add {r : ℕ} (hr : r < q) {e j : ℕ} : j < fn115 q r e ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega

theorem eq_add3 {r : ℕ} (hr : r < q) (e : ℕ) : fn115 q r (e + q) = fn115 q r e + 1 := by
  rw [fn115, fn115, ← Nat.add_div_right _ (by omega : 0 < q)]
  congr 1
  omega

theorem mul14 {r : ℕ} (hr : r < q) (m : ℕ) : fn115 q r (q * m) = m := by
  refine eq_of_forall_lt_iff fun j => (lt_iff_mul_add hr).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ r) h) q.zero_le
  · have := Nat.mul_le_mul_left q (show j + 1 ≤ m from h)
    rw [mul_add] at this
    omega

def fn248 (e : ℕ) (r : Fin q) (j : Fin (fn115 q r e)) : Fin e := ⟨q * j + r, (lt_iff_mul_add r.2).1 j.2⟩

theorem bijective_fin_eq_gt (hq : 0 < q) (e : ℕ) :
    Function.Bijective fun p : Σ r : Fin q, Fin (fn115 q r e) => fn248 e p.1 p.2 := by
  constructor
  · rintro ⟨r, j⟩ ⟨r', j'⟩ h
    have h : q * j + r = q * j' + r' := congrArg Fin.val h
    obtain rfl : r = r' := Fin.ext <| by
      have := congrArg (· % q) h
      simpa [Nat.mod_eq_of_lt] using this
    obtain rfl : j = j' := Fin.ext (Nat.eq_of_mul_eq_mul_left hq (by omega))
    rfl
  · intro i
    exact ⟨⟨⟨i % q, Nat.mod_lt _ hq⟩, ⟨i / q, (lt_iff_mul_add (Nat.mod_lt _ hq)).2 (by rw [Nat.div_add_mod]; exact i.2)⟩⟩,
      Fin.ext (Nat.div_add_mod i q)⟩

theorem sum_fin_eq (hq : 0 < q) (e : ℕ) : ∑ r : Fin q, fn115 q r e = e := by
  simpa using Fintype.card_of_bijective (bijective_fin_eq_gt hq e)

theorem eq_mod_mod_lt_imp (hq : 0 < q) (r : Fin q) (e : ℕ) :
    (r = ⟨e % q, Nat.mod_lt _ hq⟩ → fn115 q r e = e / q ∧ fn115 q r (e + 1) = e / q + 1) ∧
      (r ≠ ⟨e % q, Nat.mod_lt _ hq⟩ → fn115 q r (e + 1) = fn115 q r e) := by
  have he := Nat.div_add_mod e q
  refine ⟨?_, fun hr => eq_of_forall_lt_iff fun j => ?_⟩
  · rintro rfl
    constructor <;> refine eq_of_forall_lt_iff fun j => (lt_iff_mul_add (Nat.mod_lt _ hq)).trans ?_
    · rw [← Nat.mul_lt_mul_left (b := j) hq]
      omega
    · rw [Nat.lt_succ_iff (m := j), ← Nat.mul_le_mul_left_iff (n := j) hq]
      omega
  · rw [lt_iff_mul_add r.2, lt_iff_mul_add r.2]
    have : q * j + r ≠ e := fun h => hr (Fin.ext (by simp [← h, Nat.mod_eq_of_lt]))
    omega

theorem pull_eq_eq (a : fn2 M) (e : ℕ) : a.pull q e = iInfPullbackSelMat (fn248 e) fun r : Fin q => a (fn115 q r e) := by
  refine iInf_congr fun r => congrArg (pullback · _) ?_
  ext j i
  simp [zero4, selMat, fn248, Fin.ext_iff]

theorem dimOf_pull_eq_sum (hq : 0 < q) (a : fn2 M) (e : ℕ) : dimOf (a.pull q e) = ∑ r : Fin q, dimOf (a (fn115 q r e)) := by
  rw [pull_eq_eq, dimOf_iInf_eq_sum (bijective_fin_eq_gt hq e)]

theorem pull_map_le (hq : 0 < q) {a a' : fn2 M} {e e' : ℕ} {t : Matrix (Fin e') (Fin e) K}
    (h : ∀ r' r : Fin q, (a (fn115 q r e)).map (t.submatrix (fn248 e' r') (fn248 e r)) ≤ a' (fn115 q r' e')) :
    (a.pull q e).map t ≤ a'.pull q e' := by
  rw [pull_eq_eq, pull_eq_eq]
  exact map_le_iInf _ fun r' => iInf_map_le (bijective_fin_eq_gt hq e) (h r')

theorem mul_expand_coeff_mul {P : K[X]} (hP : P.natDegree < q) (u : K[X]) (j : ℕ) {r : ℕ} (hr : r < q) :
    (P * expand K q u).coeff (q * j + r) = P.coeff r * u.coeff j := by
  induction u using Polynomial.induction_on' with
  | add u v hu fn94 => simp only [_root_.map_add (expand K q), mul_add, coeff_add, hu, fn94]
  | monomial m c =>
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial, mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_monomial,
      mul_comm m q]
    rcases lt_trichotomy m j with h | rfl | h
    · have := Nat.mul_le_mul_left q (show m + 1 ≤ j from h)
      rw [mul_add] at this
      rw [coeff_eq_zero_of_natDegree_lt (n := q * j + r - q * m) (by omega)]
      simp [h.ne]
    · simp [mul_comm]
    · have := Nat.mul_le_mul_left q (show j + 1 ≤ m from h)
      rw [mul_add] at this
      rw [ite_eq_right (by omega)]
      simp [h.ne']

theorem submatrix_eq_coeff_smul {f u : ι → K[X]} {P : K[X]} (hP : P.natDegree < q) (h : ∀ j, f j = P * expand K q (u j))
    (n : ℕ) (r : Fin q) : (fn86 f n).submatrix (fn248 n r) id = P.coeff r • fn86 u (fn115 q r n) := by
  ext i j
  exact (congrArg (coeff · _) (h j)).trans (mul_expand_coeff_mul hP (u j) i r.2)

theorem mulMatrix_pow_submatrix_eq (hq : 0 < q) (k e e' : ℕ) (r' r : Fin q) :
    (mulMatrix (X ^ k : K[X]) e e').submatrix (fn248 e' r') (fn248 e r) =
      (X ^ ((k + r) % q) : K[X]).coeff r' • mulMatrix (X ^ ((k + r) / q)) (fn115 q r e) (fn115 q r' e') := by
  refine submatrix_eq_coeff_smul (f := fun j => X ^ k * X ^ (fn248 e r j : ℕ)) (by simpa using Nat.mod_lt _ hq) (fun j => ?_) e' r'
  simp only [fn248, _root_.map_pow, expand_X, ← pow_mul, ← pow_add]
  congr 1
  have := Nat.div_add_mod (k + r) q
  rw [mul_add]
  omega

theorem mulMatrix_expand_submatrix_eq (u : K[X]) (e e' : ℕ) (r' r : Fin q) :
    (mulMatrix (expand K q u) e e').submatrix (fn248 e' r') (fn248 e r) =
      (X ^ (r : ℕ) : K[X]).coeff r' • mulMatrix u (fn115 q r e) (fn115 q r' e') := by
  refine submatrix_eq_coeff_smul (f := fun j => expand K q u * X ^ (fn248 e r j : ℕ)) (by simp) (fun j => ?_) e' r'
  simp only [fn248, map_mul, _root_.map_pow, expand_X, ← pow_mul, pow_add]
  ring

variable {a : fn2 M}

theorem pull_map_mulMatrix_pow (hq : 0 < q) (h : a.MapEqAddLe) {k e e' : ℕ} (hk : k + e ≤ e') :
    (a.pull q e).map (mulMatrix (X ^ k) e e') ≤ a.pull q e' := by
  refine pull_map_le hq fun r' r => ?_
  rw [mulMatrix_pow_submatrix_eq hq, coeff_X_pow]
  split_ifs with hr
  · rw [one_smul]
    refine map_mulMatrix_le h fun j hj => (lt_iff_mul_add r'.2).2 ?_
    have := Nat.div_add_mod (k + r) q
    rw [lt_iff_mul_add r.2] at hj
    rw [natDegree_X_pow, mul_add]
    omega
  · rw [zero_smul, map_zero_matrix_eq]
    exact bot_le

theorem pull_mapEq (hq : 0 < q) (h : a.MapEqAddLe) : (a.pull q).MapEqAddLe := fun α β e => by
  have : eqAddOne α β e = α • mulMatrix (X ^ 1) e (e + 1) + β • mulMatrix (X ^ 0) e (e + 1) := by
    ext i j
    simp [eqAdd_eq_mulMatrix_mul, mulMatrix, add_mul, mul_assoc]
  rw [this]
  exact (map_add_le_map _ _ _).trans (sup_le
    ((map_smul_le_map _ _ _).trans (pull_map_mulMatrix_pow hq h (by omega)))
    ((map_smul_le_map _ _ _).trans (pull_map_mulMatrix_pow hq h (by omega))))

theorem pull_add_pullback_mulMatrix (hq : 0 < q) {u : K[X]} (h : DegNatDegreeLe a u 1) (e : ℕ) :
    (a.pull q (e + q)).pullback (mulMatrix (expand K q u) e (e + q)) ≤ a.pull q e := by
  intro x hx
  rw [pull_eq_eq] at hx ⊢
  refine (mem_iInf_one_iff_comp_mem_one _).2 fun r => ?_
  rw [← h.comap_eq _ _ (eq_add3 r.2 e)]
  have hr : actOn M.W ((mulMatrix (expand K q u) e (e + q)).submatrix (fn248 _ r) id) x ∈ (a _).1 :=
    (mem_iInf_one_iff_comp_mem_one _).1 (mem_pullback_one_iff_actOn_mem_one.1 hx) r
  rw [actOn_eq_sum_actOn (bijective_fin_eq_gt hq e), Finset.sum_eq_single r (fun r' _ hr' => ?_) (by simp)] at hr
  · simpa [mulMatrix_expand_submatrix_eq] using hr
  · simp [mulMatrix_expand_submatrix_eq, coeff_X_pow, Fin.ext_iff.not.1 hr'.symm]

theorem mul_add_pow_eq (Λ : Struct34 K) (α β : K) :
    (C α * X + C β) ^ Λ.q = expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β)) := by
  rw [map_add, map_mul, expand_C, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Λ.eqPow, Λ.q_pos.ne']
  · have : C α * X + C β = C α * (X - C (-β / α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hα, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, ← Λ.eqPow, mul_sub, ← C_mul, ← map_mul, mul_div_cancel₀ _ hα, map_neg, C_neg,
      sub_neg_eq_add]

theorem ne_zero39 (Λ : Struct34 K) {α β : K} (h : (α, β) ≠ 0) : (Λ.φ α, Λ.φ β) ≠ 0 := by
  simpa using h

theorem pull_isSaturated (Λ : Struct34 K) (h : a.IsSaturated) : (a.pull Λ.q).IsSaturated := fun α β e h₀ => by
  have hmul := pull_mapEq Λ.q_pos (mapEq2 h)
  refine le_antisymm ?_ (map_le_iff_le_pullback.1 (hmul α β e))
  refine le_trans ?_ (pull_add_pullback_mulMatrix Λ.q_pos (DegNatDegreeLe.mulSum h (ne_zero39 Λ h₀)) e)
  have hq := Λ.q_pos
  have hl := natDegree_le_one α β
  rw [← mul_add_pow_eq, ← pow_sub_one_mul hq.ne', ← mulMatrix_mul_mulMatrix_eq _ (e' := e + 1) (by omega), ← pullback_eq_pullback_mul, eqAdd_eq_mulMatrix_mul]
  refine aux293 _ (map_le_iff_le_pullback.1 (map_mulMatrix_le hmul fun j hj => ?_))
  have := natDegree_pow_le.trans (Nat.mul_le_mul_left (Λ.q - 1) hl)
  omega

end NSDegNatDegree
end ProjLine
end CoreLib
