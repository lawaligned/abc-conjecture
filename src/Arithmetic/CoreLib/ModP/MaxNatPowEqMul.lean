module

public import Arithmetic.CoreLib.ModP.MaxNatDegreeDef

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP.NSContinuousGeZero

variable {k : Type} [Field k]

@[simp] theorem elimEq_infty_eq (f g : k[X]) : elimEqGtSubMul OnePoint.infty f g = f := rfl
@[simp] theorem elimEq_onePoint_eq_sub (v : k) (f g : k[X]) : elimEqGtSubMul (v : OnePoint k) f g = g - C v * f := rfl
@[simp] theorem elimSub_infty_eq_sub (D : ℕ) (q : k[X]) : elimSubNatDegree OnePoint.infty D q = D - q.natDegree := rfl
@[simp] theorem elimSub_onePoint_eq_rootMultiplicity (v : k) (D : ℕ) (q : k[X]) : elimSubNatDegree (v : OnePoint k) D q = rootMultiplicity v q := rfl

theorem natDegree_le_maxNat2 (f g : k[X]) : f.natDegree ≤ maxNatDegreeDef f g := le_max_left _ _
theorem natDegree_le_maxNat (f g : k[X]) : g.natDegree ≤ maxNatDegreeDef f g := le_max_right _ _

theorem elimEq_natDegree_le_maxNat2 (l : OnePoint k) (f g : k[X]) : (elimEqGtSubMul l f g).natDegree ≤ maxNatDegreeDef f g := by
  induction l using OnePoint.rec with
  | infty => exact natDegree_le_maxNat2 f g
  | coe v =>
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_le_maxNat f g) ?_)
    exact (natDegree_C_mul_le _ _).trans (natDegree_le_maxNat2 f g)

theorem sum_mem_elimSub_le {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, elimSubNatDegree v D q ≤ D := by
  classical
  let S : Finset (OnePoint k) := q.roots.toFinset.map ⟨(↑), OnePoint.coe_injective⟩
  have hS : OnePoint.infty ∉ S := by simp [S]
  have h₁ : ∑ v ∈ N, elimSubNatDegree v D q ≤ ∑ v ∈ insert OnePoint.infty S, elimSubNatDegree v D q := by
    refine Finset.sum_le_sum_of_ne_zero fun v _ fn94 => ?_
    induction v using OnePoint.rec with
    | infty => exact Finset.mem_insert_self _ _
    | coe v =>
      refine Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨v, ?_, rfl⟩)
      rw [Multiset.mem_toFinset, mem_roots hq]
      exact (rootMultiplicity_pos hq).1 (Nat.pos_of_ne_zero fn94)
  have h₂ : ∑ v ∈ S, elimSubNatDegree v D q = q.roots.card := by
    rw [Finset.sum_map, ← Multiset.toFinset_sum_count_eq]
    exact Finset.sum_congr rfl fun v _ => (count_roots q).symm
  rw [Finset.sum_insert hS, h₂, elimSub_infty_eq_sub] at h₁
  have := card_roots' q
  omega

theorem elimSub_le {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (v : OnePoint k) : elimSubNatDegree v D q ≤ D := by
  simpa using sum_mem_elimSub_le hq hD {v}

theorem rootMultiplicity_pow_eq_mul {q : k[X]} (hq : q ≠ 0) (v : k) (n : ℕ) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  induction n with
  | zero => simp [rootMultiplicity_eq_zero]
  | succ n ih => rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq) hq), ih, Nat.succ_mul]

theorem elimSub_mul_pow_eq {q : k[X]} (hq : q ≠ 0) (v : OnePoint k) (D n : ℕ) :
    elimSubNatDegree v (n * D) (q ^ n) = n * elimSubNatDegree v D q := by
  induction v using OnePoint.rec with
  | infty => rw [elimSub_infty_eq_sub, elimSub_infty_eq_sub, natDegree_pow, Nat.mul_sub]
  | coe v => exact rootMultiplicity_pow_eq_mul hq v n

theorem maxNat_pow_eq_mul (f g : k[X]) (n : ℕ) : maxNatDegreeDef (f ^ n) (g ^ n) = n * maxNatDegreeDef f g := by
  rw [maxNatDegreeDef, maxNatDegreeDef, natDegree_pow, natDegree_pow, Nat.mul_max_mul_left]

theorem maxNat_eq_zero {f g : k[X]} (h : IsCoprime f g) {l : OnePoint k} (hl : elimEqGtSubMul l f g = 0) :
    maxNatDegreeDef f g = 0 := by
  induction l using OnePoint.rec with
  | infty =>
    obtain rfl : f = 0 := hl
    rw [maxNatDegreeDef, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 h)]
    rfl
  | coe v =>
    obtain rfl : g = C v * f := sub_eq_zero.1 hl
    have hf : f.natDegree = 0 := natDegree_eq_zero_of_isUnit (h.isUnit_of_dvd (dvd_mul_left _ _))
    have := natDegree_C_mul_le v f
    rw [maxNatDegreeDef]
    omega

theorem eq133 {f g : k[X]} (h : IsCoprime f g) {l l' : OnePoint k} (hl : elimEqGtSubMul l f g = 0)
    (hl' : elimEqGtSubMul l' f g = 0) : l = l' := by
  have h6 : ¬ (f = 0 ∧ g = 0) := fun e => not_isCoprime_zero_zero (e.1 ▸ e.2 ▸ h)
  induction l using OnePoint.rec with
  | infty =>
    induction l' using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd ⟨hl, by simpa [show f = 0 from hl] using hl'⟩ h6
  | coe v =>
    induction l' using OnePoint.rec with
    | infty => exact absurd ⟨hl', by simpa [show f = 0 from hl'] using hl⟩ h6
    | coe w =>
      have e : g = C v * f := sub_eq_zero.1 hl
      have e' : g = C w * f := sub_eq_zero.1 hl'
      have hf : f ≠ 0 := fun h0 => h6 ⟨h0, by simp [e, h0]⟩
      rw [C_injective (mul_right_cancel₀ hf (e.symm.trans e'))]

theorem mulAdd_eq_min_mul (a : ℕ) (b l : OnePoint k) {f g : k[X]} (hl : elimEqGtSubMul l f g ≠ 0) :
    mulAdd_sub_one a b l f g = min (a : ℤ) (2 * elimSubNatDegree b (maxNatDegreeDef f g) (elimEqGtSubMul l f g) - a) := ite_eq_right hl

theorem mulAdd_le (a : ℕ) (b l : OnePoint k) (f g : k[X]) : mulAdd_sub_one a b l f g ≤ a := by
  unfold mulAdd_sub_one
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem defOne_eq_gt_le (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : maxNatDegreeDef f g = 0) : defOnePointEq (fun _ => a) N f g ≤ (2 - N.card) * a := by
  classical
  have hc : ∀ v ∈ N, mulAdd_sub_one a v v f g ≤ (if elimEqGtSubMul v f g = 0 then 2 * (a : ℤ) else 0) - a := by
    intro v _
    split_ifs with fn94
    · linarith [mulAdd_le a v v f g]
    · have := elimSub_le fn94 (elimEq_natDegree_le_maxNat2 v f g) v
      rw [mulAdd_eq_min_mul a v v fn94]
      refine (min_le_right _ _).trans ?_
      omega
  have hcard : (N.filter fun v => elimEqGtSubMul v f g = 0).card ≤ 1 :=
    Finset.card_le_one.2 fun v fn94 w hw =>
      eq133 h (Finset.mem_filter.1 fn94).2 (Finset.mem_filter.1 hw).2
  have hs := Finset.sum_le_sum hc
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at hs
  have h6 : ((N.filter fun v => elimEqGtSubMul v f g = 0).card : ℤ) ≤ 1 := by exact_mod_cast hcard
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  simp only [defOnePointEq, mul5, id, hD]
  nlinarith

theorem defOne_eq_gt_eq (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hD : maxNatDegreeDef f g ≠ 0) :
    defOnePointEq (fun _ => a) N f g =
      ∑ v ∈ N, min (a : ℤ) (2 * elimSubNatDegree v (maxNatDegreeDef f g) (elimEqGtSubMul v f g) - a) - 2 * maxNatDegreeDef f g := by
  simp only [defOnePointEq, mul5, id]
  congr 1
  exact Finset.sum_congr rfl fun v _ => mulAdd_eq_min_mul a v v fun e => hD (maxNat_eq_zero h e)

theorem elimSub_maxNat_elimEq_le_maxNat {f g : k[X]} (h : IsCoprime f g) (hD : maxNatDegreeDef f g ≠ 0) (v : OnePoint k) :
    elimSubNatDegree v (maxNatDegreeDef f g) (elimEqGtSubMul v f g) ≤ maxNatDegreeDef f g :=
  elimSub_le (fun e => hD (maxNat_eq_zero h e)) (elimEq_natDegree_le_maxNat2 v f g) v

theorem defOne_eq_gt_le_card_mul_min (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hD : maxNatDegreeDef f g ≠ 0) :
    defOnePointEq (fun _ => a) N f g ≤ N.card * min (a : ℤ) (2 * maxNatDegreeDef f g - a) - 2 * maxNatDegreeDef f g := by
  rw [defOne_eq_gt_eq a N h hD, ← nsmul_eq_mul, ← Finset.sum_const]
  refine sub_le_sub_right (Finset.sum_le_sum fun v _ => min_le_min_left _ ?_) _
  have := elimSub_maxNat_elimEq_le_maxNat h hD v
  omega

theorem defOne_eq_gt_le_zero (a : ℕ) {N : Finset (OnePoint k)} (h2 : N.card = 2) {f g : k[X]}
    (h : IsCoprime f g) : defOnePointEq (fun _ => a) N f g ≤ 0 := by
  by_cases hD : maxNatDegreeDef f g = 0
  · simpa [h2] using defOne_eq_gt_le a N h hD
  · have := defOne_eq_gt_le_card_mul_min a N h hD
    rw [h2] at this
    omega

end CoreLib.ModP.NSContinuousGeZero
