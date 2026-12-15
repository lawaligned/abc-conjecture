module

public import Arithmetic.CoreLib.Counting.ExistsSignTypeEq

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open Fintype (card)
noncomputable section
variable {D i j lo hi lo' hi' : ℕ} {H : ℕ → ℕ} {P : fn292 → Prop} {a b w : GroupRing} {ι : Type}

private lemma add_eq_add31 (e e' : fn292) : fn149 (e + e') = fn149 e + fn149 e' :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
private lemma single_eq (i : ℕ) (k : ℤ) : fn149 (Finsupp.single i k) = k := Finsupp.sum_single_index rfl
private lemma zero_eq_zero33 : fn149 0 = 0 := rfl
private lemma eq_sum_mem_range2 {e : fn292} (h : ∀ j ∈ e.support, j < i) : fn149 e = ∑ k ∈ range i, e k :=
  Finsupp.sum_of_support_subset e (fun j hj => mem_range.2 (h j hj)) _ fun _ _ => rfl
private lemma eq_sum_mem_natAbs {e : fn292} {s : Finset ℕ} (h : e.support ⊆ s) : fn115 e = ∑ k ∈ s, (e k).natAbs :=
  Finsupp.sum_of_support_subset e h _ fun _ _ => rfl
private lemma add_le_add16 (e e' : fn292) : fn115 (e + e') ≤ fn115 e + fn115 e' := by
  rw [eq_sum_mem_natAbs (Finsupp.support_add (g₁ := e) (g₂ := e')), eq_sum_mem_natAbs (e := e) subset_union_left,
    eq_sum_mem_natAbs (e := e') subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun k _ => Int.natAbs_add_le _ _
private lemma single_eq_natAbs (i : ℕ) (k : ℤ) : fn115 (Finsupp.single i k) = k.natAbs := Finsupp.sum_single_index rfl
private lemma natAbs_le (e : fn292) (k : ℕ) : (e k).natAbs ≤ fn115 e := by
  rw [eq_sum_mem_natAbs (subset_insert k e.support)]
  exact single_le_sum (f := fun k => (e k).natAbs) (fun _ _ => Nat.zero_le _) (mem_insert_self _ _)

private lemma groupRing_eq_single_zero (z : ℤ) : (z : GroupRing) = AddMonoidAlgebra.single 0 z := by
  rw [AddMonoidAlgebra.intCast_def, Int.cast_id]
private lemma eq_sum_mem_support_single_coeff (w : GroupRing) : w = ∑ e ∈ w.coeff.support, AddMonoidAlgebra.single e (w.coeff e) :=
  (AddMonoidAlgebra.sum_coeff_single w).symm

private def wt (D : ℕ) (e : fn292) : ℝ := 2 ^ ((fn115 e : ℝ) / D)
private lemma one_le27 (D : ℕ) (e : fn292) : 1 ≤ wt D e := Real.one_le_rpow one_le_two (by positivity)
private lemma zero_le65 (D : ℕ) (e : fn292) : 0 ≤ wt D e := zero_le_one.trans (one_le27 D e)
private lemma add_le_mul (D : ℕ) (e e' : fn292) : wt D (e + e') ≤ wt D e * wt D e' := by
  unfold wt
  rw [← Real.rpow_add two_pos, ← add_div]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg D))
  exact_mod_cast add_le_add16 e e'
private lemma nrm_eq_sum_mem {s : Finset fn292} (h : w.coeff.support ⊆ s) :
    nrm D w = ∑ e ∈ s, |(w.coeff e : ℝ)| * wt D e :=
  Finsupp.sum_of_support_subset w.coeff h _ fun _ _ => by simp
private lemma nrm_single_eq_abs (e : fn292) (z : ℤ) : nrm D (AddMonoidAlgebra.single e z) = |(z : ℝ)| * wt D e := by
  rw [nrm, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), wt]
private lemma abs_coeff_abs_mul (e : fn292) : |(w.coeff e : ℝ)| * wt D e ≤ nrm D w := by
  rw [nrm_eq_sum_mem (subset_insert e w.coeff.support)]
  exact single_le_sum (f := fun e => |(w.coeff e : ℝ)| * wt D e)
    (fun e _ => mul_nonneg (abs_nonneg _) (zero_le65 D e)) (mem_insert_self _ _)
private lemma sum_mem_support_abs : ∑ e ∈ w.coeff.support, |(w.coeff e : ℝ)| ≤ nrm D w := by
  rw [nrm_eq_sum_mem Subset.rfl]
  exact sum_le_sum fun e _ => le_mul_of_one_le_right (abs_nonneg _) (one_le27 D e)

lemma zero_le_nrm (D w) : 0 ≤ nrm D w :=
  (mul_nonneg (abs_nonneg _) (zero_le65 D 0)).trans (abs_coeff_abs_mul (w := w) 0)
@[simp] lemma nrm_zero_eq_zero : nrm D 0 = 0 := by simp [nrm]
@[simp] lemma nrm_one_eq_one : nrm D 1 = 1 := by simp [AddMonoidAlgebra.one_def, nrm_single_eq_abs, wt, fn115]
@[simp] lemma nrm_sub_eq_nrm : nrm D (-w) = nrm D w := by
  rw [nrm_eq_sum_mem (w := -w) (s := w.coeff.support) (by simp), nrm_eq_sum_mem (w := w) Subset.rfl]
  simp
lemma nrm_add_le_nrm : nrm D (a + b) ≤ nrm D a + nrm D b := by
  have h : (a + b).coeff.support ⊆ a.coeff.support ∪ b.coeff.support := by
    rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [nrm_eq_sum_mem h, nrm_eq_sum_mem (w := a) subset_union_left, nrm_eq_sum_mem (w := b) subset_union_right,
    ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [← add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (zero_le65 D e)
private lemma nrm_sum_mem_le_sum_mem_nrm (s : Finset ι) (f : ι → GroupRing) : nrm D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nrm D (f i) :=
  Finset.le_sum_of_subadditive (nrm D) nrm_zero_eq_zero.le (fun _ _ => nrm_add_le_nrm) s f
lemma nrm_mul_le_nrm : nrm D (a * b) ≤ nrm D a * nrm D b := by
  conv_lhs => rw [eq_sum_mem_support_single_coeff a, eq_sum_mem_support_single_coeff b, sum_mul_sum]
  rw [nrm_eq_sum_mem (w := a) Subset.rfl, nrm_eq_sum_mem (w := b) Subset.rfl, sum_mul_sum]
  refine (nrm_sum_mem_le_sum_mem_nrm _ _).trans (sum_le_sum fun e _ => (nrm_sum_mem_le_sum_mem_nrm _ _).trans (sum_le_sum fun e' _ => ?_))
  rw [AddMonoidAlgebra.single_mul_single, nrm_single_eq_abs, Int.cast_mul, abs_mul, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (add_le_mul D e e') (by positivity)
lemma nrm_sum_mem_le (s : Finset ι) (f : ι → GroupRing) : nrm D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nrm D (f i) := nrm_sum_mem_le_sum_mem_nrm s f
lemma nrm_prod_mem_le (s : Finset ι) (f : ι → GroupRing) : nrm D (∏ i ∈ s, f i) ≤ ∏ i ∈ s, nrm D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact nrm_mul_le_nrm.trans (mul_le_mul_of_nonneg_left ih (zero_le_nrm _ _))
lemma ExistsSignTypeEq.nrm_le2 (h : ExistsSignTypeEq w) : nrm D w ≤ 1 := by
  obtain ⟨s, rfl⟩ := h
  cases s <;> simp
lemma nrm_indic_le_one (p : Prop) : nrm D (indic p) ≤ 1 := (ExistsSignTypeEq.indic p).nrm_le2
lemma nrm_mono_le {p : SignType × ℤ} (h : |p.2| ≤ D) : nrm D (mono i p) ≤ 2 := by
  have h1 : |((p.1 : ℤ) : ℝ)| ≤ 1 := by cases p.1 <;> simp
  have h2 : wt D (Finsupp.single i p.2) ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ ?_ (Nat.cast_nonneg D))).trans
      (Real.rpow_one 2).le
    rw [single_eq_natAbs, Nat.cast_le]
    exact Int.ofNat_le.1 ((Int.natCast_natAbs p.2).trans_le h)
  rw [mono, nrm_single_eq_abs]
  exact (mul_le_of_le_one_left (zero_le65 _ _) h1).trans h2
lemma nrm_eq_pow_div (e : fn292) : nrm D (fn200 e) = 2 ^ ((fn115 e : ℝ) / D) := by simp [fn200, nrm_single_eq_abs, wt]
lemma abs_coeff_abs_le_pow {c : ℕ} (h : nrm D w ≤ 2 ^ c) (e : fn292) : |w.coeff e| ≤ 2 ^ c := by
  have := ((le_mul_of_one_le_right (abs_nonneg _) (one_le27 D e)).trans (abs_coeff_abs_mul (w := w) e)).trans h
  exact_mod_cast this
lemma le_mul19 {c : ℕ} (hD : 0 < D) (h : nrm D w ≤ 2 ^ c) {e : fn292} (he : e ∈ w.coeff.support) : fn115 e ≤ D * c := by
  have h1 : (1 : ℝ) ≤ |(w.coeff e : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 he)
  have h2 : wt D e ≤ 2 ^ (c : ℝ) := by
    rw [Real.rpow_natCast]
    exact ((le_mul_of_one_le_left (zero_le65 D e) h1).trans (abs_coeff_abs_mul e)).trans h
  rw [wt, Real.rpow_le_rpow_left_iff one_lt_two, div_le_iff₀' (by exact_mod_cast hD)] at h2
  exact_mod_cast h2

private lemma supportedBetween_single {e : fn292} (z : ℤ) (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) :
    SupportedBetween lo hi (AddMonoidAlgebra.single e z) := fun e' h6 => by
  rw [AddMonoidAlgebra.coeff_single] at h6
  rwa [mem_singleton.1 (Finsupp.support_single_subset h6)]
lemma SupportedBetween.mono (h : SupportedBetween lo hi w) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : SupportedBetween lo' hi' w :=
  fun e he j hj => ⟨h1.trans (h e he j hj).1, (h e he j hj).2.trans_le h2⟩
lemma SupportedBetween.trivObj : SupportedBetween lo hi 0 := fun e he => by simp at he
lemma SupportedBetween.aux167 (z : ℤ) : SupportedBetween lo hi (z : GroupRing) := groupRing_eq_single_zero z ▸ supportedBetween_single z (by simp)
lemma ExistsSignTypeEq.f670928 (h : ExistsSignTypeEq w) : SupportedBetween lo hi w := by
  obtain ⟨s, rfl⟩ := h
  rw [← SignType.intCast_cast]
  exact SupportedBetween.aux167 _
lemma SupportedBetween.add (h : SupportedBetween lo hi a) (h' : SupportedBetween lo hi b) : SupportedBetween lo hi (a + b) := fun e he => by
  rw [AddMonoidAlgebra.coeff_add] at he
  exact (mem_union.1 (Finsupp.support_add he)).elim (h e) (h' e)
lemma SupportedBetween.mul (h : SupportedBetween lo hi a) (h' : SupportedBetween lo hi b) : SupportedBetween lo hi (a * b) := fun e he j hj => by
  obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b he)
  exact (mem_union.1 (Finsupp.support_add hj)).elim (h e₁ h₁ j) (h' e₂ h₂ j)
lemma SupportedBetween.aux16 {s : Finset ι} {f : ι → GroupRing} (h : ∀ i ∈ s, SupportedBetween lo hi (f i)) : SupportedBetween lo hi (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => SupportedBetween.add) SupportedBetween.trivObj h
lemma SupportedBetween.aux5 {s : Finset ι} {f : ι → GroupRing} (h : ∀ i ∈ s, SupportedBetween lo hi (f i)) : SupportedBetween lo hi (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ => SupportedBetween.mul) ExistsSignTypeEq.one_one.f670928 h
lemma supportedBetween_mono (p : SignType × ℤ) (h1 : lo ≤ i) (h2 : i < hi) : SupportedBetween lo hi (mono i p) :=
  supportedBetween_single _ fun j hj => by
    rw [mem_singleton.1 (Finsupp.support_single_subset hj)]
    exact ⟨h1, h2⟩
lemma supportedBetween {e : fn292} (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) : SupportedBetween lo hi (fn200 e) := supportedBetween_single 1 h

private lemma sumEq_zero_eq_zero : sumEqGtMulPow P 0 = 0 := by simp [sumEqGtMulPow]
private lemma sumEq_eq_sum_mem :
    sumEqGtMulPow P w = ∑ e ∈ w.coeff.support, if P e then w.coeff e * (2 : ℚ) ^ (-fn149 e) else 0 := rfl
lemma sumEq_add_eq_sumEq_add_sumEq : sumEqGtMulPow P (a + b) = sumEqGtMulPow P a + sumEqGtMulPow P b := by
  unfold sumEqGtMulPow
  rw [AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun e => by simp) fun e x y => ?_
  split_ifs <;> simp [add_mul]
lemma sumEq_sum_mem_eq (s : Finset ι) (f : ι → GroupRing) : sumEqGtMulPow P (∑ i ∈ s, f i) = ∑ i ∈ s, sumEqGtMulPow P (f i) :=
  map_sum (⟨⟨sumEqGtMulPow P, sumEq_zero_eq_zero⟩, fun _ _ => sumEq_add_eq_sumEq_add_sumEq⟩ : GroupRing →+ ℚ) f s
lemma sumEq_groupRing_mul_eq (z : ℤ) : sumEqGtMulPow P ((z : GroupRing) * w) = z * sumEqGtMulPow P w := by
  rw [← zsmul_eq_mul, ← zsmul_eq_mul]
  exact map_zsmul (⟨⟨sumEqGtMulPow P, sumEq_zero_eq_zero⟩, fun _ _ => sumEq_add_eq_sumEq_add_sumEq⟩ : GroupRing →+ ℚ) z w
lemma sumEq_single_eq_mul (e : fn292) (z : ℤ) :
    sumEqGtMulPow P (AddMonoidAlgebra.single e z) = if P e then z * (2 : ℚ) ^ (-fn149 e) else 0 := by
  rw [sumEqGtMulPow, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
private lemma sumEq_mul_eq_sumEq3 (hP : ∀ e, ∀ e' ∈ b.coeff.support, (P (e + e') ↔ P e)) :
    sumEqGtMulPow P (a * b) = sumEqGtMulPow P a * ev b := by
  conv_lhs => rw [eq_sum_mem_support_single_coeff a, eq_sum_mem_support_single_coeff b, sum_mul_sum]
  rw [sumEq_eq_sum_mem (w := a), ev, sumEq_eq_sum_mem (w := b), sum_mul_sum, sumEq_sum_mem_eq]
  refine sum_congr rfl fun e _ => ?_
  rw [sumEq_sum_mem_eq]
  refine sum_congr rfl fun e' h6 => ?_
  rw [AddMonoidAlgebra.single_mul_single, sumEq_single_eq_mul, ite_eq_left trivial, if_congr (hP e e' h6) rfl rfl]
  split_ifs
  · rw [add_eq_add31, neg_add, zpow_add₀ two_ne_zero, Int.cast_mul, mul_mul_mul_comm]
  · rw [zero_mul]
lemma mul_eq_mul3 : ev (a * b) = ev a * ev b := sumEq_mul_eq_sumEq3 fun _ _ _ => Iff.rfl
lemma eq109 (p : SignType × ℤ) : ev (mono i p) = (p.1 : ℤ) * (2 : ℚ) ^ (-p.2) := by
  rw [ev, mono, sumEq_single_eq_mul, ite_eq_left trivial, single_eq]
lemma groupRing_eq (z : ℤ) : ev (z : GroupRing) = z := by
  simp [ev, groupRing_eq_single_zero, sumEq_single_eq_mul, zero_eq_zero33]
lemma sumEq_mul_eq_sumEq_mul (hP : ∀ e h, P (e + Finsupp.single i h) ↔ P e) (hb : SupportedBetween i (i + 1) b) :
    sumEqGtMulPow P (a * b) = sumEqGtMulPow P a * ev b := by
  refine sumEq_mul_eq_sumEq3 fun e e' h6 => ?_
  have hs : e'.support ⊆ {i} := fun j hj => by
    have := hb e' h6 j hj
    exact mem_singleton.2 (by omega)
  rw [Finsupp.support_subset_singleton.1 hs]
  exact hP e _
lemma ltZero_add_single_iff (h : j ≤ i) (e : fn292) (k : ℤ) : LtZeroLt H j (e + Finsupp.single i k) ↔ LtZeroLt H j e := by
  refine forall₂_congr fun l hl => ?_
  have : ∑ m ∈ range (l + 1), (e + Finsupp.single i k) m = ∑ m ∈ range (l + 1), e m :=
    sum_congr rfl fun m hm => by
      have : m ≠ i := by have := mem_range.1 hm; omega
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne this, add_zero]
  rw [this]
private lemma ltZero_add_one_iff {e : fn292} :
    LtZeroLt H (i + 1) e ↔ LtZeroLt H i e ∧ 0 < ∑ k ∈ range (i + 1), e k ∧ ∑ k ∈ range (i + 1), e k ≤ H i := by
  simp only [LtZeroLt, Nat.forall_lt_succ_right]
private lemma ltZero_add_one_iff_ltZero_and_zero (h : SupportedBetween 0 (i + 1) w) {e : fn292} (he : e ∈ w.coeff.support) :
    LtZeroLt H (i + 1) e ↔ LtZeroLt H i e ∧ 0 < fn149 e ∧ fn149 e ≤ H i := by
  rw [ltZero_add_one_iff, eq_sum_mem_range2 fun j hj => (h e he j hj).2]
private lemma zero_lt_and_le_sub_one (hi : 1 ≤ i) (h : SupportedBetween 0 i w) {e : fn292} (he : e ∈ w.coeff.support)
    (hw : LtZeroLt H i e) : 0 < fn149 e ∧ fn149 e ≤ H (i - 1) := by
  obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  exact ((ltZero_add_one_iff_ltZero_and_zero h he).1 hw).2

private lemma sumEq_eq_sumEq {Q : fn292 → Prop} (h : ∀ e ∈ w.coeff.support, (P e ↔ Q e)) : sumEqGtMulPow P w = sumEqGtMulPow Q w :=
  sum_congr rfl fun e he => if_congr (h e he) rfl rfl
private lemma sumEq_eq_sumEq_eq (Q : fn292 → Prop) :
    sumEqGtMulPow P w = sumEqGtMulPow (fun e => P e ∧ Q e) w + sumEqGtMulPow (fun e => P e ∧ ¬ Q e) w := by
  simp only [sumEq_eq_sum_mem, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases P e <;> by_cases Q e <;> simp [*]
private lemma existsEq_sub_sumEq {k : ℤ} (h : ∀ e ∈ w.coeff.support, P e → fn149 e ≤ k) : ExistsEqPow (-k) (sumEqGtMulPow P w) := by
  refine ⟨∑ e ∈ w.coeff.support, if P e then w.coeff e * 2 ^ (k - fn149 e).toNat else 0, ?_⟩
  rw [sumEq_eq_sum_mem, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  split_ifs with hp
  · push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (h e he hp)), mul_left_comm, ← zpow_add₀ two_ne_zero]
    congr 2
    ring
  · simp
private lemma abs_sumEq_abs_le {k : ℕ} (h : ∀ e ∈ w.coeff.support, P e → (k : ℤ) ≤ fn149 e) :
    (|sumEqGtMulPow P w| : ℝ) ≤ nrm D w / 2 ^ k := by
  refine le_trans ?_ (div_le_div_of_nonneg_right sum_mem_support_abs (by positivity))
  rw [sumEq_eq_sum_mem, Rat.cast_sum, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  split_ifs with hp
  · push_cast
    rw [abs_mul, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, abs_of_pos (zpow_pos (two_pos (α := ℝ)) _)]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two (neg_le_neg (h e he hp))) (abs_nonneg _)
  · rw [Rat.cast_zero, abs_zero]
    positivity

lemma abs_aux_abs_le (hi : 1 ≤ i) (h : SupportedBetween 0 i w) : (|aux25 H i w| : ℝ) ≤ nrm D w := by
  simpa [aux25] using abs_sumEq_abs_le (D := D) (k := 0) fun e he hw => (zero_lt_and_le_sub_one (H := H) hi h he hw).1.le
lemma existsEq_sub_one_aux (hi : 1 ≤ i) (h : SupportedBetween 0 i w) : ExistsEqPow (-(H (i - 1) : ℤ)) (aux25 H i w) :=
  existsEq_sub_sumEq fun _ he hw => (zero_lt_and_le_sub_one hi h he hw).2
lemma aux_add_one_eq_aux (hi : 1 ≤ i) (h : SupportedBetween 0 i w) (hH : H (i - 1) ≤ H i) : aux25 H (i + 1) w = aux25 H i w := by
  refine sumEq_eq_sumEq fun e he => ?_
  rw [ltZero_add_one_iff_ltZero_and_zero (h.mono le_rfl (Nat.le_succ i)) he, and_iff_left_iff_imp]
  intro hw
  obtain ⟨h1, h2⟩ := zero_lt_and_le_sub_one hi h he hw
  exact ⟨h1, h2.trans (Int.ofNat_le.2 hH)⟩
lemma aux_one_single_zero (h : 0 < H 0) (z : ℤ) :
    aux25 H 1 (fn200 (Finsupp.single 0 (H 0)) * (z : GroupRing)) = z / 2 ^ H 0 := by
  have hw : LtZeroLt H 1 (Finsupp.single 0 (H 0)) := by simpa [LtZeroLt] using h
  rw [aux25, mul_comm, sumEq_groupRing_mul_eq, fn200, sumEq_single_eq_mul, ite_eq_left hw, single_eq]
  simp [div_eq_mul_inv]

lemma ExistsAbsSub.aux37 {ε : ℚ} (h : 0 ≤ ε) (a : ℚ) : ExistsAbsSub ε a a := ⟨0, by simpa using h⟩
lemma ExistsAbsSub.trans {ε ε' a b c : ℚ} (h : ExistsAbsSub ε a b) (h' : ExistsAbsSub ε' b c) : ExistsAbsSub (ε + ε') a c := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz'⟩ := h'
  refine ⟨z + z', le_trans ?_ ((abs_add_le _ _).trans (add_le_add hz hz'))⟩
  refine le_of_eq (congrArg _ ?_)
  push_cast
  ring
lemma ExistsAbsSub.mono {ε ε' a b : ℚ} (h : ExistsAbsSub ε a b) (h' : ε ≤ ε') : ExistsAbsSub ε' a b := h.imp fun _ k => k.trans h'
lemma ExistsAbsSub.aux103 {ε a b : ℚ} (h : ExistsAbsSub ε a b) (c : ℚ) : ExistsAbsSub ε (a + c) (b + c) := by
  simpa only [ExistsAbsSub, add_sub_add_right_eq_sub] using h

theorem trunc {c s : ℕ} (h : SupportedBetween 0 (i + 1) w) (hn : nrm D w ≤ 2 ^ c) (hH : c + s ≤ H i) :
    ExistsAbsSub (1 / 2 ^ s) (aux25 H i w) (aux25 H (i + 1) w) := by
  obtain ⟨z, hz⟩ : ExistsEqPow (-0) (sumEqGtMulPow (fun e => LtZeroLt H i e ∧ fn149 e ≤ 0) w) := existsEq_sub_sumEq fun _ _ h => h.2
  have h8 := abs_sumEq_abs_le (D := D) (w := w) (k := c + s)
    (P := fun e => (LtZeroLt H i e ∧ ¬ fn149 e ≤ 0) ∧ ¬ fn149 e ≤ H i) fun e _ h => by have := h.2; omega
  have hnext : aux25 H (i + 1) w = sumEqGtMulPow (fun e => (LtZeroLt H i e ∧ ¬ fn149 e ≤ 0) ∧ fn149 e ≤ H i) w :=
    sumEq_eq_sumEq fun e he => by rw [ltZero_add_one_iff_ltZero_and_zero h he, not_le, and_assoc]
  refine ⟨z, ?_⟩
  rw [hnext, aux25, sumEq_eq_sumEq_eq fun e => fn149 e ≤ 0, hz,
    sumEq_eq_sumEq_eq (P := fun e => LtZeroLt H i e ∧ ¬ fn149 e ≤ 0) fun e => fn149 e ≤ H i]
  have hle : nrm D w / 2 ^ (c + s) ≤ 1 / 2 ^ s := by
    rw [pow_add, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 hn) (by positivity)
  have hq : |sumEqGtMulPow (fun e => (LtZeroLt H i e ∧ ¬ fn149 e ≤ 0) ∧ ¬ fn149 e ≤ H i) w| ≤ 1 / 2 ^ s := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact h8.trans hle
  convert hq using 2
  rw [neg_zero, zpow_zero]
  ring

lemma ImpAddSingle.aux37 (w : GroupRing) : ImpAddSingle i w w := fun _ _ _ => rfl
lemma ImpAddSingle.mul {a' b' : GroupRing} (h : ImpAddSingle i a' a) (h' : ImpAddSingle i b' b) : ImpAddSingle i (a' * b') (a * b) := fun P hP L => by
  rw [← mul_assoc, h' P hP, mul_right_comm, h P hP, mul_assoc, mul_comm b]
lemma ImpAddSingle.aux16 {s : Finset ι} {f f' : ι → GroupRing} (h : ∀ k ∈ s, ImpAddSingle i (f' k) (f k)) :
    ImpAddSingle i (∑ k ∈ s, f' k) (∑ k ∈ s, f k) := fun P hP L => by
  rw [mul_sum, mul_sum, sumEq_sum_mem_eq, sumEq_sum_mem_eq]
  exact sum_congr rfl fun k hk => h k hk P hP L
lemma ImpAddSingle.aux5 {s : Finset ι} {f f' : ι → GroupRing} (h : ∀ k ∈ s, ImpAddSingle i (f' k) (f k)) :
    ImpAddSingle i (∏ k ∈ s, f' k) (∏ k ∈ s, f k) := by
  induction s using Finset.induction_on with
  | empty => exact ImpAddSingle.aux37 _
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact (h k (mem_insert_self _ _)).mul (ih fun l hl => h l (mem_insert_of_mem hl))
lemma ImpAddSingle.aux25 {a' : GroupRing} (h : ImpAddSingle i a' a) (L : GroupRing) : aux25 H i (L * a') = aux25 H i (L * a) :=
  h _ (fun e k => ltZero_add_single_iff le_rfl e k) L
private lemma signType_eq_sum_mul : ∀ {c n : ℕ}, n < 2 ^ c → ∃ b : Fin c → SignType, (n : ℤ) = ∑ k, (b k : ℤ) * 2 ^ k.1
  | 0, n, h => ⟨Fin.elim0, by simpa using h⟩
  | c + 1, n, h => by
    by_cases hn : n < 2 ^ c
    · obtain ⟨b, hb⟩ := signType_eq_sum_mul hn
      exact ⟨Fin.snoc (α := fun _ => SignType) b 0, by simp [Fin.sum_univ_castSucc, hb]⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
      obtain ⟨b, hb⟩ := signType_eq_sum_mul (c := c) (n := m) (by rw [pow_succ] at h; omega)
      exact ⟨Fin.snoc (α := fun _ => SignType) b 1, by simp [Fin.sum_univ_castSucc, hb]⟩
lemma aux457 {c : ℕ} {z : ℤ} (h : |z| ≤ 2 ^ c) :
    ∃ b : Fin (c + 1) → SignType, z = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  have hlt : z.natAbs < 2 ^ (c + 1) := by
    have : z.natAbs ≤ 2 ^ c := by exact_mod_cast (Int.natCast_natAbs z).trans_le h
    exact this.trans_lt (Nat.pow_lt_pow_succ one_lt_two)
  obtain ⟨b, hb⟩ := signType_eq_sum_mul hlt
  rcases Int.natAbs_eq z with e | e
  · exact ⟨b, e.trans hb⟩
  · exact ⟨fun k => -b k, by rw [e, hb]; simp⟩
def sumSingleSub {R : Type} [Fintype R] (v : R → ℕ) (d : ℕ) (n : R → ℕ) : fn292 := ∑ k, Finsupp.single (v k) ((n k : ℤ) - d)
section sumSingleSub
variable {R : Type} [Fintype R] {v : R → ℕ} {d : ℕ}
private lemma sumSingle_eq_sub (fn94 : v.Injective) (n : R → ℕ) (r : R) : sumSingleSub v d n (v r) = (n r : ℤ) - d := by
  rw [sumSingleSub, Finsupp.finsetSum_apply, Fintype.sum_eq_single r fun r' hr => Finsupp.single_eq_of_ne (fn94.ne hr).symm,
    Finsupp.single_eq_same]
private lemma sumSingle_eq_zero (n : R → ℕ) (hj : j ∉ Set.range v) : sumSingleSub v d n j = 0 := by
  rw [sumSingleSub, Finsupp.finsetSum_apply]
  exact sum_eq_zero fun r _ => Finsupp.single_eq_of_ne fun e => hj ⟨r, e.symm⟩
private lemma fin_eq_gt_sumSingle (fn94 : v.Injective) {N : ℕ} :
    Function.Injective fun n : R → Fin N => sumSingleSub v d fun r => n r := fun n n' h => by
  ext r
  have := congrArg (fun e : fn292 => e (v r)) h
  simp only [sumSingle_eq_sub fn94] at this
  omega
private lemma fin_mul_add_one (fn94 : v.Injective) {e : fn292} (hl : fn115 e ≤ d) (he : ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ n : R → Fin (2 * d + 1), (sumSingleSub v d fun r => n r) = e := by
  have hb : ∀ r, (e (v r)).natAbs ≤ d := fun r => (natAbs_le e _).trans hl
  refine ⟨fun r => ⟨(e (v r) + d).toNat, by have := hb r; omega⟩, Finsupp.ext fun j => ?_⟩
  by_cases hj : j ∈ Set.range v
  · obtain ⟨r, rfl⟩ := hj
    have := hb r
    simp only [sumSingle_eq_sub fn94]
    omega
  · rw [sumSingle_eq_zero _ hj, Finsupp.notMem_support_iff.1 (mt (he j) hj)]
end sumSingleSub

private lemma impAdd_mono_sub_mul (s : SignType) (k : ℕ) : ImpAddSingle i (mono i (s, -(k : ℤ))) (((s : ℤ) * 2 ^ k : ℤ) : GroupRing) :=
  fun P hP L => by
    rw [sumEq_mul_eq_sumEq_mul hP (supportedBetween_mono _ le_rfl (Nat.lt_succ_self i)), eq109, mul_comm L, sumEq_groupRing_mul_eq, mul_comm]
    simp

theorem aux8 {R : Type} [Fintype R] {v : R → ℕ} (fn94 : v.Injective) {c : ℕ} (hD : 0 < D) (h : nrm D w ≤ 2 ^ c)
    (hw : ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ b : (R → Fin (2 * (D * c) + 1)) → Fin (c + 1) → SignType,
      ImpAddSingle i (∑ n, ∑ k, fn200 (sumSingleSub v (D * c) fun r => n r) * mono i (b n k, -(k.1 : ℤ))) w := by
  set ex : (R → Fin (2 * (D * c) + 1)) → fn292 := fun n => sumSingleSub v (D * c) fun r => n r with hex
  choose b hb using fun n => aux457 (abs_coeff_abs_le_pow h (ex n))
  refine ⟨b, ?_⟩
  have hsupp : w.coeff.support ⊆ univ.image ex := fun e he => by
    obtain ⟨n, hn⟩ := fin_mul_add_one fn94 (le_mul19 hD h he) (hw e he)
    exact mem_image.2 ⟨n, mem_univ _, hn⟩
  have hsum : ∑ n, ∑ k, fn200 (ex n) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : GroupRing) = w := by
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single w,
      Finsupp.sum_of_support_subset _ hsupp _ fun _ _ => AddMonoidAlgebra.single_zero _,
      sum_image (fin_eq_gt_sumSingle fn94).injOn]
    refine sum_congr rfl fun n _ => ?_
    rw [← mul_sum, ← Int.cast_sum, ← hb n, groupRing_eq_single_zero, fn200, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  rw [← hsum]
  exact ImpAddSingle.aux16 fun n _ => ImpAddSingle.aux16 fun k _ => (ImpAddSingle.aux37 _).mul (impAdd_mono_sub_mul _ _)

end
end CoreLib.Counting
