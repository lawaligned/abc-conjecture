module

public import Arithmetic.CoreLib.NSAbsFinEq.EqComb

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSAddFintype
open ModP Finset

variable {n : ℕ}

theorem add_eq18 (a b : Fin n → ℝ≥0) (m : ℕ) : fn162 (fun j => a j + b j) m = fn162 a m + fn162 b m := by
  simp only [fn162, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem eq_gt_mul (t : ℝ≥0) (a : Fin n → ℝ≥0) (m : ℕ) : fn162 (fun j => t * a j) m = t * fn162 a m := by
  simp only [fn162, mul_sum, mul_ite, mul_zero]

theorem sum_mem_eq_eq_gt {ι : Type} (S : Finset ι) (a : ι → Fin n → ℝ≥0) (m : ℕ) :
    fn162 (fun j => ∑ i ∈ S, a i j) m = ∑ i ∈ S, fn162 (a i) m := by
  simp only [fn162]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem eq_add_one (a : Fin n → ℝ≥0) (j : Fin n) : fn162 a j = a j + fn162 a (j + 1) := by
  have single : a j = ∑ i : Fin n, if i = j then a i else 0 := by simp
  rw [single, fn162, fn162, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp

theorem eq_zero87 (a : Fin n → ℝ≥0) {m : ℕ} (h : n ≤ m) : fn162 a m = 0 :=
  sum_eq_zero fun j _ => ite_eq_right (by omega)

def pDigit (n m : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = m then 1 else 0

theorem sum_fin_pDigit_mul {m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ) (h0 : f 0 = 0) :
    ∑ j : Fin n, (pDigit n m j : ℝ) * f (j + 1) = f m := by
  rcases m with _ | m
  · simp [pDigit, h0]
  · rw [Fintype.sum_eq_single (⟨m, hm⟩ : Fin n)]
    · simp [pDigit]
    · intro j hj
      simp [pDigit, Fin.val_ne_of_ne hj]

theorem pDigit_eq_lt_one {m : ℕ} (hm : m ≤ n) (i : ℕ) : fn162 (pDigit n m) i = if i < m then 1 else 0 := by
  have := sum_fin_pDigit_mul hm (fun k => if i < k then 1 else 0) (by simp)
  apply NNReal.coe_injective
  rw [fn162, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ← this]
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.lt_succ_iff]
  split_ifs <;> simp

theorem ge_zero_le_one {a a' : Fin n → ℝ≥0} (h : field33 a a') : ∃ b c : Fin n → ℝ≥0, (∀ j, c j ≤ 1) ∧
    (∀ i, a i = b i + ∑ j, c j * pDigit n (j + 1) i) ∧ ∀ i, a' i = b i + ∑ j, c j * pDigit n j i := by
  have hc : ∀ m, fn162 a m = fn162 a' m + (fn162 a m - fn162 a' m) := fun m => (add_tsub_cancel_of_le (h m).1).symm
  have hb : ∀ m, fn162 a' m = fn162 a (m + 1) + (fn162 a' m - fn162 a (m + 1)) := fun m =>
    (add_tsub_cancel_of_le (h m).2.2).symm
  refine ⟨fun j => fn162 a' j - fn162 a (j + 1), fun j => fn162 a j - fn162 a' j, fun j => tsub_le_iff_left.2 (h j).2.1,
    fun i => ?_, fun i => ?_⟩
  · have single : ∑ j : Fin n, (fn162 a j - fn162 a' j) * pDigit n (j + 1) i = fn162 a i - fn162 a' i := by
      rw [Fintype.sum_eq_single i]
      · simp [pDigit]
      · intro j hj
        simp [pDigit, Fin.val_ne_of_ne hj.symm]
    rw [single]
    refine add_right_cancel (b := fn162 a (i + 1)) ?_
    rw [← eq_add_one, add_right_comm, add_comm _ (fn162 a (i + 1)), ← hb, ← hc]
  · have single : ∑ j : Fin n, (fn162 a j - fn162 a' j) * pDigit n j i = fn162 a (i + 1) - fn162 a' (i + 1) := by
      rcases lt_or_ge ((i : ℕ) + 1) n with hi | hi
      · rw [Fintype.sum_eq_single (⟨i + 1, hi⟩ : Fin n)]
        · simp [pDigit]
        · intro j hj
          simp [pDigit, Fin.val_ne_of_ne hj.symm]
      · rw [eq_zero87 a hi, zero_tsub]
        exact sum_eq_zero fun j _ => by rw [pDigit, ite_eq_right (by omega), mul_zero]
    rw [single]
    refine add_right_cancel (b := fn162 a' (i + 1)) ?_
    rw [← eq_add_one, add_assoc, add_comm _ (fn162 a' (i + 1)), ← hc, add_comm, ← hb]

theorem totalOf_sub_totalOf_eq {a a' b c : Fin n → ℝ≥0} (h : ∀ i, a i = b i + ∑ j, c j * pDigit n (j + 1) i)
    (h' : ∀ i, a' i = b i + ∑ j, c j * pDigit n j i) (κ : ℝ) : totalOf n κ a - totalOf n κ a' = (∑ j, c j : ℝ) * κ := by
  have up : ∀ j : Fin n, ∑ i : Fin n, (pDigit n (j + 1) i : ℝ) * ((i : ℕ) + 1) = (j : ℕ) + 1 := fun j => by
    simpa using sum_fin_pDigit_mul (m := j + 1) j.2 (fun k => (k : ℝ)) (by simp)
  have down : ∀ j : Fin n, ∑ i : Fin n, (pDigit n j i : ℝ) * ((i : ℕ) + 1) = (j : ℕ) := fun j => by
    simpa using sum_fin_pDigit_mul (m := j) j.2.le (fun k => (k : ℝ)) (by simp)
  have split : ∀ d : Fin n → Fin n → ℝ≥0, ∑ i : Fin n, ((b i + ∑ j, c j * d j i : ℝ≥0) : ℝ) * ((i : ℕ) + 1) =
      ∑ i : Fin n, (b i : ℝ) * ((i : ℕ) + 1) + ∑ j, (c j : ℝ) * ∑ i : Fin n, (d j i : ℝ) * ((i : ℕ) + 1) := by
    intro d
    push_cast
    simp only [add_mul (b _ : ℝ), sum_add_distrib, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  simp only [totalOf, ← sum_mul, h, h', split, up, down]
  simp only [mul_add, sum_add_distrib, mul_one]
  ring

variable {σ : Type} [DecidableEq σ] {Λ : Finset ℝ} {α γ : σ}

open Classical in
def gen (δ : σ) (l : Λ) (m : ℕ) (q : σ × Λ × Fin n) : ℝ≥0 := if q.1 = δ ∧ q.2.1 = l then pDigit n m q.2.2 else 0
def eq12 (α γ : σ) (l : Λ) (j : Fin n) : σ × Λ × Fin n → ℝ≥0 := gen α l (j + 1) + gen γ l j

theorem eq_gt_swap_one (l : Λ) (j : Fin n) : (fun q => eq12 α γ l j (Equiv.swap α γ q.1, q.2)) = eq12 γ α l j := by
  funext q
  simp only [eq12, gen, Pi.add_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem eq_pDigit_add_one (h6 : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    eq12 α γ l j (α, l', i) = if l' = l then pDigit n (j + 1) i else 0 := by simp [eq12, gen, h6]

theorem eq_pDigit_zero (h6 : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    eq12 α γ l j (γ, l', i) = if l' = l then pDigit n j i else 0 := by simp [eq12, gen, h6.symm]

theorem eq_zero76 {δ : σ} (h : δ ≠ α) (h' : δ ≠ γ) (l l' : Λ) (j i : Fin n) : eq12 α γ l j (δ, l', i) = 0 := by
  simp [eq12, gen, h, h']

def field32 (α γ : σ) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) : ℝ :=
  (fn162 (fun j => w (α, l, j)) m : ℝ) - fn162 (fun j => w (γ, l, j)) m

omit [DecidableEq σ] in
theorem field_add_eq_field (w w' : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    field32 α γ (w + w') l m = field32 α γ w l m + field32 α γ w' l m := by
  simp only [field32, Pi.add_apply, add_eq18, NNReal.coe_add]
  ring

omit [DecidableEq σ] in
theorem field_smul_eq_mul (t : ℝ≥0) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    field32 α γ (t • w) l m = t * field32 α γ w l m := by
  simp only [field32, Pi.smul_apply, smul_eq_mul, eq_gt_mul, NNReal.coe_mul, mul_sub]

omit [DecidableEq σ] in
theorem field_sum_mem_eq {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    field32 α γ (∑ i ∈ S, w i) l m = ∑ i ∈ S, field32 α γ (w i) l m := by
  simp only [field32, Finset.sum_apply, sum_mem_eq_eq_gt, NNReal.coe_sum, sum_sub_distrib]

omit [DecidableEq σ] in
theorem zero_le_field_iff {w : σ × Λ × Fin n → ℝ≥0} {l : Λ} {m : ℕ} :
    0 ≤ field32 α γ w l m ↔ fn162 (fun j => w (γ, l, j)) m ≤ fn162 (fun j => w (α, l, j)) m := by
  rw [field32, sub_nonneg, NNReal.coe_le_coe]

theorem field_eq_and_eq (h6 : α ≠ γ) (l l' : Λ) (j : Fin n) (m : ℕ) :
    field32 α γ (eq12 α γ l j) l' m = if l' = l ∧ m = j then 1 else 0 := by
  simp only [field32, eq_pDigit_add_one h6, eq_pDigit_zero h6]
  rcases eq_or_ne l' l with rfl | hl
  · simp only [ite_true, true_and]
    rw [pDigit_eq_lt_one (m := j + 1) j.2, pDigit_eq_lt_one j.2.le]
    split_ifs <;> first | omega | simp
  · simp [hl, fn162]

variable [Fintype σ] {η : ℝ}

def linForm (η : ℝ) (w w' : σ × Λ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, ∑ l, ∑ j, ∑ j', (w (α, l, j) * w' (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * logRatio η

omit [DecidableEq σ] in
theorem linForm_add_eq_linForm (w w' u : σ × Λ × Fin n → ℝ≥0) : linForm η (w + w') u = linForm η w u + linForm η w' u := by
  simp only [linForm, Pi.add_apply, NNReal.coe_add, add_mul _ _ (u _ : ℝ), add_mul (_ * (u _ : ℝ)),
    add_mul (_ * (u _ : ℝ) * _), sum_add_distrib]

omit [DecidableEq σ] in
theorem linForm_smul_eq_mul (t : ℝ≥0) (w u : σ × Λ × Fin n → ℝ≥0) : linForm η (t • w) u = t * linForm η w u := by
  simp only [linForm, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, mul_sum, mul_assoc]

omit [DecidableEq σ] in
theorem linForm_eq_linForm (w u : σ × Λ × Fin n → ℝ≥0) : linForm η w u = linForm η u w := by
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm.trans ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [min_comm, mul_comm (w _ : ℝ)]

omit [DecidableEq σ] in
theorem linForm_sum_mem_eq {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (u : σ × Λ × Fin n → ℝ≥0) :
    linForm η (∑ i ∈ S, w i) u = ∑ i ∈ S, linForm η (w i) u := by
  induction S using Finset.cons_induction with
  | empty => simp [linForm]
  | cons i S hi ih => rw [sum_cons, sum_cons, linForm_add_eq_linForm, ih]

theorem linForm_gen_eq_sum (δ : σ) (l : Λ) {m : ℕ} (hm : m ≤ n) (u : σ × Λ × Fin n → ℝ≥0) :
    linForm η (gen δ l m) u = ∑ j : Fin n, (u (δ, l, j) : ℝ) * (min m (j + 1) : ℕ) * logRatio η := by
  rw [linForm, Fintype.sum_eq_single δ fun _ h => by simp [gen, h], Fintype.sum_eq_single l fun _ h => by simp [gen, h],
    sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_fin_pDigit_mul hm (fun k => (u (δ, l, j) : ℝ) * (min k (j + 1) : ℕ) * logRatio η) (by simp)]
  refine sum_congr rfl fun i _ => ?_
  simp only [gen, and_self, ite_true, Nat.succ_min_succ]
  push_cast
  ring

theorem linForm_eq_linForm_sub (l : Λ) (j : Fin n) (u : σ × Λ × Fin n → ℝ≥0) :
    linForm η (eq12 γ α l j) u = linForm η (eq12 α γ l j) u - field32 α γ u l j * logRatio η := by
  have step : ∀ δ, linForm η (gen δ l (j + 1)) u = linForm η (gen δ l j) u + fn162 (fun i => u (δ, l, i)) j * logRatio η := by
    intro δ
    rw [linForm_gen_eq_sum δ l (m := j + 1) j.2, linForm_gen_eq_sum δ l j.2.le, fn162, NNReal.coe_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [min_eq_left (by omega), min_eq_left (by omega)]
      push_cast
      ring
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp
  rw [eq12, eq12, linForm_add_eq_linForm, linForm_add_eq_linForm, step, step, field32]
  ring

theorem linForm_eq_mul_add (h6 : α ≠ γ) (l : Λ) (j : Fin n) :
    linForm η (eq12 α γ l j) (eq12 α γ l j) = (2 * j + 1) * logRatio η := by
  have up := sum_fin_pDigit_mul (m := j + 1) j.2 (fun k => (min ((j : ℕ) + 1) k : ℕ) * logRatio η) (by simp)
  have down := sum_fin_pDigit_mul (m := j) j.2.le (fun k => (min (j : ℕ) k : ℕ) * logRatio η) (by simp)
  nth_rw 1 [eq12]
  rw [linForm_add_eq_linForm, linForm_gen_eq_sum α l (m := j + 1) j.2, linForm_gen_eq_sum γ l j.2.le]
  simp only [eq_pDigit_add_one h6, eq_pDigit_zero h6, ite_true, mul_assoc, up, down, min_self]
  push_cast
  ring

omit [DecidableEq σ] in
theorem linForm_le_mul_sum (h0 : 0 ≤ logRatio η) (h1 : logRatio η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    linForm η w w ≤ (n * ∑ q, (w q : ℝ)) ^ 2 := by
  have row : ∀ α l (j : Fin n), ∑ j' : Fin n, (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * logRatio η ≤
      w (α, l, j) * (n ^ 2 * ∑ q, (w q : ℝ)) := by
    intro α l j
    have part : ∑ j', (w (α, l, j') : ℝ) ≤ ∑ q, (w q : ℝ) :=
      (sum_map univ ⟨fun j' => (α, l, j'), fun _ _ h => by simpa using h⟩ fun q => (w q : ℝ)).ge.trans
        (sum_le_univ_sum_of_nonneg fun q => (w q).2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left part (sq_nonneg (n : ℝ))) (w _).2)
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j' _ => ?_
    have hm : ((min (j : ℕ) j' + 1 : ℕ) : ℝ) ≤ (n ^ 2 : ℕ) :=
      Nat.cast_le.2 ((Nat.succ_le_of_lt ((min_le_left _ _).trans_lt j.2)).trans (Nat.le_self_pow two_ne_zero n))
    push_cast at hm ⊢
    have hw : (0 : ℝ) ≤ w (α, l, j) * w (α, l, j') := by positivity
    have := mul_le_mul hm h1 h0 (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left this hw]
  refine (sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => row α l j).trans_eq ?_
  simp only [← sum_mul, ← Fintype.sum_prod_type' (fun l j => (w (_, l, j) : ℝ)),
    ← Fintype.sum_prod_type' (fun α q => (w (α, q) : ℝ))]
  ring

theorem sum_le4 (l : Λ) (j : Fin n) : ∑ q, (eq12 α γ l j q : ℝ) ≤ 2 := by
  have one : ∀ (δ : σ) {m : ℕ}, m ≤ n → ∑ q : σ × Λ × Fin n, (gen δ l m q : ℝ) ≤ 1 := by
    intro δ m hm
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single δ fun _ h => by simp [gen, h], Fintype.sum_prod_type,
      Fintype.sum_eq_single l fun _ h => by simp [gen, h]]
    have := sum_fin_pDigit_mul hm (fun k => if k = 0 then 0 else 1) (by simp)
    simp only [gen, and_self, ite_true]
    simp only [Nat.succ_ne_zero, ite_false, mul_one] at this
    rw [this]
    split_ifs <;> simp
  simp only [eq12, Pi.add_apply, NNReal.coe_add, sum_add_distrib]
  linarith [one α (m := j + 1) j.2, one γ j.2.le]

omit [Fintype σ] in
theorem le_one_and_eq (h6 : α ≠ γ) {a : σ × Fin n → ℝ≥0}
    (ha : field33 (fun j => a (α, j)) fun j => a (γ, j)) : ∃ (b : σ × Fin n → ℝ≥0) (c : Fin n → ℝ≥0),
    (∀ j, c j ≤ 1) ∧ (∀ j, b (α, j) = b (γ, j)) ∧
    (∀ κ, totalOf n κ (fun j => a (α, j)) - totalOf n κ (fun j => a (γ, j)) = (∑ j, c j : ℝ) * κ) ∧
    ∀ (η : ℝ) (Λ : Finset ℝ), eq48 η Λ a =
      eq48 η Λ b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • eq12 α γ x.1 x.2 := by
  obtain ⟨b, c, hc, h, h'⟩ := ge_zero_le_one ha
  refine ⟨fun q => if q.1 = α ∨ q.1 = γ then b q.2 else a q, c, hc, by simp, totalOf_sub_totalOf_eq h h', fun η Λ => ?_⟩
  funext ⟨δ, l, i⟩
  have field147 : ∀ d : Fin n → ℝ≥0, ∑ l' : Λ, ∑ j, c j * ((lo η l').toNNReal * if l = l' then d j else 0) =
      (∑ j, c j * d j) * (lo η l).toNNReal := fun d => by
    rw [Fintype.sum_eq_single l fun _ h => by simp [h.symm], sum_mul]
    exact sum_congr rfl fun j _ => by rw [ite_eq_left rfl]; ring
  simp only [eq48, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rcases eq_or_ne δ α with rfl | hα
  · simp only [eq_pDigit_add_one h6, field147, true_or, ite_true, h, add_mul]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp only [eq_pDigit_zero h6, field147, or_true, ite_true, h', add_mul]
  · simp [eq_zero76 hα hγ, hα, hγ]

end CoreLib.NSAbsFinEq.NSAddFintype
