module

public import Arithmetic.CoreLib.ModP.MaxNatDegreeDef

@[expose] public section

open Polynomial
noncomputable section
namespace CoreLib.ModP.NSAux14

variable {k : Type} [Field k] {ι : Type}

def loc2 (b : OnePoint k) (D : ℕ) (q : k[X]) : k[X] := b.elim (reflect D q) fun c => q.comp (X + C c)
def mulSum (b : OnePoint k) : k[X] := b.elim 1 fun c => X - C c
def elimPowEq (b : OnePoint k) (e : ℕ) : k[X] := b.elim (X ^ e) fun _ => 1
def PowDvdLoc (b : OnePoint k) (D m : ℕ) (q : k[X]) : Prop := X ^ m ∣ loc2 b D q

theorem loc_infty_eq_reflect (D : ℕ) (q : k[X]) : loc2 OnePoint.infty D q = reflect D q := rfl
theorem loc_onePoint_eq_comp (c : k) (D : ℕ) (q : k[X]) : loc2 (c : OnePoint k) D q = q.comp (X + C c) := rfl
theorem mulSum_infty_onePoint_eq : mulSum (OnePoint.infty : OnePoint k) = 1 := rfl
theorem mulSum_onePoint_eq_sub (c : k) : mulSum (c : OnePoint k) = X - C c := rfl

theorem loc_zero_eq_zero (b : OnePoint k) (D : ℕ) : loc2 b D (0 : k[X]) = 0 := by
  induction b using OnePoint.rec with
  | infty => simp [loc_infty_eq_reflect]
  | coe c => simp [loc_onePoint_eq_comp]

theorem loc_sub_eq_loc (b : OnePoint k) (D : ℕ) (p q : k[X]) : loc2 b D (p - q) = loc2 b D p - loc2 b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [loc_infty_eq_reflect, reflect_sub]
  | coe c => simp only [loc_onePoint_eq_comp, sub_comp]

theorem loc_mul_eq_mul (b : OnePoint k) (D : ℕ) (a : k) (q : k[X]) : loc2 b D (C a * q) = C a * loc2 b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [loc_infty_eq_reflect, reflect_C_mul]
  | coe c => simp only [loc_onePoint_eq_comp, mul_comp, C_comp]

theorem loc_add_mul_eq (b : OnePoint k) {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    loc2 b (D + E) (p * q) = loc2 b D p * loc2 b E q := by
  induction b using OnePoint.rec with
  | infty => exact reflect_mul p q hp hq
  | coe c => simp only [loc_onePoint_eq_comp, mul_comp]

theorem loc_zero_one_eq (b : OnePoint k) : loc2 b 0 (1 : k[X]) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [loc_infty_eq_reflect]
  | coe c => simp [loc_onePoint_eq_comp]

theorem loc_pow_eq_loc (b : OnePoint k) {p : k[X]} (hp : p.natDegree ≤ 1) (m : ℕ) :
    loc2 b m (p ^ m) = loc2 b 1 p ^ m := by
  induction m with
  | zero => simp [loc_zero_one_eq]
  | succ m ih =>
    have hm : (p ^ m).natDegree ≤ m := natDegree_pow_le.trans (by nlinarith)
    rw [pow_succ, loc_add_mul_eq b hm hp, ih, pow_succ]

theorem mulSum_monic (b : OnePoint k) : (mulSum b).Monic := by
  induction b using OnePoint.rec with
  | infty => exact monic_one
  | coe c => exact monic_X_sub_C c

theorem mulSum_natDegree_le_one (b : OnePoint k) : (mulSum b).natDegree ≤ 1 := by
  induction b using OnePoint.rec with
  | infty => simp [mulSum_infty_onePoint_eq]
  | coe c => simp [mulSum_onePoint_eq_sub]

theorem mulSum_pow_natDegree_le (b : OnePoint k) (m : ℕ) : (mulSum b ^ m).natDegree ≤ m :=
  natDegree_pow_le.trans (by have := mulSum_natDegree_le_one b; nlinarith)

theorem loc_one_mulSum_eq (b : OnePoint k) : loc2 b 1 (mulSum b) = X := by
  induction b using OnePoint.rec with
  | infty => simp [loc_infty_eq_reflect, mulSum_infty_onePoint_eq]
  | coe c => simp [loc_onePoint_eq_comp, mulSum_onePoint_eq_sub]

theorem elimPow_natDegree_le (b : OnePoint k) (e : ℕ) : (elimPowEq b e).natDegree ≤ e := by
  induction b using OnePoint.rec with
  | infty => simp [elimPowEq]
  | coe c => simp [elimPowEq]

theorem loc_elimPow_eq_one (b : OnePoint k) (e : ℕ) : loc2 b e (elimPowEq b e) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [loc_infty_eq_reflect, elimPowEq, reflect_monomial]
  | coe c => simp [loc_onePoint_eq_comp, elimPowEq]

theorem isCoprime_loc_one_mulSum {b b' : OnePoint k} (h : b ≠ b') : IsCoprime X (loc2 b' 1 (mulSum b)) := by
  rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff]
  induction b using OnePoint.rec with
  | infty =>
    induction b' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe c' => simp [loc_onePoint_eq_comp, mulSum_infty_onePoint_eq]
  | coe c =>
    induction b' using OnePoint.rec with
    | infty => simp [loc_infty_eq_reflect, mulSum_onePoint_eq_sub]
    | coe c' =>
      have hc : c' - c ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      simpa [loc_onePoint_eq_comp, mulSum_onePoint_eq_sub] using hc

theorem powDvd_zero3 (b : OnePoint k) (D : ℕ) (q : k[X]) : PowDvdLoc b D 0 q := by simp [PowDvdLoc]

theorem powDvd_zero2 (b : OnePoint k) (D m : ℕ) : PowDvdLoc b D m (0 : k[X]) := by simp [PowDvdLoc, loc_zero_eq_zero]

theorem PowDvdLoc.mono {b : OnePoint k} {D m m' : ℕ} {q : k[X]} (h : PowDvdLoc b D m q) (hm : m' ≤ m) : PowDvdLoc b D m' q :=
  (pow_dvd_pow X hm).trans h

theorem PowDvdLoc.aux36 {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : PowDvdLoc b D m p) (hq : PowDvdLoc b D m q) :
    PowDvdLoc b D m (p - q) := by
  rw [PowDvdLoc, loc_sub_eq_loc]
  exact dvd_sub hp hq

theorem PowDvdLoc.mul22 {b : OnePoint k} {D m : ℕ} {q : k[X]} (a : k) (hq : PowDvdLoc b D m q) : PowDvdLoc b D m (C a * q) := by
  rw [PowDvdLoc, loc_mul_eq_mul]
  exact Dvd.dvd.mul_left hq _

theorem PowDvdLoc.mul {b : OnePoint k} {D E m m' : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : PowDvdLoc b D m p) (hq : PowDvdLoc b E m' q) : PowDvdLoc b (D + E) (m + m') (p * q) := by
  rw [PowDvdLoc, loc_add_mul_eq b dp dq, pow_add]
  exact mul_dvd_mul hp hq

theorem powDvd_mulSum_pow (b : OnePoint k) (m : ℕ) : PowDvdLoc b m m (mulSum b ^ m) := by
  rw [PowDvdLoc, loc_pow_eq_loc b (mulSum_natDegree_le_one b), loc_one_mulSum_eq]

theorem powDvd_iff_le_elimSub {b : OnePoint k} {D m : ℕ} {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) :
    PowDvdLoc b D m q ↔ m ≤ elimSubNatDegree b D q := by
  induction b using OnePoint.rec with
  | infty =>
    change X ^ m ∣ reflect D q ↔ m ≤ D - q.natDegree
    rw [X_pow_dvd_iff]
    constructor
    · intro h
      by_contra hm
      have hc := h (D - q.natDegree) (by omega)
      rw [coeff_reflect, revAt_le (by omega), Nat.sub_sub_self hq] at hc
      exact h0 (leadingCoeff_eq_zero.1 hc)
    · intro h j hj
      rw [coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | coe c =>
    change X ^ m ∣ q.comp (X + C c) ↔ m ≤ rootMultiplicity c q
    rw [le_rootMultiplicity_iff h0, X_sub_C_pow_dvd_iff]

theorem powDvd_iff_eq_zero {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) :
    PowDvdLoc b D m q ↔ q = 0 ∨ m ≤ elimSubNatDegree b D q := by
  by_cases h0 : q = 0
  · simp [h0, powDvd_zero2]
  · simp [h0, powDvd_iff_le_elimSub h0 hq]

theorem elimSub_add_mul_eq (b : OnePoint k) {D E : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : p ≠ 0) (hq : q ≠ 0) : elimSubNatDegree b (D + E) (p * q) = elimSubNatDegree b D p + elimSubNatDegree b E q := by
  induction b using OnePoint.rec with
  | infty =>
    change D + E - (p * q).natDegree = D - p.natDegree + (E - q.natDegree)
    rw [natDegree_mul hp hq]
    omega
  | coe c => exact rootMultiplicity_mul (mul_ne_zero hp hq)

theorem PowDvdLoc.powDvd_add_one_sub {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : PowDvdLoc b D m p) (hq : PowDvdLoc b D m q)
    (hp' : ¬ PowDvdLoc b D (m + 1) p) : ∃ a : k, PowDvdLoc b D (m + 1) (q - C a * p) := by
  obtain ⟨p₁, f670928⟩ := hp
  obtain ⟨q₁, eq⟩ := hq
  have h1 : p₁.coeff 0 ≠ 0 := fun h => hp' (by
    rw [PowDvdLoc, f670928, pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.2 h))
  refine ⟨q₁.coeff 0 / p₁.coeff 0, ?_⟩
  rw [PowDvdLoc, loc_sub_eq_loc, loc_mul_eq_mul, f670928, eq, pow_succ, mul_left_comm, ← mul_sub]
  refine mul_dvd_mul_left _ (X_dvd_iff.2 ?_)
  rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ h1, sub_self]

theorem PowDvdLoc.eq_add_and_natDegree {b : OnePoint k} {D m : ℕ} {q : k[X]} (h : PowDvdLoc b D m q) (h0 : q ≠ 0)
    (hq : q.natDegree ≤ D) : ∃ (e : ℕ) (r : k[X]), D = m + e ∧ r.natDegree ≤ e ∧ q = mulSum b ^ m * r := by
  rw [powDvd_iff_le_elimSub h0 hq] at h
  induction b using OnePoint.rec with
  | infty =>
    change m ≤ D - q.natDegree at h
    exact ⟨D - m, q, by omega, by omega, by simp [mulSum_infty_onePoint_eq]⟩
  | coe c =>
    obtain ⟨r, hr⟩ := (le_rootMultiplicity_iff h0).1 h
    have hr0 : r ≠ 0 := fun e => h0 (by rw [hr, e, mul_zero])
    have hd : q.natDegree = m + r.natDegree := by
      rw [hr, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) hr0, natDegree_pow, natDegree_X_sub_C, mul_one]
    exact ⟨D - m, r, by omega, by omega, hr⟩

theorem PowDvdLoc.powDvd {b b' : OnePoint k} (hb : b ≠ b') {m e m' : ℕ} {r : k[X]} (hr : r.natDegree ≤ e)
    (h : PowDvdLoc b' (m + e) m' (mulSum b ^ m * r)) : PowDvdLoc b' e m' r := by
  rw [PowDvdLoc, loc_add_mul_eq b' (mulSum_pow_natDegree_le b m) hr, loc_pow_eq_loc b' (mulSum_natDegree_le_one b)] at h
  exact (isCoprime_loc_one_mulSum hb).pow.dvd_of_dvd_mul_left h

def prodMemPow (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] := ∏ v ∈ N, mulSum (b v) ^ m v

theorem prodMem_ne_zero (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : prodMemPow m N b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (mulSum_monic (b v)).ne_zero

theorem prodMem_natDegree_le_sum (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    (prodMemPow m N b).natDegree ≤ ∑ v ∈ N, m v :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => mulSum_pow_natDegree_le (b v) (m v))

theorem prodMem_eq_gt_mul_eq_prodMem (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    prodMemPow (fun v => 2 * n v) N b = prodMemElim n N b := by
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp [mulSum_infty_onePoint_eq]
  | coe c => simp [mulSum_onePoint_eq_sub]

theorem powDvd_sum_mem_prodMem (m : ι → ℕ) {N : Finset ι} (b : ι → OnePoint k) {v : ι} (fn94 : v ∈ N) :
    PowDvdLoc (b v) (∑ w ∈ N, m w) (m v) (prodMemPow m N b) := by
  classical
  rw [prodMemPow, ← Finset.mul_prod_erase N _ fn94, ← Finset.add_sum_erase N _ fn94]
  exact PowDvdLoc.mul (m' := 0) (mulSum_pow_natDegree_le _ _) (prodMem_natDegree_le_sum m (N.erase v) b) (powDvd_mulSum_pow _ _)
    (powDvd_zero3 _ _ _)

theorem eq_sum_mem_add (m : ι → ℕ) (b : ι → OnePoint k) (N : Finset ι) (hb : Set.InjOn b N) {D : ℕ}
    {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) (h : ∀ v ∈ N, PowDvdLoc (b v) D (m v) q) :
    ∃ (e : ℕ) (r : k[X]), D = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧ q = prodMemPow m N b * r := by
  classical
  induction N using Finset.induction_on generalizing D q with
  | empty => exact ⟨D, q, by simp, hq, by simp [prodMemPow]⟩
  | insert v N fn94 ih =>
    obtain ⟨e, r, rfl, hr, rfl⟩ := (h v (Finset.mem_insert_self v N)).eq_add_and_natDegree h0 hq
    have h6 : ∀ w ∈ N, b v ≠ b w := fun w hw e =>
      fn94 (hb (by simp) (by simp [hw]) e ▸ hw)
    obtain ⟨e', r', rfl, hr', rfl⟩ := ih (hb.mono (by simp)) (right_ne_zero_of_mul h0) hr
      fun w hw => (h w (Finset.mem_insert_of_mem hw)).powDvd (h6 w hw) hr
    refine ⟨e', r', by rw [Finset.sum_insert fn94, add_assoc], hr', ?_⟩
    rw [prodMemPow, prodMemPow, Finset.prod_insert fn94, mul_assoc]

end CoreLib.ModP.NSAux14
