module

public import Arithmetic.CoreLib.ModP.MaxNatDegreeDef

@[expose] public section

open Polynomial
noncomputable section
namespace CoreLib.ModP.NSAux22

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def linForm (D : ℕ) (q : k[X]) (x y : A) : A := MvPolynomial.aeval ![x, y] (q.homogenize D)

theorem linForm_eq_sum (D : ℕ) (q : k[X]) (x y : A) :
    linForm D q x y = ∑ i ∈ Finset.range (D + 1), algebraMap k A (q.coeff i) * x ^ i * y ^ (D - i) := by
  rw [linForm, homogenize, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]

theorem linForm_add_eq_linForm_add_linForm (D : ℕ) (p q : k[X]) (x y : A) : linForm D (p + q) x y = linForm D p x y + linForm D q x y := by
  simp [linForm]

theorem linForm_sub_eq_linForm (D : ℕ) (p q : k[X]) (x y : A) : linForm D (p - q) x y = linForm D p x y - linForm D q x y := by
  simp [linForm]

theorem linForm_mul_eq_algebraMap (D : ℕ) (c : k) (q : k[X]) (x y : A) :
    linForm D (C c * q) x y = algebraMap k A c * linForm D q x y := by
  simp [linForm]

theorem linForm_sum_eq_eq {ι : Type} (s : Finset ι) (D : ℕ) (q : ι → k[X]) (x y : A) :
    linForm D (∑ i ∈ s, q i) x y = ∑ i ∈ s, linForm D (q i) x y := by
  simp [linForm, homogenize_finsetSum]

theorem linForm_one_eq_pow (D : ℕ) (x y : A) : linForm D (1 : k[X]) x y = y ^ D := by
  simp [linForm]

theorem linForm_add_mul_eq {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) (x y : A) :
    linForm (D + E) (p * q) x y = linForm D p x y * linForm E q x y := by
  simp [linForm, homogenize_mul p q hp hq]

theorem pow_natDegree_le2 {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : (L ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n hL

theorem linForm_pow_eq_linForm {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) (x y : A) :
    linForm n (L ^ n) x y = linForm 1 L x y ^ n := by
  induction n with
  | zero => simp [linForm_one_eq_pow]
  | succ n ih => rw [pow_succ, linForm_add_mul_eq (pow_natDegree_le2 hL n) hL, ih, pow_succ]

theorem linForm_one_mul_add (a b : k) (x y : A) :
    linForm 1 (C a * X + C b) x y = algebraMap k A a * x + algebraMap k A b * y := by
  simp [linForm]

theorem linForm_mul_eq_pow (D : ℕ) (q : k[X]) (c x y : A) : linForm D q (c * x) (c * y) = c ^ D * linForm D q x y := by
  rw [linForm_eq_sum, linForm_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left]
  ring

theorem linForm_one_eq {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : linForm D q X 1 = q :=
  aeval_homogenize_X_one q hq

theorem linForm_one_eq_eval {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : linForm D q v 1 = q.eval v := by
  rw [linForm, aeval_homogenize_of_eq_one hq _ (by simp)]
  simp

theorem linForm_one_zero_eq (D : ℕ) (q : k[X]) : linForm D q (1 : k) 0 = q.coeff D := by
  rw [linForm_eq_sum, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro i hi
    have : D - i ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
    simp [this]

theorem linForm_natDegree_le (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) :
    (linForm D q L L').natDegree ≤ D := by
  rw [linForm_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_assoc, algebraMap_eq]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have h₁ := pow_natDegree_le2 hL i
  have h₂ := pow_natDegree_le2 hL' (D - i)
  omega

theorem linForm_eq_linForm_one (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) (x y : A) :
    linForm D (linForm D q L L') x y = linForm D q (linForm 1 L x y) (linForm 1 L' x y) := by
  rw [linForm_eq_sum D q L L', linForm_sum_eq_eq, linForm_eq_sum D q]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left, mul_assoc, algebraMap_eq, linForm_mul_eq_algebraMap,
    linForm_add_mul_eq (pow_natDegree_le2 hL i) (pow_natDegree_le2 hL' j), linForm_pow_eq_linForm hL, linForm_pow_eq_linForm hL',
    mul_assoc]

def eq31 (s : OnePoint k) : k := s.elim 1 id
def elimZeroEq3 (s : OnePoint k) : k := s.elim 0 fun _ => 1
def val (D : ℕ) (q : k[X]) (s : OnePoint k) : k := linForm D q (eq31 s) (elimZeroEq3 s)
def mulSum (s : OnePoint k) : k[X] := s.elim 1 fun v => X - C v

theorem natDegree_le_maxNat2 (f g : k[X]) : f.natDegree ≤ maxNatDegreeDef f g := le_max_left _ _

theorem natDegree_le_maxNat (f g : k[X]) : g.natDegree ≤ maxNatDegreeDef f g := le_max_right _ _

theorem infty_eq_coeff (D : ℕ) (q : k[X]) : val D q OnePoint.infty = q.coeff D := linForm_one_zero_eq D q

theorem eq256 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : val D q v = q.eval v := linForm_one_eq_eval hq v

theorem natDegree_le_one (s : OnePoint k) : (mulSum s).natDegree ≤ 1 := by
  cases s <;> simp [mulSum]

theorem ne_zero29 (s : OnePoint k) : mulSum s ≠ 0 := by
  cases s <;> simp [mulSum, X_sub_C_ne_zero]

theorem one_mulSum_eq_zero (s : OnePoint k) : val 1 (mulSum s) s = 0 := by
  cases s with
  | infty => simp [infty_eq_coeff, mulSum, coeff_one]
  | coe v => rw [eq256 (natDegree_le_one _)]; simp [mulSum]

theorem eq_mul_mulSum {L : k[X]} (hL : L.natDegree ≤ 1) {s : OnePoint k} (h : val 1 L s = 0) :
    ∃ c : k, L = C c * mulSum s := by
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hL
  cases s with
  | infty => exact ⟨b, by simpa [val, linForm_one_mul_add, eq31, elimZeroEq3, mulSum] using h⟩
  | coe v =>
    have hb : b = -(a * v) := by
      simp only [val, linForm_one_mul_add, eq31, elimZeroEq3, OnePoint.elim_some, id, Algebra.algebraMap_self_apply] at h
      linear_combination h
    exact ⟨a, by simp [hb, mulSum, sub_eq_add_neg, mul_add]⟩

theorem isCoprime_mulSum {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) {s : OnePoint k} (h : val D q s ≠ 0) :
    IsCoprime (mulSum s) q := by
  cases s with
  | infty => exact isCoprime_one_left
  | coe v =>
    rw [eq256 hq] at h
    exact (irreducible_X_sub_C v).coprime_iff_not_dvd.mpr fun hd => h (dvd_iff_isRoot.mp hd)

theorem elimEq_eq_linForm_one (l : OnePoint k) (f g : k[X]) : elimEqGtSubMul l f g = linForm 1 (mulSum l) g f := by
  cases l <;> simp [elimEqGtSubMul, mulSum, linForm]

theorem elimDiv_eq_div_maxNat (f g : k[X]) (s : OnePoint k) :
    elimDivCoeff f g s = div2 (val (maxNatDegreeDef f g) f s) (val (maxNatDegreeDef f g) g s) := by
  cases s with
  | infty => simp [elimDivCoeff, infty_eq_coeff]
  | coe v => rw [eq256 (natDegree_le_maxNat2 f g), eq256 (natDegree_le_maxNat f g)]; rfl

theorem le_elimSub_iff_exists {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    m ≤ elimSubNatDegree b D q ↔ ∃ (E : ℕ) (r : k[X]), D = m + E ∧ r.natDegree ≤ E ∧ q = mulSum b ^ m * r := by
  cases b with
  | infty =>
    simp only [elimSubNatDegree, mulSum, OnePoint.elim_infty, one_pow, one_mul]
    constructor
    · intro h
      exact ⟨D - m, q, by omega, by omega, rfl⟩
    · rintro ⟨E, r, rfl, hr, rfl⟩
      omega
  | coe v =>
    simp only [elimSubNatDegree, mulSum, OnePoint.elim_some]
    rw [le_rootMultiplicity_iff h₀]
    constructor
    · rintro ⟨r, rfl⟩
      have hr : r ≠ 0 := right_ne_zero_of_mul h₀
      rw [natDegree_mul (left_ne_zero_of_mul h₀) hr, natDegree_pow, natDegree_X_sub_C, mul_one] at hq
      exact ⟨D - m, r, by omega, by omega, rfl⟩
    · rintro ⟨E, r, -, -, rfl⟩
      exact dvd_mul_right _ _

theorem elimSub_mul_eq_elimSub (b : OnePoint k) (D : ℕ) {c : k} (hc : c ≠ 0) (q : k[X]) :
    elimSubNatDegree b D (C c * q) = elimSubNatDegree b D q := by
  cases b with
  | infty => simp [elimSubNatDegree, natDegree_C_mul hc]
  | coe v =>
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · simp [elimSubNatDegree, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hq)]

theorem maxNat_ne_zero_or {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (maxNatDegreeDef f g) f s ≠ 0 ∨ val (maxNatDegreeDef f g) g s ≠ 0 := by
  cases s with
  | infty =>
    rw [infty_eq_coeff, infty_eq_coeff]
    by_contra hc
    push Not at hc
    have key : ∀ {p : k[X]} {D : ℕ}, p.natDegree ≤ D → p.coeff D = 0 → p = 0 ∨ p.natDegree < D :=
      fun {p D} hp h0 => hp.eq_or_lt.imp_left fun e => leadingCoeff_eq_zero.mp (by rw [leadingCoeff, e, h0])
    have x2 := h.ne_zero_or_ne_zero
    rcases key (le_max_left _ _) hc.1 with hf | hf <;> rcases key (le_max_right _ _) hc.2 with hg | hg <;>
      simp_all [maxNatDegreeDef]
    omega
  | coe v =>
    rw [eq256 (natDegree_le_maxNat2 f g), eq256 (natDegree_le_maxNat f g)]
    exact aeval_ne_zero_of_isCoprime h v

theorem maxNat_eq {D : ℕ} {f g : k[X]} (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (h : val D f OnePoint.infty ≠ 0 ∨ val D g OnePoint.infty ≠ 0) : maxNatDegreeDef f g = D := by
  rw [infty_eq_coeff, infty_eq_coeff] at h
  refine le_antisymm (max_le hf hg) ?_
  rcases h with h | h
  · exact le_max_of_le_left (le_natDegree_of_ne_zero h)
  · exact le_max_of_le_right (le_natDegree_of_ne_zero h)

theorem div_mul_eq_div {c : k} (hc : c ≠ 0) (x y : k) : div2 (c * x) (c * y) = div2 x y := by
  by_cases hx : x = 0 <;> simp [div2, hc, hx, mul_div_mul_left _ _ hc]

theorem ne_zero_and_eq_mul_div_and {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ y = c * eq31 (div2 x y) ∧ x = c * elimZeroEq3 (div2 x y) := by
  by_cases hx : x = 0
  · exact ⟨y, h.resolve_left (not_not.mpr hx), by simp [div2, hx, eq31], by simp [div2, hx, elimZeroEq3]⟩
  · exact ⟨x, hx, by simp [div2, hx, eq31, mul_div_cancel₀], by simp [div2, hx, elimZeroEq3]⟩

end CoreLib.ModP.NSAux22
