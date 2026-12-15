import Arithmetic.ExplicitBounds.NSLeExpSub.SubOneMulExistsDerivationEq
import Arithmetic.ExplicitBounds.NSLeExpSub.MulEqMulExistsDerivation

section

noncomputable section

open NS287.V IntermediateField
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

private theorem eq_sum_fin_existsFin (hx : TranscendentalAndIsSeparable k x) (h : F) :
    h = ∑ i : Fin p, existsFinImp p x h i ^ p * x ^ (i : ℕ) := by
  have hu := eq_sum_fin_pow p hx h
  rw [existsFinImp, dite_eq_left hu]
  exact hu.exists.choose_spec

private theorem mul_add_eq_sub {m : ℤ} {i : ℕ} (hi : i < p) :
    (p : ℤ) * m + i = -1 ↔ m = -1 ∧ i = p - 1 := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hi' : (i : ℤ) < p := by exact_mod_cast hi
  have h6 : (0 : ℤ) ≤ i := by positivity
  constructor
  · intro h
    have hm : m = -1 := by
      rcases lt_trichotomy m (-1) with hm | hm | hm
      · have : (p : ℤ) * m ≤ p * (-2) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
      · exact hm
      · have : (p : ℤ) * 0 ≤ p * m := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
    subst hm
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    push_cast [Nat.cast_sub hp]
    ring

omit [IsAlgClosed k] [Struct69 k F] [CharP F p] in
private theorem le_mul_add (P : fn3 k F) {u : F} (hu : P.fn66 u = 1) (c : Fin p → F) {g : F}
    (hg : g = ∑ i : Fin p, c i ^ p * u ^ (i : ℕ)) (j : Fin p) (hj : c j ≠ 0) :
    P.fn66 g ≤ p * P.fn66 (c j) + (j : ℕ) := by
  have u0 : u ≠ 0 := by
    rintro rfl
    simp [fn3.fn66] at hu
  set a : Fin p → F := fun i => c i ^ p * u ^ (i : ℕ) with ha
  have h6 : ∀ i, c i ≠ 0 → P.fn66 (a i) = p * P.fn66 (c i) + (i : ℕ) := fun i hi => by
    rw [ha, P.mul_eq_add3 (pow_ne_zero _ hi) (pow_ne_zero _ u0), ← zpow_natCast (c i),
      ← zpow_natCast u, P.pow_eq_mul2, P.pow_eq_mul2, hu, mul_one]
  have ne_zero11 : ∀ i, c i ≠ 0 → a i ≠ 0 := fun i hi =>
    mul_ne_zero (pow_ne_zero _ hi) (pow_ne_zero _ u0)
  have : Nonempty (Fin p) := ⟨j⟩
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => P.1 (a i))
    Finset.univ_nonempty
  have hj0 : P.1 (a j) ≠ 0 := (map_ne_zero _).2 (ne_zero11 j hj)
  have hi₀ : a i₀ ≠ 0 := by
    intro e
    have := hmax j (Finset.mem_univ _)
    rw [e, map_zero] at this
    exact hj0 (le_antisymm this zero_le)
  have hc₀ : c i₀ ≠ 0 := by
    intro e
    exact hi₀ (by simp [ha, e, (Fact.out : p.Prime).ne_zero])
  have hlt : ∀ i ∈ Finset.univ.erase i₀, P.1 (a i) < P.1 (a i₀) := by
    intro i hi
    have h8 : i ≠ i₀ := Finset.ne_of_mem_erase hi
    by_cases hci : c i = 0
    · rw [show a i = 0 by simp [ha, hci, (Fact.out : p.Prime).ne_zero], map_zero]
      exact zero_lt_iff.2 ((map_ne_zero _).2 hi₀)
    refine lt_of_le_of_ne (hmax i (Finset.mem_univ _)) fun e => h8 ?_
    have e' : P.fn66 (a i) = P.fn66 (a i₀) := by rw [fn3.fn66, fn3.fn66, e]
    rw [h6 i hci, h6 i₀ hc₀] at e'
    have hi' : ((i : ℕ) : ℤ) < p := by exact_mod_cast i.2
    have hi₀' : ((i₀ : ℕ) : ℤ) < p := by exact_mod_cast i₀.2
    have key : ((i : ℕ) : ℤ) - (i₀ : ℕ) = p * (P.fn66 (c i₀) - P.fn66 (c i)) := by linarith
    have hp0 : (0 : ℤ) ≤ p := by positivity
    rcases lt_trichotomy (P.fn66 (c i₀) - P.fn66 (c i)) 0 with hm | hm | hm
    · have : (p : ℤ) * (P.fn66 (c i₀) - P.fn66 (c i)) ≤ p * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) hp0
      have : (0 : ℤ) ≤ (i : ℕ) := by positivity
      linarith
    · rw [hm, mul_zero, sub_eq_zero] at key
      exact Fin.ext (by exact_mod_cast key)
    · have : (p : ℤ) * 1 ≤ p * (P.fn66 (c i₀) - P.fn66 (c i)) :=
        mul_le_mul_of_nonneg_left (by omega) hp0
      have : (0 : ℤ) ≤ (i₀ : ℕ) := by positivity
      linarith
  have hg' : P.1 g = P.1 (a i₀) := by
    rw [hg, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    exact P.1.map_add_eq_of_lt_left (P.1.map_sum_lt ((map_ne_zero _).2 hi₀) hlt)
  have hle : P.1 (a j) ≤ P.1 (a i₀) := hmax j (Finset.mem_univ _)
  have hg0 : g ≠ 0 := by
    intro e
    rw [e, map_zero] at hg'
    exact (map_ne_zero _).2 hi₀ hg'.symm
  rw [P.one_eq10 (ne_zero11 j hj), P.one_eq10 hi₀, WithZero.exp_le_exp, neg_le_neg_iff] at hle
  have : P.fn66 g = P.fn66 (a i₀) := by rw [fn3.fn66, fn3.fn66, hg']
  rw [this, ← h6 j hj]
  exact hle

private theorem le_mul_subOne_add (P : fn3 k F) {g : F} (hc : subOneSub_lt p P.u g ≠ 0) :
    P.fn66 g ≤ p * P.fn66 (subOneSub_lt p P.u g) + (p - 1 : ℕ) :=
  le_mul_add p P P.one_eq_exp_sub_one_and_eq.2.1 _ (eq_sum_fin_existsFin p (transcendentalAnd2 P) g)
    ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ hc

theorem add_existsDerivation_div_le (hx : TranscendentalAndIsSeparable k x) (P : fn3 k F) {h : F} (hh : h ≠ 0)
    (hc : subOneSub_lt p x h ≠ 0) :
    (P.fn66 h + existsDerivationVariableDef k x P) / (p : ℤ) ≤ P.fn66 (subOneSub_lt p x h) + existsDerivationVariableDef k x P := by
  have hu := transcendentalAnd2 (k := k) P
  have hd : existsDerivationEq k P.u x ≠ 0 := (transcendentalAnd_iff_existsDerivation_ne hu).1 hx
  have h6 := subOne_mul_existsDerivation_eq p hu hx h
  have hc' : subOneSub_lt p P.u (h * existsDerivationEq k P.u x) ≠ 0 := by
    rw [h6]
    exact mul_ne_zero hc hd
  have key := le_mul_subOne_add p P hc'
  rw [h6, P.mul_eq_add3 hc hd, P.mul_eq_add3 hh hd] at key
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  push_cast [Nat.cast_sub hp] at key
  rw [existsDerivationVariableDef, ← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hp0]
  nlinarith

private theorem mul_sum_mem_eq_sum_mem_mul (P : fn3 k F) {ι : Type} (s : Finset ι) (f : ι → F) :
    mul3 k P.u P (∑ i ∈ s, f i) = ∑ i ∈ s, mul3 k P.u P (f i) := by
  classical
  have hu := transcendentalAnd2 (k := k) P
  refine Finset.induction_on s (by simpa using mul_algebraMap_mul_eq hu P 0 0) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, mul_add_eq_mul3 hu P, ih, Finset.sum_insert ha]

private theorem mul_sum_mem_algebraMap (P : fn3 k F) (s : Finset ℕ) (a : ℕ → k) (e : ℕ → ℤ) {r : F}
    (hr : P.1 r ≤ 1) :
    mul3 k P.u P (∑ j ∈ s, algebraMap k F (a j) * P.u ^ e j + r) =
      ∑ j ∈ s, a j * if e j = -1 then 1 else 0 := by
  have hu := transcendentalAnd2 (k := k) P
  rw [mul_add_eq_mul3 hu P, mul_sum_mem_eq_sum_mem_mul P,
    mul_eq_zero13 hu P (by rwa [existsDerivation_eq_one hu, mul_one]), add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_algebraMap_mul_eq hu P, mul_pow_eq_sub_one_zero]

private theorem one_le_one_and (P : fn3 k F) {f : F} (hf : P.1 f ≤ 1) (n : ℕ) :
    ∃ (a : ℕ → k) (r : F), P.1 r ≤ 1 ∧
      f = ∑ j ∈ Finset.range n, algebraMap k F (a j) * P.u ^ j + P.u ^ n * r := by
  induction n with
  | zero => exact ⟨0, f, hf, by simp⟩
  | succ n ih =>
    obtain ⟨a, r, hr, hfr⟩ := ih
    obtain ⟨b, g, hg, x2⟩ := one_le_one_and_eq_algebraMap_add P hr
    refine ⟨fun j => if j < n then a j else b, g, hg, ?_⟩
    have hs : ∑ j ∈ Finset.range n, algebraMap k F (if j < n then a j else b) * P.u ^ j =
        ∑ j ∈ Finset.range n, algebraMap k F (a j) * P.u ^ j :=
      Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.1 hj)]
    show f = ∑ j ∈ Finset.range (n + 1), algebraMap k F (if j < n then a j else b) * P.u ^ j +
      P.u ^ (n + 1) * g
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl n), hs, hfr, x2]
    ring

private theorem one_le_one_and_eq_sum_mem (P : fn3 k F) (c : F) :
    ∃ (N : ℕ) (a : ℕ → k) (r : F), P.1 r ≤ 1 ∧
      c = ∑ j ∈ Finset.range N, algebraMap k F (a j) * P.u ^ ((j : ℤ) - N) + r := by
  have u0 := P.one_eq_exp_sub_one_and_eq.2.2
  have hf : P.1 (c * P.u ^ (-P.fn66 c).toNat) ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    rw [← P.zero_le_le, P.mul_eq_add3 hc (pow_ne_zero _ u0), ← zpow_natCast, P.pow_eq_mul2,
      P.one_eq_exp_sub_one_and_eq.2.1]
    omega
  obtain ⟨a, r, hr, he⟩ := one_le_one_and P hf (-P.fn66 c).toNat
  refine ⟨(-P.fn66 c).toNat, a, r, hr, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero (-P.fn66 c).toNat u0)
  rw [he, add_mul, Finset.sum_mul, mul_comm r]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← zpow_natCast P.u (-P.fn66 c).toNat, ← zpow_add₀ u0, sub_add_cancel,
    zpow_natCast]

private theorem mul_pow_mul_pow_eq_sub_one (P : fn3 k F) (c : F) {i : ℕ} (hi : i < p) :
    mul3 k P.u P (c ^ p * P.u ^ i) = if i = p - 1 then mul3 k P.u P c ^ p else 0 := by
  have : CharP k p := ((algebraMap k F).charP_iff_charP p).2 inferInstance
  obtain ⟨N, a, r, hr, rfl⟩ := one_le_one_and_eq_sum_mem P c
  have u0 := P.one_eq_exp_sub_one_and_eq.2.2
  have hu1 : P.1 P.u ≤ 1 := (P.zero_le_le _).1 (by rw [P.one_eq_exp_sub_one_and_eq.2.1]; norm_num)
  have hr' : P.1 (r ^ p * P.u ^ i) ≤ 1 := by
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' hr _) (pow_le_one' hu1 _)
  have h6 : (∑ j ∈ Finset.range N, algebraMap k F (a j) * P.u ^ ((j : ℤ) - N) + r) ^ p *
      P.u ^ i = ∑ j ∈ Finset.range N, algebraMap k F (a j ^ p) *
        P.u ^ ((p : ℤ) * ((j : ℤ) - N) + (i : ℤ)) + r ^ p * P.u ^ i := by
    rw [add_pow_char, sum_pow_char, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← map_pow, mul_comm (p : ℤ), zpow_add₀ u0, zpow_mul, mul_assoc]
    simp only [zpow_natCast]
  rw [h6, mul_sum_mem_algebraMap P _ _ (fun j => (p : ℤ) * ((j : ℤ) - N) + (i : ℤ)) hr',
    mul_sum_mem_algebraMap P _ _ (fun j => (j : ℤ) - N) hr]
  split_ifs with hip
  · subst hip
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff := mul_add_eq_sub p (m := (j : ℤ) - N) hi
    simp only [and_true] at hiff
    rw [mul_pow]
    by_cases hj : (j : ℤ) - N = -1
    · rw [ite_eq_left (hiff.2 hj), ite_eq_left hj, one_pow]
    · rw [ite_eq_right (mt hiff.1 hj), ite_eq_right hj, zero_pow (Fact.out : p.Prime).ne_zero]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right fun h => hip ((mul_add_eq_sub p hi).1 h).2, mul_zero]

private theorem mul_subOne_pow_eq (P : fn3 k F) (g : F) :
    mul3 k P.u P (subOneSub_lt p P.u g) ^ p = mul3 k P.u P g := by
  have hu := transcendentalAnd2 (k := k) P
  have e := eq_sum_fin_existsFin p hu g
  conv_rhs => rw [e]
  rw [mul_sum_mem_eq_sum_mem_mul P,
    Finset.sum_eq_single ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩]
  · rw [mul_pow_mul_pow_eq_sub_one p P _ (Fin.is_lt _), ite_eq_left rfl]
    rfl
  · intro i _ hi
    rw [mul_pow_mul_pow_eq_sub_one p P _ i.2, ite_eq_right fun h => hi (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mul_subOne_pow_eq_mul (hx : TranscendentalAndIsSeparable k x) (P : fn3 k F) (h : F) :
    mul3 k x P (subOneSub_lt p x h) ^ p = mul3 k x P h := by
  have hu := transcendentalAnd2 (k := k) P
  have h6 : ∀ y, mul3 k P.u P y = eqSubToNat P y := fun y => by
    rw [mul3, existsDerivation_eq_one hu, mul_one]
  have := mul_subOne_pow_eq p P (h * existsDerivationEq k P.u x)
  rw [subOne_mul_existsDerivation_eq p hu hx h, h6, h6] at this
  exact this

end ExplicitBounds2.NSLeExpSub
