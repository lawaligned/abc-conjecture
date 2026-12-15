import Arithmetic.ExplicitBounds.FactPrimeFieldCharPZero.SumIndicatorOne
import Arithmetic.ExplicitBounds.FactPrimeFieldCharPZero.PowWeightEqProd
import Arithmetic.ExplicitBounds.FactPrimeFieldCharPZero.AbsWeightOneEq

noncomputable section

namespace ExplicitBounds2.FactPrimeFieldCharPZero

open scoped ENNReal

variable (p : ℕ) [Fact p.Prime]

open Classical in
private def powWeightAddOne {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop)
    (b : Fin s × Fin m →₀ ℕ) : ℝ≥0∞ :=
  if A b then x ^ Finsupp.weight (NSEq.addOneMul p) b else 0

omit [Fact p.Prime] in
private theorem sumPow_eq_sum_powWeight {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    sumPowWeight p x A = ∑' b, powWeightAddOne p x A b := rfl

omit [Fact p.Prime] in
theorem sum_pow_mul_sumIndicator {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    ∑' w : ℕ, x ^ w * sumIndicatorOne {b | Finsupp.weight (NSEq.addOneMul p) b ≤ w ∧ A b} =
      sumPowWeight p x A * (1 - x)⁻¹ := by
  simp only [sumIndicatorOne, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, sumPow_eq_sum_powWeight, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  by_cases hA : A b
  · simp only [powWeightAddOne, hA, ↓reduceIte]
    rw [← sum_le_pow_zero]
    refine tsum_congr fun w => ?_
    by_cases h : Finsupp.weight (NSEq.addOneMul p) b ≤ w <;> simp [h, hA]
  · simp [powWeightAddOne, hA]

omit [Fact p.Prime] in
private theorem add_mul_pow_lt {d l t m : ℕ} (h : ¬ |(d : ℤ) - l * p ^ m| ≤ t * p ^ m) :
    (l + t) * p ^ m < d ∨ d + t * p ^ m < l * p ^ m := by
  rw [abs_le, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · right
    have h' : (d : ℤ) + t * p ^ m < l * p ^ m := by linarith
    exact_mod_cast h'
  · left
    have h' : ((l : ℤ) + t) * p ^ m < d := by linarith
    exact_mod_cast h'

omit [Fact p.Prime] in
private theorem sum_pow_mul_sumIndicator2 {s l : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1)
    (h6 : x ^ p ^ 2 ^ l = 2⁻¹) (t : ℕ) :
    ∑' w, x ^ w * sumIndicatorOne
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (NSEq.addOneMul p) b ≤ w ∧ ¬ AbsWeightOneEq p l t
            w b} ≤
      (∑ i, (sumPowWeight p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
            (l + t) * p ^ 2 ^ l < Finsupp.weight (NSEq.oneEqPowOne p i) b) +
          sumPowWeight p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
            Finsupp.weight (NSEq.oneEqPowOne p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^ l)) +
        2⁻¹ ^ t * sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True)) * (1 - x)⁻¹ := by
  calc _ = ∑' b, ∑' w, x ^ w * {b : Fin s × Fin (2 ^ l) →₀ ℕ |
          Finsupp.weight (NSEq.addOneMul p) b ≤ w ∧ ¬ AbsWeightOneEq p l t w b}.indicator 1 b := by
        simp only [sumIndicatorOne, ← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_comm
    _ ≤ ∑' b : Fin s × Fin (2 ^ l) →₀ ℕ,
          (∑ i, (powWeightAddOne p x
              (fun b => (l + t) * p ^ 2 ^ l < Finsupp.weight (NSEq.oneEqPowOne p i) b) b +
            powWeightAddOne p x
                (fun b => Finsupp.weight (NSEq.oneEqPowOne p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^
                    l) b) +
          2⁻¹ ^ t * powWeightAddOne p x (fun _ => True) b) * (1 - x)⁻¹ := by
        refine ENNReal.tsum_le_tsum fun b => ?_
        by_cases h9 : ∀ i, |(Finsupp.weight (NSEq.oneEqPowOne p i) b : ℤ) - l * p ^ 2 ^ l| ≤ t
            * p ^ 2 ^ l
        · calc ∑' w, x ^ w * _ ≤
                ∑' w, (if Finsupp.weight (NSEq.addOneMul p) b + t * p ^ 2 ^ l + 1 ≤ w then x ^
                    w else 0) := by
                refine ENNReal.tsum_le_tsum fun w => ?_
                by_cases hw : Finsupp.weight (NSEq.addOneMul p) b ≤ w ∧ ¬ AbsWeightOneEq p l t w b
                · have h3 : Finsupp.weight (NSEq.addOneMul p) b + t * p ^ 2 ^ l + 1 ≤ w := by
                    by_contra h3
                    exact hw.2 ⟨h9, hw.1, by omega⟩
                  simp [hw, h3]
                · simp [hw]
            _ = x ^ (Finsupp.weight (NSEq.addOneMul p) b + t * p ^ 2 ^ l + 1) * (1 - x)⁻¹ :=
                sum_le_pow_zero _ _
            _ ≤ _ := by
                gcongr
                calc x ^ (Finsupp.weight (NSEq.addOneMul p) b + t * p ^ 2 ^ l + 1)
                      ≤ x ^ (Finsupp.weight (NSEq.addOneMul p) b + t * p ^ 2 ^ l) :=
                        pow_le_pow_right_of_le_one' hx1 le_self_add
                  _ = 2⁻¹ ^ t * x ^ Finsupp.weight (NSEq.addOneMul p) b := by
                      rw [pow_add, pow_mul', h6, mul_comm]
                  _ ≤ _ := by simp only [powWeightAddOne, ↓reduceIte]; exact le_add_self
        · simp only [not_forall, not_le] at h9
          obtain ⟨i, hi⟩ := h9
          calc ∑' w, x ^ w * _ ≤ ∑' w, (if Finsupp.weight (NSEq.addOneMul p) b ≤ w then x ^ w
              else 0) := by
                refine ENNReal.tsum_le_tsum fun w => ?_
                by_cases hw : Finsupp.weight (NSEq.addOneMul p) b ≤ w ∧ ¬ AbsWeightOneEq p l t w b
                    <;> simp [hw]
            _ = x ^ Finsupp.weight (NSEq.addOneMul p) b * (1 - x)⁻¹ := sum_le_pow_zero _ _
            _ ≤ _ := by
                gcongr
                refine le_trans ?_ le_self_add
                refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
                  powWeightAddOne p x
                      (fun b => (l + t) * p ^ 2 ^ l < Finsupp.weight (NSEq.oneEqPowOne p i) b)
                          b +
                    powWeightAddOne p x
                      (fun b => Finsupp.weight (NSEq.oneEqPowOne p i) b + t * p ^ 2 ^ l < l * p
                          ^ 2 ^ l) b)
                  (fun _ _ => zero_le) (Finset.mem_univ i))
                rcases add_mul_pow_lt p (not_le.2 hi) with h | h <;> simp [powWeightAddOne, h]
    _ = _ := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_add,
          Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ENNReal.tsum_mul_left]
        simp only [ENNReal.tsum_add, sumPow_eq_sum_powWeight]

private theorem sum_pow_mul_sumIndicator_fin_pow_imp {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s)
    (hp : 2 * 2 ^ l ≤ p) (hx1 : x < 1) (h6 : x ^ p ^ 2 ^ l = 2⁻¹) (t : ℕ) :
    ∑' w, x ^ w * sumIndicatorOne
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (NSEq.addOneMul p) b ≤ w ∧ ¬ AbsWeightOneEq p l t
            w b} ≤
      ((7 * s : ℕ) : ℝ≥0∞) * (sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹) *
        2⁻¹ ^ (t / 2) := by
  set Z := sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True)
  refine (sum_pow_mul_sumIndicator2 p hx1.le h6 t).trans ?_
  rw [show ((7 * s : ℕ) : ℝ≥0∞) * (Z * (1 - x)⁻¹) * 2⁻¹ ^ (t / 2) =
    ((7 * s : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) * (1 - x)⁻¹ by ring]
  refine mul_le_mul_left ?_ _
  have hq : (2⁻¹ : ℝ≥0∞) ^ t ≤ 2⁻¹ ^ (t / 2) :=
    pow_le_pow_right_of_le_one' (by norm_num) (Nat.div_le_self t 2)
  calc _ ≤ ∑ _i : Fin s, (4 * Z * 2⁻¹ ^ (t / 2) + 2 * Z * 2⁻¹ ^ (t / 2)) + Z * 2⁻¹ ^ (t / 2) :=
        add_le_add (Finset.sum_le_sum fun i _ => add_le_add
          (le_mul_inv_pow (pow_div_mul_sumPow p s l h6 i t))
          ((le_mul_inv_pow (pow_mul_sumPow_eq_pow_eq_gt p s l hp hx1 h6 i t)).trans
            (mul_le_mul_right hq _)))
          (by rw [mul_comm]; exact mul_le_mul_right hq Z)
    _ = ((6 * s + 1 : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((7 * s : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) := by
        gcongr
        omega

private theorem inv_mul_sumPow_eq {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hp : 2 * 2 ^ l ≤ p)
    (hx1 : x < 1) (h6 : x ^ p ^ 2 ^ l = 2⁻¹)
    (h9 : sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ ⊤)
    {c' : ℕ} (h8 : 14 * s ≤ 2 ^ (2 * c')) :
    2⁻¹ * (sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹) ≤
      ∑' w, x ^ w * sumIndicatorOne {b : Fin s × Fin (2 ^ l) →₀ ℕ | AbsWeightOneEq p l (4 * c') w b} := by
  set Z' := sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹
  set S := ∑' w, x ^ w * sumIndicatorOne {b : Fin s × Fin (2 ^ l) →₀ ℕ | AbsWeightOneEq p l (4 * c') w b}
  have h1 : Z' ≤ S + ∑' w, x ^ w * sumIndicatorOne
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (NSEq.addOneMul p) b ≤ w ∧ ¬ AbsWeightOneEq p l (4
          * c') w b} := by
    have hZ' : Z' = ∑' w, x ^ w *
        sumIndicatorOne {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (NSEq.addOneMul p) b ≤ w ∧
            True} :=
      (sum_pow_mul_sumIndicator p x fun _ => True).symm
    rw [hZ', ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun w => ?_
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    simp only [sumIndicatorOne]
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun b => ?_
    by_cases hS : AbsWeightOneEq p l (4 * c') w b
        <;> by_cases hW : Finsupp.weight (NSEq.addOneMul p) b ≤ w <;>
      simp [hS, hW]
  have h2 : ∑' w, x ^ w * sumIndicatorOne {b : Fin s × Fin (2 ^ l) →₀ ℕ |
      Finsupp.weight (NSEq.addOneMul p) b ≤ w ∧ ¬ AbsWeightOneEq p l (4 * c') w b} ≤ 2⁻¹ * Z' := by
    refine (sum_pow_mul_sumIndicator_fin_pow_imp p hs hp hx1 h6 (4 * c')).trans ?_
    have h3 : ((7 * s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (4 * c' / 2) ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 :=
      ge_zero_mul_inv_pow_le_mul (by rw [show 4 * c' / 2 = 2 * c' by omega]; omega)
    rw [Nat.cast_one, one_mul, pow_one] at h3
    calc ((7 * s : ℕ) : ℝ≥0∞) * Z' * 2⁻¹ ^ (4 * c' / 2) =
          ((7 * s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (4 * c' / 2) * Z' := by ring
      _ ≤ 2⁻¹ * Z' := mul_le_mul_left h3 _
  have h4 : 2⁻¹ * Z' + 2⁻¹ * Z' ≤ S + 2⁻¹ * Z' := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    exact h1.trans (add_le_add le_rfl h2)
  exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by norm_num) h9) h4

private theorem sum_mul_lt_pow {s : ℕ} (hs : 0 < s) (c' : ℕ) :
    ∑' y, (if 4 * c' < y then ((y ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ ((y - 1) / 2) else 0) ≤
      ((16 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' := by
  calc _ ≤ ∑' y, ((2 * (4 * s) ^ s : ℕ) : ℝ≥0∞) *
        (if c' ≤ y / 4 then (2⁻¹ : ℝ≥0∞) ^ (y / 4) else 0) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        split_ifs with h1 h2
        · refine ge_zero_mul_inv_pow_le_mul ?_
          calc y ^ s * 2 ^ (y / 4) ≤ (4 * s) ^ s * 2 ^ (y / 4) * 2 ^ (y / 4) :=
                Nat.mul_le_mul_right _ (pow_le_mul_pow_mul_pow_div (by norm_num) hs y)
            _ = (4 * s) ^ s * 2 ^ (y / 4 + y / 4) := by rw [pow_add]; ring
            _ ≤ (4 * s) ^ s * 2 ^ ((y - 1) / 2 + 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))
            _ = 2 * (4 * s) ^ s * 2 ^ ((y - 1) / 2) := by rw [pow_succ]; ring
        · omega
        · simp
        · simp
    _ = ((2 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * (8 * 2⁻¹ ^ c') := by
        rw [ENNReal.tsum_mul_left, sum_le_div_inv]
    _ = _ := by push_cast; ring

private theorem inv_ge_zero_pow_of_sum_fin (s c' : ℕ) :
    ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) ≤
      8 ^ s * 2⁻¹ ^ (2 * c') := by
  calc _ ≤ ∑' e : Fin s → ℤ, 2⁻¹ ^ (2 * c') * ∏ i, (2⁻¹ : ℝ≥0∞) ^ ((e i).natAbs / 2) := by
        refine ENNReal.tsum_le_tsum fun e => ?_
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
        refine pow_le_pow_right_of_le_one' (by norm_num) ?_
        have h : (∑ i, (e i).natAbs / 2) * 2 ≤ ∑ i, (e i).natAbs := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
        omega
    _ = 2⁻¹ ^ (2 * c') * (∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) ^ s := by
        rw [ENNReal.tsum_mul_left, ← prod_eq_prod_sum_of_sum_fin (fun n : ℤ => (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) s]
    _ ≤ 2⁻¹ ^ (2 * c') * 8 ^ s := by gcongr; exact sum_inv_ge_zero
    _ = _ := mul_comm _ _

private theorem sum_pow_mul_sum_mul_lt_fin {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hp : 2 * 2 ^ l ≤ p)
    (hx1 : x < 1) (h6 : x ^ p ^ 2 ^ l = 2⁻¹) (g c' : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (y : ℕ) (_ : 4 * c' < y),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | AbsWeightOneEq p l y w b ∧ ¬ AbsWeightOneEq p l (y - 1) w b}.ncard *
          (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤
      ((112 * s * (208 * g * s ^ 3) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' *
        (((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s *
          (sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)) := by
  set Z' := sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹
  let D : ℕ → ℕ → Set (Fin s × Fin (2 ^ l) →₀ ℕ) := fun t w =>
    {b | Finsupp.weight (NSEq.addOneMul p) b ≤ w ∧ ¬ AbsWeightOneEq p l t w b}
  let α : ℕ → ℝ≥0∞ := fun y =>
    ((if 4 * c' < y then (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s else 0 : ℕ) : ℝ≥0∞)
  have hw : ∀ w, ((∑ᶠ (y : ℕ) (_ : 4 * c' < y),
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | AbsWeightOneEq p l y w b ∧ ¬ AbsWeightOneEq p l (y - 1) w b}.ncard *
        (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤
      ∑' y, α y * sumIndicatorOne (D (y - 1) w) := by
    intro w
    refine (sum_ge_zero_le _).trans (ENNReal.tsum_le_tsum fun y => ?_)
    rw [finsum_eq_if]
    simp only [α]
    split_ifs with hy
    · rw [Nat.cast_mul, mul_comm]
      refine mul_le_mul_right
        ((ncard_ge_zero_le _).trans (sumIndicator_le_sumIndicator fun b hb => show _ ∧ _ from ⟨hb.1.2.1, hb.2⟩)) _
    · simp
  calc _ ≤ ∑' w, x ^ w * ∑' y, α y * sumIndicatorOne (D (y - 1) w) :=
        ENNReal.tsum_le_tsum fun w => mul_le_mul_right (hw w) _
    _ = ∑' y, α y * ∑' w, x ^ w * sumIndicatorOne (D (y - 1) w) := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun y => tsum_congr fun w => mul_left_comm _ _ _
    _ ≤ ∑' y, α y * (((7 * s : ℕ) : ℝ≥0∞) * Z' * 2⁻¹ ^ ((y - 1) / 2)) :=
        ENNReal.tsum_le_tsum fun y => mul_le_mul_right
          (sum_pow_mul_sumIndicator_fin_pow_imp p hs hp hx1 h6 (y - 1)) _
    _ = (((7 * s : ℕ) : ℝ≥0∞) * Z' * ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s *
          ((52 * g * s ^ 2 : ℕ) : ℝ≥0∞) ^ s) *
          ∑' y, (if 4 * c' < y then ((y ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ ((y - 1) / 2) else 0) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        simp only [α]
        split_ifs
        · push_cast
          simp only [mul_pow]
          ring
        · simp
    _ ≤ (((7 * s : ℕ) : ℝ≥0∞) * Z' * ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s *
          ((52 * g * s ^ 2 : ℕ) : ℝ≥0∞) ^ s) * (((16 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c') :=
        mul_le_mul_right (sum_mul_lt_pow hs c') _
    _ = _ := by
        rw [show 208 * g * s ^ 3 = 52 * g * s ^ 2 * (4 * s) by ring]
        push_cast
        simp only [mul_pow]
        ring

private theorem sum_pow_mul_sum {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s)
    (h6 : x ^ p ^ 2 ^ l = 2⁻¹) (g c' : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (NSEq.addOneMul p) b ≤ w ∧
          (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (NSEq.oneEqPowOne p i₀)
              b}.ncard *
          (52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤
      ((4 * s * 8 ^ s * (208 * g * s ^ 3) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' *
        (((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s *
          (sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)) := by
  set K : ℝ≥0∞ := (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞)
  have hq : ∀ (e : Fin s → ℤ) (i₀ : Fin s), sumPowWeight p (m := 2 ^ l) x
      (fun b => (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (NSEq.oneEqPowOne
          p i₀) b) ≤
        4 * sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True) *
          2⁻¹ ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) := by
    intro e i₀
    have h := le_mul_inv_pow (pow_div_mul_sumPow p s l h6 i₀ (4 * c' + ∑ i, (e i).natAbs))
    rwa [← add_assoc] at h
  have hc : ((4 * c') ^ s : ℕ) * (2⁻¹ : ℝ≥0∞) ^ (2 * c') ≤ ((4 * s) ^ s : ℕ) * 2⁻¹ ^ c' := by
    refine ge_zero_mul_inv_pow_le_mul ?_
    have h := pow_le_mul_pow_mul_pow_div (a := 1) (by norm_num) hs c'
    rw [one_mul, Nat.div_one] at h
    calc (4 * c') ^ s * 2 ^ c' = 4 ^ s * c' ^ s * 2 ^ c' := by rw [mul_pow]
      _ ≤ 4 ^ s * (s ^ s * 2 ^ c') * 2 ^ c' := by gcongr
      _ = (4 * s) ^ s * 2 ^ (2 * c') := by rw [mul_pow, two_mul, pow_add]; ring
  calc _ ≤ ∑' w, x ^ w * ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, K *
          sumIndicatorOne {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (NSEq.addOneMul p) b ≤ w ∧
            (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (NSEq.oneEqPowOne p
                i₀) b} := by
        refine ENNReal.tsum_le_tsum fun w => mul_le_mul_right ?_ _
        refine (sum_ge_zero_le _).trans (ENNReal.tsum_le_tsum fun e => ?_)
        rw [finsum_eq_sum_of_fintype, Nat.cast_sum]
        refine Finset.sum_le_sum fun i₀ _ => ?_
        rw [Nat.cast_mul, mul_comm]
        exact mul_le_mul_right (ncard_ge_zero_le _) _
    _ = ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, K * (sumPowWeight p (m := 2 ^ l) x (fun b =>
          (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (NSEq.oneEqPowOne p i₀)
              b) *
            (1 - x)⁻¹) := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun e => ?_
        simp only [Finset.mul_sum]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun i₀ _ => ?_
        rw [← sum_pow_mul_sumIndicator, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun w => mul_left_comm _ _ _
    _ ≤ _ := ?_
  generalize sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True) = Z at hq ⊢
  push_cast at hc
  calc _ ≤ ∑' e : Fin s → ℤ, ∑ x2 : Fin s, K *
          (4 * Z * 2⁻¹ ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) * (1 - x)⁻¹) :=
        ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i₀ _ =>
          mul_le_mul_right (mul_le_mul_left (hq e i₀) _) _
    _ = (s * K * 4 * (Z * (1 - x)⁻¹)) *
          ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun e => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (s * K * 4 * (Z * (1 - x)⁻¹)) * (8 ^ s * 2⁻¹ ^ (2 * c')) :=
        mul_le_mul_right (inv_ge_zero_pow_of_sum_fin s c') _
    _ = (4 * s * 8 ^ s * ((52 : ℝ≥0∞) * g * s ^ 2) ^ s * ((p : ℝ≥0∞) ^ 2 ^ l) ^ s *
          (Z * (1 - x)⁻¹)) * ((4 * (c' : ℝ≥0∞)) ^ s * 2⁻¹ ^ (2 * c')) := by
        simp only [K]
        push_cast
        simp only [mul_pow]
        ring
    _ ≤ (4 * s * 8 ^ s * ((52 : ℝ≥0∞) * g * s ^ 2) ^ s * ((p : ℝ≥0∞) ^ 2 ^ l) ^ s *
          (Z * (1 - x)⁻¹)) * ((4 * (s : ℝ≥0∞)) ^ s * 2⁻¹ ^ c') := mul_le_mul_right hc _
    _ = _ := by
        rw [show 208 * g * s ^ 3 = 52 * g * s ^ 2 * (4 * s) by ring]
        push_cast
        simp only [mul_pow]
        ring

theorem aux162 (s g n₀ l c' : ℕ) (hs : 0 < s) (hg : 0 < g) (hn₀ : 0 < n₀)
    (hp : 2 * 2 ^ l ≤ p) (hc' : 100 * n₀ * (2000 * g * s ^ 3) ^ s < 2 ^ c') :
    let m := 2 ^ l
    let c := 4 * c'
    ∃ w₀ : ℕ, n₀ * ((∑ᶠ (y : ℕ) (_ : c < y),
        {b : Fin s × Fin m →₀ ℕ | AbsWeightOneEq p l y w₀ b ∧ ¬ AbsWeightOneEq p l (y - 1) w₀ b}.ncard *
          (52 * g * s ^ 2 * y * p ^ m) ^ s) +
        ∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin m →₀ ℕ | Finsupp.weight
            (NSEq.addOneMul p) b ≤ w₀ ∧
          (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (NSEq.oneEqPowOne p i₀) b}.ncard
              *
            (52 * g * s ^ 2 * c * p ^ m) ^ s) <
      {b : Fin s × Fin m →₀ ℕ | AbsWeightOneEq p l c w₀ b}.ncard * (p ^ m + 1) ^ s := by
  intro m c
  obtain ⟨x, -, hx1, h6⟩ :=
    zero_lt_and_lt (N := p ^ 2 ^ l) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  obtain ⟨x2, x3⟩ := sumPow_eq_gt_true p (s := s) (m := 2 ^ l) hx1
  obtain ⟨hK, h8⟩ := mul_add_mul_pow hs hg hn₀ hc'
  have h9 : sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ 0 :=
    mul_ne_zero x2 (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top))
  have h10 : sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top x3 (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx1).ne')
  have hp0 : ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  refine lt5 (x := x) (Q := ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s *
      (sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹))
    (a := ((n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c')
    (b := 2⁻¹) _ _ (mul_ne_zero hp0 h9)
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) h10) ?_ ?_ ?_
  · refine (sum_pow_mul_add (sum_pow_mul_sum_mul_lt_fin p hs hp hx1 h6 g c')
      (sum_pow_mul_sum p hs h6 g c')).trans (le_of_eq ?_)
    generalize sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ = Z'
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (pow_ge_zero_mul _
      (fun w => (imp_abs_weight_le_finite p s _ w).subset fun b hb => hb.2.1) _ _
      (inv_mul_sumPow_eq p hs hp hx1 h6 h10 h8))
    generalize sumPowWeight p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ = Z'
    push_cast
    ring
  · by_contra h
    rw [not_lt] at h
    have h1 : ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 ≤
        ((n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' := by
      rwa [Nat.cast_one, one_mul, pow_one]
    have h' := mul_pow_le_mul2 h1
    omega

end ExplicitBounds2.FactPrimeFieldCharPZero
