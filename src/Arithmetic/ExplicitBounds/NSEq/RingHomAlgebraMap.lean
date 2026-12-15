import Arithmetic.ExplicitBounds.NSEq.MvPolynomialFinAbbrev

section

noncomputable section

namespace ExplicitBounds2.NSEq.FiniteDimensionalFinImpLe
open ExplicitBounds2.NSEq MvPolynomial

section House

variable {X s : ℕ}

private theorem le_mul8 (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : (2 : ℝ) ≤ X * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

theorem ringHom_zero_integralClosure (hX : 2 ≤ X) (b : ℕ) : RingHomOneLe X b (0 : integralClosureMvPolynomialAlgebraicClosure s) := by
  intro χ r hr _
  rw [map_zero, norm_zero]
  exact pow_nonneg (by linarith [le_mul8 hX hr]) b

theorem ringHom_one_integralClosure (hX : 2 ≤ X) (b : ℕ) : RingHomOneLe X b (1 : integralClosureMvPolynomialAlgebraicClosure s) := by
  intro χ r hr _
  rw [map_one, norm_one]
  exact one_le_pow₀ (by linarith [le_mul8 hX hr])

theorem ringHom_integralClosure2 (hX : 2 ≤ X) (n : ℕ) : RingHomOneLe X n (n : integralClosureMvPolynomialAlgebraicClosure s) := by
  intro χ r hr _
  rw [map_natCast, Complex.norm_natCast]
  calc (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
    _ ≤ (X * r) ^ n := pow_le_pow_left₀ (by norm_num) (le_mul8 hX hr) n

theorem ringHom_integralClosure {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : RingHomOneLe X b (c : integralClosureMvPolynomialAlgebraicClosure s) := by
  intro χ r hr _
  rw [map_intCast, Complex.norm_intCast]
  have hc' : |(c : ℝ)| ≤ (X : ℝ) ^ b := by
    have h8 : ((c.natAbs : ℕ) : ℝ) ≤ ((X ^ b : ℕ) : ℝ) := by exact_mod_cast hc
    simpa [Nat.cast_natAbs, Int.cast_abs] using h8
  exact hc'.trans <|
    pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) b

variable (hH : LeImpRingHomImpLe) (hX : 2 ≤ X)
include hH hX

theorem ringHom {a b : ℕ} {y : integralClosureMvPolynomialAlgebraicClosure s} (h : RingHomOneLe X a y) (hab : a ≤ b) : RingHomOneLe X b y :=
  (hH s X a b y y hX).1 h hab

theorem sub10 {b : ℕ} {y : integralClosureMvPolynomialAlgebraicClosure s} (h : RingHomOneLe X b y) : RingHomOneLe X b (-y) :=
  (hH s X b b y y hX).2.1 h

theorem ringHom_max_add_one {a b : ℕ} {y y' : integralClosureMvPolynomialAlgebraicClosure s} (h : RingHomOneLe X a y) (h' : RingHomOneLe X b y') :
    RingHomOneLe X (max a b + 1) (y + y') :=
  (hH s X a b y y' hX).2.2.1 h h'

theorem ringHom_add_mul {a b : ℕ} {y y' : integralClosureMvPolynomialAlgebraicClosure s} (h : RingHomOneLe X a y) (h' : RingHomOneLe X b y') :
    RingHomOneLe X (a + b) (y * y') :=
  (hH s X a b y y' hX).2.2.2.1 h h'

theorem ringHom_algebraMap2 {b : ℕ} {P : mvPolynomialFinAbbrev s} (h : Pred11 X b P) : RingHomOneLe X b (algebraMapMvPolynomialDef P) :=
  (hH s X 0 b 0 0 hX).2.2.2.2.1 P h

theorem ringHom_mul_pow {b : ℕ} {y : integralClosureMvPolynomialAlgebraicClosure s} (h : RingHomOneLe X b y) (k : ℕ) : RingHomOneLe X (k * b) (y ^ k) := by
  induction k with
  | zero => simpa using ringHom_one_integralClosure (s := s) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ringHom_add_mul hH hX ih h

theorem ringHom_card_mul_add {ι : Type*} (t : Finset ι) (g : ι → integralClosureMvPolynomialAlgebraicClosure s) {a : ℕ}
    (h : ∀ i ∈ t, RingHomOneLe X a (g i)) : RingHomOneLe X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using ringHom_zero_integralClosure (s := s) hX 0
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    refine ringHom hH hX (ringHom_max_add_one hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) ?_
    rw [Nat.succ_mul]
    omega

end House

section Fraction

variable {X s : ℕ} {K : intermediateFieldFractionRingAbbrev s}

theorem existsMem3 (hX : 2 ≤ X) {b : ℕ} (y : integralClosureMvPolynomialAlgebraicClosure s) (hy : (y : algebraicClosureFractionRingAbbrev s) ∈ K)
    (h : RingHomOneLe X b y) :
    ExistsMemAnd X b (⟨y, hy⟩ : K) :=
  ⟨y, 1, hy, by simp, h, ringHom_one_integralClosure hX b, one_ne_zero, by simp⟩

theorem existsMem_zero (hX : 2 ≤ X) (b : ℕ) : ExistsMemAnd X b (0 : K) :=
  ⟨0, 1, by simp, by simp, ringHom_zero_integralClosure hX b, ringHom_one_integralClosure hX b, one_ne_zero, by simp⟩

theorem existsMem_one (hX : 2 ≤ X) (b : ℕ) : ExistsMemAnd X b (1 : K) :=
  ⟨1, 1, by simp, by simp, ringHom_one_integralClosure hX b, ringHom_one_integralClosure hX b, one_ne_zero, by simp⟩

theorem existsMem4 (hX : 2 ≤ X) {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : ExistsMemAnd X b (c : K) :=
  ⟨c, 1, by simp, by simp, ringHom_integralClosure c hc, ringHom_one_integralClosure hX b, one_ne_zero, by simp⟩

variable (hH : LeImpRingHomImpLe) (hX : 2 ≤ X)
include hH hX

theorem existsMem5 {a b : ℕ} {f : K} (h : ExistsMemAnd X a f) (hab : a ≤ b) : ExistsMemAnd X b f :=
  let ⟨y, z, hy, hz, x2, x3, h6, he⟩ := h
  ⟨y, z, hy, hz, ringHom hH hX x2 hab, ringHom hH hX x3 hab, h6, he⟩

theorem sub11 {b : ℕ} {f : K} (h : ExistsMemAnd X b f) : ExistsMemAnd X b (-f) := by
  obtain ⟨y, z, hy, hz, x2, x3, h6, he⟩ := h
  refine ⟨-y, z, by simpa using K.neg_mem hy, hz, sub10 hH hX x2, x3, h6, ?_⟩
  push_cast
  linear_combination -he

theorem existsMem_add_mul {a c : ℕ} {f g : K} (h : ExistsMemAnd X a f) (h' : ExistsMemAnd X c g) :
    ExistsMemAnd X (a + c) (f * g) := by
  obtain ⟨y, z, hy, hz, x2, x3, h6, he⟩ := h
  obtain ⟨y', z', hy', hz', x4, x5, x6, x7⟩ := h'
  refine ⟨y * y', z * z', by simpa using K.mul_mem hy hy', by simpa using K.mul_mem hz hz',
    ringHom_add_mul hH hX x2 x4, ringHom_add_mul hH hX x3 x5, mul_ne_zero h6 x6, ?_⟩
  push_cast
  linear_combination ((g : algebraicClosureFractionRingAbbrev s) * z') * he + (y : algebraicClosureFractionRingAbbrev s) * x7

theorem existsMem_add_one_add {a c : ℕ} {f g : K} (h : ExistsMemAnd X a f) (h' : ExistsMemAnd X c g) :
    ExistsMemAnd X (a + c + 1) (f + g) := by
  obtain ⟨y, z, hy, hz, x2, x3, h6, he⟩ := h
  obtain ⟨y', z', hy', hz', x4, x5, x6, x7⟩ := h'
  have hnum := ringHom_max_add_one hH hX (ringHom_add_mul hH hX x2 x5) (ringHom_add_mul hH hX x3 x4)
  rw [max_self] at hnum
  refine ⟨y * z' + z * y', z * z', by simpa using K.add_mem (K.mul_mem hy hz') (K.mul_mem hz hy'),
    by simpa using K.mul_mem hz hz', hnum, ringHom hH hX (ringHom_add_mul hH hX x3 x5) (by omega),
    mul_ne_zero h6 x6, ?_⟩
  push_cast
  linear_combination (z' : algebraicClosureFractionRingAbbrev s) * he + (z : algebraicClosureFractionRingAbbrev s) * x7

omit hH in
theorem existsMem_inv {b : ℕ} {f : K} (h : ExistsMemAnd X b f) : ExistsMemAnd X b f⁻¹ := by
  obtain rfl | hf := eq_or_ne f 0
  · simpa using existsMem_zero hX b
  obtain ⟨y, z, hy, hz, x2, x3, h6, he⟩ := h
  have hf' : (f : algebraicClosureFractionRingAbbrev s) ≠ 0 := by simpa using hf
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp [hf, h6] at he
  refine ⟨z, y, hz, hy, x3, x2, hy0, ?_⟩
  rw [← he, IntermediateField.coe_inv, inv_mul_cancel_left₀ hf']

theorem existsMem_card_mul_add {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, ExistsMemAnd X a (g i)) :
    ExistsMemAnd X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using existsMem_zero (K := K) hX 0
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    exact existsMem5 hH hX (existsMem_add_one_add hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) (le_of_eq (by ring))

theorem existsMem_card_mul_prod {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, ExistsMemAnd X a (g i)) :
    ExistsMemAnd X (t.card * a) (∏ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using existsMem_one (K := K) hX 0
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.succ_mul, add_comm]
    exact existsMem_add_mul hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem existsMem_mul_pow {a : ℕ} {f : K} (h : ExistsMemAnd X a f) (k : ℕ) : ExistsMemAnd X (k * a) (f ^ k) := by
  induction k with
  | zero => simpa using existsMem_one (K := K) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact existsMem_add_mul hH hX ih h

theorem existsMem_smul {a : ℕ} {f : K} (h : ExistsMemAnd X a f) (u : ℤˣ) : ExistsMemAnd X a (u • f) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa using sub11 hH hX h

end Fraction

end ExplicitBounds2.NSEq.FiniteDimensionalFinImpLe
