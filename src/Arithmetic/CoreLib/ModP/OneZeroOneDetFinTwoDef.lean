module

public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open Matrix
section
variable {A : Type} [CommRing A]
def oneZeroOne (α : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, 0; α, 1], by simp [det_fin_two]⟩
def oneZeroOneDet_fin_twoDef (β : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, β; 0, 1], by simp [det_fin_two]⟩
def invZeroDet_fin_two (t : Aˣ) : SpecialLinearGroup (Fin 2) A := ⟨!![(t⁻¹ : Aˣ), 0; 0, t], by simp [det_fin_two]⟩

private theorem zero_mul_one_sub (g : SpecialLinearGroup (Fin 2) A) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rwa [det_fin_two] at h

private theorem eq119 {g k : SpecialLinearGroup (Fin 2) A} (h17 : g 0 0 = k 0 0) (h18 : g 0 1 = k 0 1)
    (h19 : g 1 0 = k 1 0) (h20 : g 1 1 = k 1 1) : g = k := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private theorem mul_eq_zero_mul_zero_add_one (g k : SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (g * k) i j = g i 0 * k 0 j + g i 1 * k 1 j := by
  change (g.1 * k.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] private theorem oneZero_zero_eq_one (α : A) : oneZeroOne α 0 0 = 1 := rfl
@[simp] private theorem oneZero_zero_one_eq (α : A) : oneZeroOne α 0 1 = 0 := rfl
@[simp] private theorem oneZero_one_zero_eq2 (α : A) : oneZeroOne α 1 0 = α := rfl
@[simp] private theorem oneZero_one_eq_one2 (α : A) : oneZeroOne α 1 1 = 1 := rfl
@[simp] private theorem oneZero_zero_eq_one2 (β : A) : oneZeroOneDet_fin_twoDef β 0 0 = 1 := rfl
@[simp] private theorem oneZero_zero_one_eq2 (β : A) : oneZeroOneDet_fin_twoDef β 0 1 = β := rfl
@[simp] private theorem oneZero_one_zero_eq (β : A) : oneZeroOneDet_fin_twoDef β 1 0 = 0 := rfl
@[simp] private theorem oneZero_one_eq_one (β : A) : oneZeroOneDet_fin_twoDef β 1 1 = 1 := rfl
@[simp] private theorem invZero_zero_eq_inv (t : Aˣ) : invZeroDet_fin_two t 0 0 = (t⁻¹ : Aˣ) := rfl
@[simp] private theorem invZero_zero_one_eq (t : Aˣ) : invZeroDet_fin_two t 0 1 = 0 := rfl
@[simp] private theorem invZero_one_zero_eq (t : Aˣ) : invZeroDet_fin_two t 1 0 = 0 := rfl
@[simp] private theorem invZero_one_eq (t : Aˣ) : invZeroDet_fin_two t 1 1 = t := rfl

private theorem eq_oneZero_zero_sub (g : SpecialLinearGroup (Fin 2) A) (c' : A) (hc : g 1 0 * c' = 1) :
    g = oneZeroOneDet_fin_twoDef ((g 0 0 - 1) * c') * oneZeroOne (g 1 0) * oneZeroOneDet_fin_twoDef ((g 1 1 - 1) * c') := by
  have hd := zero_mul_one_sub g
  apply eq119 <;> simp only [mul_eq_zero_mul_zero_add_one, oneZero_zero_eq_one, oneZero_zero_one_eq, oneZero_one_zero_eq2, oneZero_one_eq_one2, oneZero_zero_eq_one2, oneZero_zero_one_eq2,
    oneZero_one_zero_eq, oneZero_one_eq_one]
  · linear_combination (1 - g 0 0) * hc
  · linear_combination (-c') * hd - (g 0 1 + (g 0 0 - 1) * (g 1 1 - 1) * c') * hc
  · ring
  · linear_combination (1 - g 1 1) * hc

theorem closure_range_oneZero_eq [IsLocalRing A] :
    Subgroup.closure (Set.range (oneZeroOne (A := A)) ∪ Set.range oneZeroOneDet_fin_twoDef) = ⊤ := by
  set H := Subgroup.closure (Set.range (oneZeroOne (A := A)) ∪ Set.range oneZeroOneDet_fin_twoDef)
  have hl : ∀ α : A, oneZeroOne α ∈ H := fun α => Subgroup.subset_closure (Or.inl ⟨α, rfl⟩)
  have hu : ∀ β : A, oneZeroOneDet_fin_twoDef β ∈ H := fun β => Subgroup.subset_closure (Or.inr ⟨β, rfl⟩)
  have hunit : ∀ g : SpecialLinearGroup (Fin 2) A, IsUnit (g 1 0) → g ∈ H := by
    intro g hg
    obtain ⟨c', hc⟩ := hg.exists_right_inv
    rw [eq_oneZero_zero_sub g c' hc]
    exact H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)
  rw [eq_top_iff]
  intro g _
  have hsum : IsUnit (g 0 0 * g 1 1 + g 1 0 * -g 0 1) := by
    rw [show g 0 0 * g 1 1 + g 1 0 * -g 0 1 = 1 by linear_combination zero_mul_one_sub g]
    exact isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with ha | hc
  · obtain ⟨a', ha'⟩ := (isUnit_of_mul_isUnit_left ha).exists_right_inv
    have hmem : oneZeroOne ((1 - g 1 0) * a') * g ∈ H := by
      apply hunit
      rw [show (oneZeroOne ((1 - g 1 0) * a') * g) 1 0 = 1 by
        rw [mul_eq_zero_mul_zero_add_one, oneZero_one_zero_eq2, oneZero_one_eq_one2]
        linear_combination (1 - g 1 0) * ha']
      exact isUnit_one
    exact (H.mul_mem_cancel_left (hl _)).1 hmem
  · exact hunit g (isUnit_of_mul_isUnit_left hc)

theorem eq_invZero_mul_oneZero (g : SpecialLinearGroup (Fin 2) A) (h : g 1 0 = 0) :
    ∃ (t : Aˣ) (β : A), g = invZeroDet_fin_two t * oneZeroOneDet_fin_twoDef β := by
  have hd : g 0 0 * g 1 1 = 1 := by linear_combination zero_mul_one_sub g + g 0 1 * h
  refine ⟨⟨g 1 1, g 0 0, by rw [mul_comm, hd], hd⟩, g 0 1 * g 1 1, ?_⟩
  apply eq119 <;> simp only [mul_eq_zero_mul_zero_add_one, invZero_zero_eq_inv, invZero_zero_one_eq, invZero_one_zero_eq, invZero_one_eq, oneZero_zero_eq_one2, oneZero_zero_one_eq2,
    oneZero_one_zero_eq, oneZero_one_eq_one, Units.inv_mk]
  · ring
  · linear_combination (-g 0 1) * hd
  · rw [h]; ring
  · ring
end
def mul7 {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := u t * v (-t⁻¹) * u t

section
variable {F : Type} [Field F]

private theorem mul_oneZero_eq_oneZero_zero_eq_zero {t : F} (ht : t ≠ 0) :
    mul7 (oneZeroOne (A := F)) oneZeroOneDet_fin_twoDef t 0 0 = 0 ∧ mul7 (oneZeroOne (A := F)) oneZeroOneDet_fin_twoDef t 0 1 = -t⁻¹ ∧
      mul7 (oneZeroOne (A := F)) oneZeroOneDet_fin_twoDef t 1 0 = t ∧ mul7 (oneZeroOne (A := F)) oneZeroOneDet_fin_twoDef t 1 1 = 0 := by
  simp only [mul7, mul_eq_zero_mul_zero_add_one, oneZero_zero_eq_one, oneZero_zero_one_eq, oneZero_one_zero_eq2, oneZero_one_eq_one2, oneZero_zero_eq_one2, oneZero_zero_one_eq2,
    oneZero_one_zero_eq, oneZero_one_eq_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem mul_eq_mul_eq (t : Fˣ) :
    mul7 (oneZeroOne (A := F)) oneZeroOneDet_fin_twoDef t * (mul7 (oneZeroOne (A := F)) oneZeroOneDet_fin_twoDef 1)⁻¹ = invZeroDet_fin_two t := by
  obtain ⟨h17, h18, t10, t11⟩ := mul_oneZero_eq_oneZero_zero_eq_zero t.ne_zero
  obtain ⟨h6, h8, h9, h10⟩ := mul_oneZero_eq_oneZero_zero_eq_zero (one_ne_zero (α := F))
  rw [mul_inv_eq_iff_eq_mul]
  apply eq119 <;> simp [mul_eq_zero_mul_zero_add_one, h17, h18, t10, t11, h6, h8, h9, h10]

private theorem mul_oneZero_eq_oneZero (a : F) :
    mul7 (oneZeroOne (A := F)) oneZeroOneDet_fin_twoDef 1 * oneZeroOneDet_fin_twoDef (-a) = oneZeroOne a * mul7 (oneZeroOne (A := F)) oneZeroOneDet_fin_twoDef 1 := by
  obtain ⟨h6, h8, h9, h10⟩ := mul_oneZero_eq_oneZero_zero_eq_zero (one_ne_zero (α := F))
  apply eq119 <;> simp [mul_eq_zero_mul_zero_add_one, h6, h8, h9, h10]
end

private structure AddEqMul {F G : Type} [Field F] [Group G] (u v : F → G) : Prop where
  addEqMul3 : ∀ a b, u (a + b) = u a * u b
  addEqMul2 : ∀ a b, v (a + b) = v a * v b
  neZeroMul : ∀ t ≠ 0, ∀ a, mul7 u v t * u a = v (-a / t ^ 2) * mul7 u v t
  neZeroMulEqSub : ∀ t ≠ 0, ∀ b, mul7 u v t * v b = u (-(t ^ 2 * b)) * mul7 u v t
  neZeroNe : ∀ s ≠ 0, ∀ t ≠ 0, mul7 u v s * (mul7 u v 1)⁻¹ * (mul7 u v t * (mul7 u v 1)⁻¹) =
    mul7 u v (s * t) * (mul7 u v 1)⁻¹

private def fn84 {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := mul7 u v t * (mul7 u v 1)⁻¹

private def oneZeroEq {F G : Type} [Field F] [Group G] (u v : F → G) (g : SpecialLinearGroup (Fin 2) F) : G :=
  open Classical in
  if g 1 0 = 0 then fn84 u v (g 1 1) * v (g 0 1 * g 1 1)
  else v (g 0 0 / g 1 0) * mul7 u v (g 1 0) * v (g 1 1 / g 1 0)

namespace AddEqMul
variable {F G : Type} [Field F] [Group G] {u v : F → G}

private theorem zero_eq6 (R : AddEqMul u v) : u 0 = 1 := by
  have h := R.addEqMul3 0 0
  rwa [add_zero, left_eq_mul] at h

private theorem zero_eq_one2 (R : AddEqMul u v) : v 0 = 1 := by
  have h := R.addEqMul2 0 0
  rwa [add_zero, left_eq_mul] at h

private theorem sub_eq_inv (R : AddEqMul u v) (a : F) : u (-a) = (u a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.addEqMul3, neg_add_cancel, R.zero_eq6]

private theorem sub_eq_inv2 (R : AddEqMul u v) (a : F) : v (-a) = (v a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.addEqMul2, neg_add_cancel, R.zero_eq_one2]

private theorem mul_sub_eq_mul (R : AddEqMul u v) (t : F) : mul7 u v (-t) = (mul7 u v t)⁻¹ := by
  simp only [mul7, inv_neg, R.sub_eq_inv, R.sub_eq_inv2, _root_.mul_inv_rev, mul_assoc]

private theorem mul_eq_sub_inv (R : AddEqMul u v) {t : F} (ht : t ≠ 0) : mul7 u v t = v (-t⁻¹) * u t * v (-t⁻¹) := by
  have h := R.neZeroMul t ht t
  rw [show -t / t ^ 2 = -t⁻¹ by field_simp, mul_inv_eq_iff_eq_mul.symm] at h
  calc mul7 u v t = mul7 u v t * u t * (u t)⁻¹ := by group
    _ = v (-t⁻¹) * mul7 u v t * (u t)⁻¹ := by rw [← h];  group
    _ = v (-t⁻¹) * u t * v (-t⁻¹) := by rw [mul7]; group

private theorem eq_mul6 (R : AddEqMul u v) {t : F} (ht : t ≠ 0) : u t = v t⁻¹ * mul7 u v t * v t⁻¹ := by
  rw [R.mul_eq_sub_inv ht, R.sub_eq_inv2]
  group

private theorem mul_one_mul_eq2 (R : AddEqMul u v) (a : F) : mul7 u v 1 * u a = v (-a) * mul7 u v 1 := by
  simpa using R.neZeroMul 1 one_ne_zero a

private theorem mul_one_mul_eq_sub_mul_one (R : AddEqMul u v) (b : F) : mul7 u v 1 * v b = u (-b) * mul7 u v 1 := by
  simpa using R.neZeroMulEqSub 1 one_ne_zero b

private theorem mul_eq_mul_pow3 (R : AddEqMul u v) {t : F} (ht : t ≠ 0) (β : F) :
    v β * fn84 u v t = fn84 u v t * v (β * t ^ 2) := by
  have h₁ := R.neZeroMul t ht (-(β * t ^ 2))
  have h₂ := R.mul_one_mul_eq2 (-(β * t ^ 2))
  rw [show - -(β * t ^ 2) / t ^ 2 = β by field_simp] at h₁
  rw [neg_neg] at h₂
  calc v β * fn84 u v t = mul7 u v t * u (-(β * t ^ 2)) * (mul7 u v 1)⁻¹ := by rw [h₁, fn84, mul_assoc]
    _ = fn84 u v t * (mul7 u v 1 * u (-(β * t ^ 2))) * (mul7 u v 1)⁻¹ := by rw [fn84]; group
    _ = fn84 u v t * v (β * t ^ 2) := by rw [h₂]; group

private theorem mul_one_mul_eq_mul_inv (R : AddEqMul u v) {t : F} (ht : t ≠ 0) :
    mul7 u v 1 * fn84 u v t = mul7 u v t⁻¹ := by
  have hu := R.mul_one_mul_eq2 t
  have fn94 := R.mul_one_mul_eq_sub_mul_one (-t⁻¹)
  rw [neg_neg] at fn94
  rw [R.mul_eq_sub_inv (inv_ne_zero ht), inv_inv, fn84, ← mul_assoc, mul_inv_eq_iff_eq_mul]
  calc mul7 u v 1 * mul7 u v t = mul7 u v 1 * u t * v (-t⁻¹) * u t := by simp only [mul7, mul_assoc]
    _ = v (-t) * (mul7 u v 1 * v (-t⁻¹)) * u t := by rw [hu]; group
    _ = v (-t) * u t⁻¹ * (mul7 u v 1 * u t) := by rw [fn94]; group
    _ = v (-t) * u t⁻¹ * v (-t) * mul7 u v 1 := by rw [hu]; group

private theorem mul_eq_mul_inv (R : AddEqMul u v) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    mul7 u v s * fn84 u v t = mul7 u v (s * t⁻¹) := by
  have h := R.neZeroNe s hs t⁻¹ (inv_ne_zero ht)
  calc mul7 u v s * fn84 u v t = mul7 u v s * (mul7 u v 1)⁻¹ * (mul7 u v 1 * fn84 u v t) := by group
    _ = mul7 u v s * (mul7 u v 1)⁻¹ * (mul7 u v t⁻¹ * (mul7 u v 1)⁻¹) * mul7 u v 1 := by
      rw [R.mul_one_mul_eq_mul_inv ht]; group
    _ = mul7 u v (s * t⁻¹) := by rw [h]; group

private theorem mul_one_mul_eq_sub_inv (R : AddEqMul u v) {t : F} (ht : t ≠ 0) :
    mul7 u v 1 * mul7 u v t = fn84 u v (-t⁻¹) := by
  have hneg : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have h17 : mul7 u v (-1) = (mul7 u v 1)⁻¹ := R.mul_sub_eq_mul 1
  have h18 := R.neZeroNe (-1) hneg (-1) hneg
  rw [h17, neg_mul_neg, one_mul, mul_inv_cancel] at h18
  have h19 := R.neZeroNe t⁻¹ (inv_ne_zero ht) (-1) hneg
  rw [h17, mul_neg_one] at h19
  calc mul7 u v 1 * mul7 u v t = mul7 u v 1 * fn84 u v t * mul7 u v 1 * 1 := by rw [fn84]; group
    _ = mul7 u v t⁻¹ * mul7 u v 1 *
        ((mul7 u v 1)⁻¹ * (mul7 u v 1)⁻¹ * ((mul7 u v 1)⁻¹ * (mul7 u v 1)⁻¹)) := by
      rw [R.mul_one_mul_eq_mul_inv ht, h18]
    _ = fn84 u v (-t⁻¹) := by rw [fn84, ← h19]; group

private theorem oneZero_eq_one_mul {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 = 0) :
    oneZeroEq u v g = fn84 u v (g 1 1) * v (g 0 1 * g 1 1) := ite_eq_left h

private theorem oneZero_eq_zero_div {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 ≠ 0) :
    oneZeroEq u v g = v (g 0 0 / g 1 0) * mul7 u v (g 1 0) * v (g 1 1 / g 1 0) := ite_eq_right h

private theorem oneZero_eq (b : F) : oneZeroEq u v (oneZeroOneDet_fin_twoDef b) = v b := by
  rw [oneZero_eq_one_mul (oneZero_one_zero_eq b)]
  simp [fn84]

private theorem oneZero_one_eq_one3 (R : AddEqMul u v) : oneZeroEq u v 1 = 1 := by
  have h : (1 : SpecialLinearGroup (Fin 2) F) = oneZeroOneDet_fin_twoDef 0 := by apply eq119 <;> simp
  rw [h, oneZero_eq, R.zero_eq_one2]

private theorem oneZero_mul_oneZero_one_eq_mul_one (R : AddEqMul u v) : oneZeroEq u v (mul7 oneZeroOne oneZeroOneDet_fin_twoDef 1) = mul7 u v 1 := by
  obtain ⟨h6, -, h9, h10⟩ := mul_oneZero_eq_oneZero_zero_eq_zero (one_ne_zero (α := F))
  rw [oneZero_eq_zero_div (by rw [h9]; exact one_ne_zero), h6, h9, h10]
  simp [R.zero_eq_one2]

private theorem oneZero_mul_eq_mul (R : AddEqMul u v) (β : F) (g : SpecialLinearGroup (Fin 2) F) :
    oneZeroEq u v (oneZeroOneDet_fin_twoDef β * g) = v β * oneZeroEq u v g := by
  have h11 : (oneZeroOneDet_fin_twoDef β * g) 0 0 = g 0 0 + β * g 1 0 := by simp [mul_eq_zero_mul_zero_add_one]
  have h14 : (oneZeroOneDet_fin_twoDef β * g) 0 1 = g 0 1 + β * g 1 1 := by simp [mul_eq_zero_mul_zero_add_one]
  have h15 : (oneZeroOneDet_fin_twoDef β * g) 1 0 = g 1 0 := by simp [mul_eq_zero_mul_zero_add_one]
  have h16 : (oneZeroOneDet_fin_twoDef β * g) 1 1 = g 1 1 := by simp [mul_eq_zero_mul_zero_add_one]
  by_cases hc : g 1 0 = 0
  · have hd : g 1 1 ≠ 0 := by
      intro hd
      simpa [hc, hd] using zero_mul_one_sub g
    rw [oneZero_eq_one_mul hc, oneZero_eq_one_mul (h15.trans hc), h14, h16, ← mul_assoc, R.mul_eq_mul_pow3 hd, mul_assoc,
      ← R.addEqMul2]
    congr 2
    ring
  · rw [oneZero_eq_zero_div hc, oneZero_eq_zero_div (h15 ▸ hc), h11, h15, h16, ← mul_assoc, ← mul_assoc, ← R.addEqMul2]
    congr 3
    field_simp
    ring

private theorem oneZero_mul_oneZero_one (R : AddEqMul u v) (g : SpecialLinearGroup (Fin 2) F) :
    oneZeroEq u v (mul7 oneZeroOne oneZeroOneDet_fin_twoDef 1 * g) = mul7 u v 1 * oneZeroEq u v g := by
  obtain ⟨h6, h8, h9, h10⟩ := mul_oneZero_eq_oneZero_zero_eq_zero (one_ne_zero (α := F))
  set W : SpecialLinearGroup (Fin 2) F := mul7 oneZeroOne oneZeroOneDet_fin_twoDef 1
  have h11 : (W * g) 0 0 = -g 1 0 := by simp [mul_eq_zero_mul_zero_add_one, h6, h8]
  have h14 : (W * g) 0 1 = -g 1 1 := by simp [mul_eq_zero_mul_zero_add_one, h6, h8]
  have h15 : (W * g) 1 0 = g 0 0 := by simp [mul_eq_zero_mul_zero_add_one, h9, h10]
  have h16 : (W * g) 1 1 = g 0 1 := by simp [mul_eq_zero_mul_zero_add_one, h9, h10]
  have x2 := zero_mul_one_sub g
  by_cases hc : g 1 0 = 0
  ·
    have h17 : g 0 0 * g 1 1 = 1 := by linear_combination x2 + g 0 1 * hc
    have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one h17
    have ha : g 0 0 = (g 1 1)⁻¹ := eq_inv_of_mul_eq_one_left h17
    rw [oneZero_eq_one_mul hc, oneZero_eq_zero_div (h15 ▸ left_ne_zero_of_mul_eq_one h17), h11, h15, h16, hc, neg_zero,
      zero_div, R.zero_eq_one2, one_mul, ← mul_assoc, R.mul_one_mul_eq_mul_inv hd, ha, div_inv_eq_mul]
  by_cases ha : g 0 0 = 0
  ·
    have hb : g 0 1 = -(g 1 0)⁻¹ := by
      field_simp
      linear_combination -x2 + g 1 1 * ha
    rw [oneZero_eq_zero_div hc, oneZero_eq_one_mul (h15.trans ha), h14, h16, ha, zero_div, R.zero_eq_one2, one_mul, ← mul_assoc,
      R.mul_one_mul_eq_sub_inv hc, hb, neg_mul_neg, div_eq_mul_inv]
  ·
    have hs : -(g 0 0 / g 1 0) ≠ 0 := neg_ne_zero.2 (div_ne_zero ha hc)
    have ht : -(g 1 0)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hc)
    have hleft : (-(g 0 0 / g 1 0))⁻¹ = -g 1 0 / g 0 0 := by field_simp
    have hmid : -(g 0 0 / g 1 0) * (-(g 1 0)⁻¹)⁻¹ = g 0 0 := by field_simp
    have hright : -g 1 0 / g 0 0 * (-(g 1 0)⁻¹) ^ 2 + g 1 1 / g 1 0 = g 0 1 / g 0 0 := by
      field_simp
      linear_combination x2
    rw [oneZero_eq_zero_div hc, oneZero_eq_zero_div (h15 ▸ ha), h11, h15, h16]
    symm
    calc mul7 u v 1 * (v (g 0 0 / g 1 0) * mul7 u v (g 1 0) * v (g 1 1 / g 1 0))
        = mul7 u v 1 * v (g 0 0 / g 1 0) * mul7 u v (g 1 0) * v (g 1 1 / g 1 0) := by group
      _ = u (-(g 0 0 / g 1 0)) * (mul7 u v 1 * mul7 u v (g 1 0)) * v (g 1 1 / g 1 0) := by
        rw [R.mul_one_mul_eq_sub_mul_one]; group
      _ = v (-g 1 0 / g 0 0) * mul7 u v (-(g 0 0 / g 1 0)) * (v (-g 1 0 / g 0 0) * fn84 u v (-(g 1 0)⁻¹)) *
          v (g 1 1 / g 1 0) := by
        rw [R.eq_mul6 hs, R.mul_one_mul_eq_sub_inv hc, hleft]; group
      _ = v (-g 1 0 / g 0 0) * (mul7 u v (-(g 0 0 / g 1 0)) * fn84 u v (-(g 1 0)⁻¹)) *
          (v (-g 1 0 / g 0 0 * (-(g 1 0)⁻¹) ^ 2) * v (g 1 1 / g 1 0)) := by
        rw [R.mul_eq_mul_pow3 ht]; group
      _ = v (-g 1 0 / g 0 0) * mul7 u v (g 0 0) * v (g 0 1 / g 0 0) := by
        rw [R.mul_eq_mul_inv hs ht, hmid, ← R.addEqMul2, hright]

private def carrierEqAbsOneZeroMul (R : AddEqMul u v) : Subgroup (SpecialLinearGroup (Fin 2) F) where
  carrier := {x | ∀ g, oneZeroEq u v (x * g) = oneZeroEq u v x * oneZeroEq u v g}
  one_mem' g := by rw [one_mul, R.oneZero_one_eq_one3, one_mul]
  mul_mem' {x y} hx hy g := by rw [mul_assoc, hx, hy, hx, mul_assoc]
  inv_mem' {x} hx g := by
    have h₁ := hx (x⁻¹ * g)
    have h₂ := hx x⁻¹
    rw [mul_inv_cancel_left] at h₁
    rw [mul_inv_cancel, R.oneZero_one_eq_one3] at h₂
    rw [h₁, ← mul_assoc, eq_inv_of_mul_eq_one_right h₂.symm, inv_mul_cancel, one_mul]

private theorem oneZero_mul_eq_oneZero (R : AddEqMul u v) (x g : SpecialLinearGroup (Fin 2) F) :
    oneZeroEq u v (x * g) = oneZeroEq u v x * oneZeroEq u v g := by
  have h17 : ∀ β : F, oneZeroOneDet_fin_twoDef β ∈ R.carrierEqAbsOneZeroMul := fun β g => by
    rw [R.oneZero_mul_eq_mul, oneZero_eq]
  have h18 : mul7 oneZeroOne oneZeroOneDet_fin_twoDef (1 : F) ∈ R.carrierEqAbsOneZeroMul := fun g => by
    rw [R.oneZero_mul_oneZero_one, R.oneZero_mul_oneZero_one_eq_mul_one]
  have h19 : ∀ a : F, oneZeroOne a ∈ R.carrierEqAbsOneZeroMul := fun a => by
    rw [← R.carrierEqAbsOneZeroMul.mul_mem_cancel_right h18, ← mul_oneZero_eq_oneZero]
    exact R.carrierEqAbsOneZeroMul.mul_mem h18 (h17 _)
  have htop : ⊤ ≤ R.carrierEqAbsOneZeroMul := by
    rw [← closure_range_oneZero_eq, Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    exacts [h19 a, h17 b]
  exact htop (Subgroup.mem_top x) g

private theorem oneZero_eq2 (R : AddEqMul u v) (a : F) : oneZeroEq u v (oneZeroOne a) = u a := by
  have h := congrArg (oneZeroEq u v) (mul_oneZero_eq_oneZero a)
  rw [R.oneZero_mul_eq_oneZero, R.oneZero_mul_eq_oneZero, R.oneZero_mul_oneZero_one_eq_mul_one, oneZero_eq, R.mul_one_mul_eq_sub_mul_one, neg_neg] at h
  exact (mul_right_cancel h).symm
end AddEqMul

theorem mul_oneZero_eq_and {F G : Type} [Field F] [Group G] (u v : F → G) (hu : ∀ a b, u (a + b) = u a * u b)
    (fn94 : ∀ a b, v (a + b) = v a * v b)
    (h₁ : ∀ t ≠ 0, ∀ a, mul7 u v t * u a = v (-a / t ^ 2) * mul7 u v t)
    (h₂ : ∀ t ≠ 0, ∀ b, mul7 u v t * v b = u (-(t ^ 2 * b)) * mul7 u v t)
    (h₃ : ∀ s ≠ 0, ∀ t ≠ 0, mul7 u v s * (mul7 u v 1)⁻¹ * (mul7 u v t * (mul7 u v 1)⁻¹) =
      mul7 u v (s * t) * (mul7 u v 1)⁻¹) :
    ∃ ρ : SpecialLinearGroup (Fin 2) F →* G, (∀ a, ρ (oneZeroOne a) = u a) ∧ ∀ b, ρ (oneZeroOneDet_fin_twoDef b) = v b :=
  have R : AddEqMul u v := ⟨hu, fn94, h₁, h₂, h₃⟩
  ⟨MonoidHom.mk' (oneZeroEq u v) R.oneZero_mul_eq_oneZero, R.oneZero_eq2, AddEqMul.oneZero_eq⟩
end CoreLib.ModP
