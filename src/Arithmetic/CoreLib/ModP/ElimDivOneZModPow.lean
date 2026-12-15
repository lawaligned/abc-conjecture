module

public import Arithmetic.CoreLib.ModP.SumMemElimSubMaxNat

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace CoreLib.ModP.NSContinuousGeZero

variable {p : ℕ} [Fact p.Prime]

theorem zMod_pow_eq (v : ZMod p) (i : ℕ) : (C v : (ZMod p)[X]) ^ p ^ i = C v := by
  rw [← C_pow, ZMod.pow_card_pow]

theorem elimEq_pow_eq_elimEq (v : OnePoint (ZMod p)) (f g : (ZMod p)[X]) (i : ℕ) :
    elimEqGtSubMul v (f ^ p ^ i) (g ^ p ^ i) = elimEqGtSubMul v f g ^ p ^ i := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v => rw [elimEq_onePoint_eq_sub, elimEq_onePoint_eq_sub, sub_pow_char_pow, mul_pow, zMod_pow_eq]

theorem eq_pow {f : (ZMod p)[X]} (hf : derivative f = 0) : ∃ f₀, f = f₀ ^ p :=
  ⟨contract p f, by rw [← ZMod.expand_card, expand_contract p hf (Fact.out : p.Prime).ne_zero]⟩

theorem eq_pow_and_eq {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : maxNatDegreeDef f g ≠ 0) :
    ∃ (i : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ i ∧ g = g₀ ^ p ^ i ∧ IsCoprime f₀ g₀ ∧ wronskian f₀ g₀ ≠ 0 := by
  induction hn : maxNatDegreeDef f g using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
    by_cases hW : wronskian f g = 0
    swap
    · exact ⟨0, f, g, by simp, by simp, h, hW⟩
    obtain ⟨hf, hg⟩ := h.wronskian_eq_zero_iff.1 hW
    obtain ⟨f₁, rfl⟩ := eq_pow hf
    obtain ⟨g₁, rfl⟩ := eq_pow hg
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    rw [maxNat_pow_eq_mul] at hD hn
    have h6 : maxNatDegreeDef f₁ g₁ ≠ 0 := right_ne_zero_of_mul hD
    have h₁ : IsCoprime f₁ g₁ := (IsCoprime.pow_iff (by omega) (by omega)).1 h
    have hlt : maxNatDegreeDef f₁ g₁ < n := hn ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero h6) hp
    obtain ⟨i, f₀, g₀, rfl, rfl, h₀, h8⟩ := ih _ hlt h₁ h6 rfl
    exact ⟨i + 1, f₀, g₀, by rw [← pow_mul, pow_succ], by rw [← pow_mul, pow_succ], h₀, h8⟩

theorem elimSub_maxNat_pow_elimEq {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : maxNatDegreeDef f g ≠ 0) (i : ℕ)
    (v : OnePoint (ZMod p)) : elimSubNatDegree v (maxNatDegreeDef (f ^ p ^ i) (g ^ p ^ i)) (elimEqGtSubMul v (f ^ p ^ i) (g ^ p ^ i)) =
      p ^ i * elimSubNatDegree v (maxNatDegreeDef f g) (elimEqGtSubMul v f g) := by
  rw [maxNat_pow_eq_mul, elimEq_pow_eq_elimEq, elimSub_mul_pow_eq fun e => hD (maxNat_eq_zero h e)]

theorem mul_maxNat_add_one (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hW : wronskian f g ≠ 0) (i : ℕ) :
    (2 * maxNatDegreeDef f g + 1) * defOnePointEq (fun _ => a) N (f ^ p ^ i) (g ^ p ^ i) ≤ 3 * a := by
  have x2 := wronskian_natDegree_add_le hW
  have hD : maxNatDegreeDef f g ≠ 0 := by omega
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hsum := sum_mem_elimSub_maxNat hW N
  rw [defOne_eq_gt_eq a N h.pow (by rw [maxNat_pow_eq_mul]; exact mul_ne_zero hq hD)]
  simp only [elimSub_maxNat_pow_elimEq h hD]
  rw [maxNat_pow_eq_mul]
  set D := maxNatDegreeDef f g
  set q := p ^ i
  set o : OnePoint (ZMod p) → ℕ := fun v => elimSubNatDegree v D (elimEqGtSubMul v f g)
  have arg18 : ∀ v ∈ N, (2 * D + 1 : ℤ) * min (a : ℤ) (2 * (q * o v : ℕ) - a) ≤ a + 2 * D * q * o v := by
    intro v _
    have h₁ := min_le_left (a : ℤ) (2 * (q * o v : ℕ) - a)
    have h₂ := min_le_right (a : ℤ) (2 * (q * o v : ℕ) - a)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0 : ℤ) ≤ D + 1 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0 : ℤ) ≤ D by positivity)
    push_cast at h₃ h₄ ⊢
    linarith
  have hs := Finset.sum_le_sum arg18
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, h3, ← Finset.mul_sum] at hs
  have hsum' : (∑ v ∈ N, (o v : ℤ)) ≤ 2 * D + 1 := by
    have : ∑ v ∈ N, o v ≤ 2 * D + 1 := by
      change ∑ v ∈ N, o v + 2 ≤ 2 * D + N.card at hsum
      omega
    exact_mod_cast this
  have h₅ := mul_le_mul_of_nonneg_left hsum' (show (0 : ℤ) ≤ 2 * D * q by positivity)
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  linarith

theorem defOne_eq_gt_le2 {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    {f g : k[X]} (h : IsCoprime f g) (hD : maxNatDegreeDef f g ≠ 0) {v : OnePoint k} (fn94 : v ∈ N)
    (ho : elimSubNatDegree v (maxNatDegreeDef f g) (elimEqGtSubMul v f g) = 0) : defOnePointEq (fun _ => a) N f g ≤ 0 := by
  classical
  rw [defOne_eq_gt_eq a N h hD, ← Finset.add_sum_erase N _ fn94, ho]
  have arg18 : ∀ w ∈ N.erase v, min (a : ℤ) (2 * elimSubNatDegree w (maxNatDegreeDef f g) (elimEqGtSubMul w f g) - a) ≤ maxNatDegreeDef f g := by
    intro w _
    have := elimSub_maxNat_elimEq_le_maxNat h hD w
    omega
  have hs := Finset.sum_le_sum arg18
  rw [Finset.sum_const, Finset.card_erase_of_mem fn94, h3] at hs
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  omega

theorem maxNat_mul_pow_eq {k : Type} [Field k] {f : k[X]} {n : ℕ} (h : IsCoprime f (f * X ^ n)) :
    maxNatDegreeDef f (f * X ^ n) = n := by
  have hu : IsUnit f := h.isUnit_of_dvd (dvd_mul_right _ _)
  rw [maxNatDegreeDef, natDegree_mul_X_pow _ hu.ne_zero, natDegree_eq_zero_of_isUnit hu]
  simp

theorem defOne_eq_gt_mul {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3) {f : k[X]}
    {n : ℕ} (hn : n ≠ 0) (h : IsCoprime f (f * X ^ n)) :
    defOnePointEq (fun _ => a) N f (f * X ^ n) ≤ min (3 * a - 2 * n : ℤ) (4 * n - 3 * a) := by
  have := defOne_eq_gt_le_card_mul_min a N h (by rwa [maxNat_mul_pow_eq h])
  rw [maxNat_mul_pow_eq h, h3] at this
  omega

theorem mul_defOne_eq_gt (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) :
    5 * defOnePointEq (fun _ => a) N f g ≤ 3 * a ∨ ∃ e, g = f * X ^ p ^ e ∧ 2 * p ^ e < 3 * a ∧ 3 * a < 4 * p ^ e := by
  by_cases hD : maxNatDegreeDef f g = 0
  · have := defOne_eq_gt_le a N h hD
    rw [h3] at this
    left
    omega
  by_cases hneg : defOnePointEq (fun _ => a) N f g ≤ 0
  · left
    omega
  obtain ⟨i, f₀, g₀, rfl, rfl, h₀, hW⟩ := eq_pow_and_eq h hD
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h6 : maxNatDegreeDef f₀ g₀ ≠ 0 := fun e => hD (by rw [maxNat_pow_eq_mul, e, mul_zero])
  by_cases h₁ : maxNatDegreeDef f₀ g₀ = 1
  · have hfix : ∀ v ∈ N, elimSubNatDegree v 1 (elimEqGtSubMul v f₀ g₀) ≠ 0 := fun v fn94 e =>
      hneg (defOne_eq_gt_le2 a h3 h hD fn94 (by rw [elimSub_maxNat_pow_elimEq h₀ h6, h₁, e, mul_zero]))
    obtain rfl := eq_mul5 h₁ h3 hfix
    rw [mul_pow] at h hneg ⊢
    have := defOne_eq_gt_mul a h3 hq h
    exact Or.inr ⟨i, rfl, by omega, by omega⟩
  · have hb := mul_maxNat_add_one a h3 h₀ hW i
    have h₂ : (2 : ℤ) ≤ maxNatDegreeDef f₀ g₀ := by omega
    left
    nlinarith

theorem defOne_eq_gt_one (a e : ℕ) (N : Finset (OnePoint (ZMod p))) :
    defOnePointEq (fun _ => a) N 1 (X ^ p ^ e) = N.card * min (a : ℤ) (2 * p ^ e - a) - 2 * p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hX : maxNatDegreeDef (1 : (ZMod p)[X]) X = 1 := by simp [maxNatDegreeDef]
  have hD : maxNatDegreeDef (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [maxNatDegreeDef]
  have ho : ∀ v : OnePoint (ZMod p), elimSubNatDegree v (p ^ e) (elimEqGtSubMul v 1 (X ^ p ^ e)) = p ^ e := by
    intro v
    induction v using OnePoint.rec with
    | infty => simp
    | coe v =>
      rw [elimSub_onePoint_eq_rootMultiplicity, elimEq_onePoint_eq_sub, mul_one, ← zMod_pow_eq v e, ← sub_pow_char_pow, rootMultiplicity_X_sub_C_pow]
  rw [defOne_eq_gt_eq a N isCoprime_one_left (by rwa [hD]), hD]
  simp [ho]

theorem elimDiv_one_zMod_pow (e : ℕ) : elimDivCoeff (1 : (ZMod p)[X]) (X ^ p ^ e) = id := by
  have hD : maxNatDegreeDef (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [maxNatDegreeDef]
  funext s
  induction s using OnePoint.rec with
  | infty => simp [elimDivCoeff, hD, div2, coeff_one, (Fact.out : p.Prime).ne_zero]
  | coe v => simp [elimDivCoeff, div2, ZMod.pow_card_pow]

end CoreLib.ModP.NSContinuousGeZero
