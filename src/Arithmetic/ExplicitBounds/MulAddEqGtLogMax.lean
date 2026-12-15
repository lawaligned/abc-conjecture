import Arithmetic.ExplicitBounds.LogPlusMulLeLogPlus
import Arithmetic.ExplicitBounds.TotalDegreeRelMulPow
import Arithmetic.ZeroLeLogarithmicRadical

open scoped BigOperators

noncomputable section

namespace ExplicitBounds2

open CoreLib CoreLib.JetTheory.Jet MvPolynomial NumberField

private theorem mul_add_one_mul_add_mul_add {d T s w y S a N : ℝ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hs : 0 ≤ s)
    (hw : 1 ≤ w) (hy : 0 ≤ y) (hS : S ≤ 46 * w * y) (ha : a ≤ 4 * y)
    (hN : d * (S + 15 * y) ≤ N) :
    d * T * (S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w))) +
      22 * w * y ≤ T * (40 * (s + 1) * w - (2 * s + 1)) * N := by
  have hL : 0 ≤ 40 * (s + 1) * w - (2 * s + 1) := by nlinarith
  have hwy : y ≤ w * y := le_mul_of_one_le_left hy hw
  have key : S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w)) +
      22 * w * y ≤ (S + 15 * y) * (40 * (s + 1) * w - (2 * s + 1)) := by
    nlinarith [mul_le_mul_of_nonneg_right ha (by positivity :
        0 ≤ 40 * (s + 1) * w + 2 * s * (22 * w)),
      mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ 3 * s + 1),
      mul_le_mul_of_nonneg_left hwy hs, mul_nonneg hs hy, le_mul_of_one_le_right hs hw]
  have h6 : 1 ≤ d * T := one_le_mul_of_one_le_of_one_le hd hT
  nlinarith [mul_le_mul_of_nonneg_left hN (mul_nonneg (by linarith : 0 ≤ T) hL),
    le_mul_of_one_le_left (by positivity : 0 ≤ 22 * w * y) h6,
    mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ d * T)]

private theorem mul_add_sub_one {d κ G S h o μ c m N : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ)
    (hG : 8 * d * (κ + 1) ≤ G) (hS : 7 * d * S ≤ G) (hS0 : 0 ≤ S) (ho : 0 ≤ o)
    (hh : 8 * d * o ≤ h) (hμ : μ ≤ h + o) (hc : c ≤ h + o) (hm : m ≤ o) (hN : d * (h - o) ≤ N) :
    d * κ * μ + ((d - 1) * c + m) * (S + G) + h ≤ G * N := by
  have h6 : o ≤ d * o := le_mul_of_one_le_left ho hd
  have h0 : 0 ≤ h := by nlinarith
  have h8 : 8 ≤ G := by nlinarith
  have hE : (d - 1) * c + m ≤ d * h - 7 / 8 * h := by
    nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d - 1)]
  have hN' : d * h - h / 8 ≤ N := by nlinarith
  have hμ' : μ ≤ 9 / 8 * h := by nlinarith
  have h9 : 8 * (d * κ) ≤ G := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ S + G),
    mul_le_mul_of_nonneg_left hS h0, mul_le_mul_of_nonneg_left hN' (by linarith : 0 ≤ G),
    mul_le_mul_of_nonneg_left hμ' (by positivity : 0 ≤ d * κ),
    mul_le_mul_of_nonneg_left h9 h0, mul_le_mul_of_nonneg_left h8 h0, mul_nonneg h0 hS0]

theorem eq_gt_div_eq_div (d r s l m κ : ℕ) (τ : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → ℝ) {J : ℝ} (tendstoAtTop : 0 < J)
    (j : ℕ) : Arithmetic2.NSFactPrimeField.fn231 d r s l m κ (fun x => τ x / J) j = Arithmetic2.NSFactPrimeField.fn231 d r s l m κ τ j / J := by
  cases j with
  | zero => simp only [Arithmetic2.NSFactPrimeField.fn231]; ring
  | succ j => simp only [Arithmetic2.NSFactPrimeField.fn231, max_div_div_right tendstoAtTop.le]; ring

theorem zero_le64 {d : ℕ} (hd : 1 ≤ d) (r s l m κ : ℕ) {τ : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace r → ℝ}
    (hτ : ∀ x, 0 ≤ τ x) (j : ℕ) : 0 ≤ Arithmetic2.NSFactPrimeField.fn231 d r s l m κ τ j := by
  have := hτ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev
  have := hτ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow
  have := hτ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlZeroAbbrev
  have := hτ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlOneAbbrev
  have := hτ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c
  have := hτ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.m
  have : 0 ≤ max (τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a) (max (τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.b) (τ Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c)) :=
    (hτ _).trans (le_max_left _ _)
  have : (0 : ℝ) ≤ d - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd)
  cases j <;> simp only [Arithmetic2.NSFactPrimeField.fn231] <;> positivity

theorem mul_le_mulAdd (d t : ℕ) : 8 * d ≤ Arithmetic2.NSFactPrimeField.mulAddMulPowAdd d t := by
  have : d < 2 ^ d := Nat.lt_two_pow_self
  rw [Arithmetic2.NSFactPrimeField.mulAddMulPowAdd, pow_add]
  nlinarith [Nat.zero_le (t * 2 ^ d)]

theorem mul_add_one_le4 (s d t : ℕ) :
    2 * s + 1 ≤ Arithmetic2.NSFactPrimeField.eq24 s d t := by
  have := Nat.le_mul_of_pos_right (40 * (s + 1)) (by positivity : 0 < (t + 2) * 2 ^ (d + 2))
  rw [Arithmetic2.NSFactPrimeField.eq24, mul_assoc]
  omega

variable {F : Type} [Field F] [NumberField F]

theorem mulAdd_eq_gt_logMax {s m κ d t : ℕ} {h o : ℝ}
    {z : Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace (Arithmetic2.NSFactPrimeField.mulAddMulPowAdd d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : Arithmetic2.NSFactPrimeField.RelAevalRel d (Arithmetic2.NSFactPrimeField.mulAddMulPowAdd d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o)
    (hr : Arithmetic2.NSFactPrimeField.mulAddMulPowAdd d t * o ≤ h) (j : ℕ) :
    Arithmetic2.NSFactPrimeField.fn231 d (Arithmetic2.NSFactPrimeField.mulAddMulPowAdd d t) s (Arithmetic2.NSFactPrimeField.eq24 s d t) m κ (fun x => Arithmetic2.NSFactPrimeField.logMaxOne (z x)) j +
        h ≤
      Arithmetic2.NSFactPrimeField.absZeroEq26 d s (Arithmetic2.NSFactPrimeField.eq24 s d t) m κ j *
        Arithmetic2.logPlus (Algebra.norm ℤ (z (Arithmetic2.NSFactPrimeField.field20 (Arithmetic2.NSFactPrimeField.mulAddMulPowAdd d t) j))) := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  cases j with
  | zero =>
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (t + 2) * 2 ^ (d + 2) := ⟨_, rfl⟩
    have hw1 : 1 ≤ w := hw ▸ one_le_mul_of_one_le_of_one_le
      (by linarith [t.cast_nonneg (α := ℝ)]) (one_le_pow₀ one_le_two)
    have invPowDefDef : (Arithmetic2.NSFactPrimeField.mulAddMulPowAdd d t : ℝ) = 22 * w := by rw [hw, Arithmetic2.NSFactPrimeField.mulAddMulPowAdd]; push_cast; ring
    have el : (Arithmetic2.NSFactPrimeField.eq24 s d t : ℝ) = 40 * (s + 1) * w := by
      rw [hw, Arithmetic2.NSFactPrimeField.eq24]; push_cast; ring
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = h / (22 * w) := ⟨_, rfl⟩
    have h6 : o ≤ y := by rwa [hy, le_div_iff₀ (by positivity), mul_comm, ← invPowDefDef]
    have hy0 : 0 ≤ y := ho.trans h6
    have hwy : y ≤ w * y := le_mul_of_one_le_left hy0 hw1
    have h8 : h = 22 * w * y := by rw [hy]; field_simp
    have h1 := fd.le24 Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevInlAbbrev (by simp)
    have h2 := fd.le24 Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.inlAbbrevFinPow (by simp)
    obtain ⟨h3, h4⟩ := fd.unit
    have h5 := fd.lo
    rw [invPowDefDef, ← hy] at h3 h4
    have h9 : h * (1 / (t + 2) / 2 ^ (d + 2) - 6 / (22 * w)) = 16 * y := by
      rw [hy, hw]; field_simp; ring
    rw [invPowDefDef, h9] at h5
    have hT : (1 : ℝ) ≤ Arithmetic2.NSFactPrimeField.mulAddOne4 m :=
      Nat.one_le_cast.2 (Nat.succ_le_of_lt (by unfold Arithmetic2.NSFactPrimeField.mulAddOne4; positivity))
    have := mul_add_one_mul_add_mul_add (S := Arithmetic2.NSFactPrimeField.logMaxOne (z .inlAbbrevInlAbbrev) + Arithmetic2.NSFactPrimeField.logMaxOne (z .inlAbbrevFinPow))
      (a := Arithmetic2.NSFactPrimeField.logMaxOne (z .inlZeroAbbrev) + Arithmetic2.NSFactPrimeField.logMaxOne (z .inlOneAbbrev))
      (N := Arithmetic2.logPlus (Algebra.norm ℤ (z .fn235))) hd' hT (Nat.cast_nonneg s) hw1 hy0
      (by linarith) (by linarith)
      ((mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans h5)
    have fieldMulEq : ((Arithmetic2.NSFactPrimeField.mulAddOne4 m * (Arithmetic2.NSFactPrimeField.eq24 s d t - (2 * s + 1)) : ℕ) : ℝ) =
        Arithmetic2.NSFactPrimeField.mulAddOne4 m * (40 * (s + 1) * w - (2 * s + 1)) := by
      rw [Nat.cast_mul, Nat.cast_sub (mul_add_one_le4 s d t), el]
      push_cast
      ring
    dsimp only [Arithmetic2.NSFactPrimeField.fn231, Arithmetic2.NSFactPrimeField.absZeroEq26, Arithmetic2.NSFactPrimeField.field20]
    rw [fieldMulEq, invPowDefDef, el]
    linarith
  | succ j =>
    have h1 := fd.le24 Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.a (by simp)
    have h2 := fd.le24 Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.b (by simp)
    have h3 := fd.le24 Arithmetic2.NSFactPrimeField.FinPowAddOneNamespace.c (by simp)
    have h4 : (8 * d : ℝ) ≤ Arithmetic2.NSFactPrimeField.mulAddMulPowAdd d t := by exact_mod_cast mul_le_mulAdd d t
    dsimp only [Arithmetic2.NSFactPrimeField.fn231, Arithmetic2.NSFactPrimeField.absZeroEq26, Arithmetic2.NSFactPrimeField.field20]
    rw [Finset.sum_range_succ]
    exact mul_add_sub_one hd' κ.cast_nonneg (by exact_mod_cast mul_add_one_le_renamingGroup_add_one hd κ j)
      (by exact_mod_cast mul_sum_mem_range_renamingGroup_add_one hd κ j) (by positivity) ho
      ((mul_le_mul_of_nonneg_right h4 ho).trans hr) (max_le h1 (max_le h2 h3)) h3
      fd.small fd.field82

end ExplicitBounds2
