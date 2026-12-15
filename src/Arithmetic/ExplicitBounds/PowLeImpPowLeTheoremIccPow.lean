import Arithmetic.ExplicitBounds.ScaleStructLogLe.IccPowMul
import Arithmetic.CoreLib.ModP.IocMulFilter

noncomputable section
namespace ExplicitBounds2
open CoreLib CoreLib.NSAbsFinEq CoreLib.NSAbsFinEq.NSEq21

def PowLeImpPowLe : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (fn268 J : ℝ)

def PowLeImp : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → ∀ B : Finset Nat.Primes,
  (B.card : ℝ) ≤ (fn268 J : ℝ) / 50 + J ^ 5 → J ^ 9 / 2 ≤ ((iccPowMul J) \ B).card ∧
    ∀ P ∈ iccPowMul J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧
      ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ 11 * Real.log J

def PowLeImpPowLeTheoremIccPow : Prop := PowLeImpPowLe → PowLeImp

private theorem iccPow_card_eq (J : ℝ) : (iccPowMul J).card = fn268 J :=
  (Finset.card_subtype Nat.Prime _).trans (by simp [fn268, Finset.filter_filter])

private theorem pow_le_and_pow_le_and_le {J : ℝ} {P : Nat.Primes}
    (hP : P ∈ iccPowMul J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
  exact ⟨h₁, Nat.ceil_le.1 h₁, (Nat.le_floor_iff (by positivity)).1 h₂⟩

theorem powLe3 : PowLeImpPowLe := by
  intro J tendstoAtTop
  have hx : (1 : ℝ) ≤ J ^ 10 := one_le_pow₀ (le_trans (by norm_num) tendstoAtTop)
  set m := ⌊J ^ 10⌋₊
  have hlt : J ^ 10 < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ J ^ 10 := Nat.floor_le (by positivity)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hsub : CoreLib.ModP.ZeroZero2.iocMulFilter m ⊆
      (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_Ioc.1 hq
    have h₁ : (m : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq₁
    have h₂ : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq₂
    exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), Nat.le_floor (by linarith)⟩
  exact (CoreLib.ModP.ZeroZero2.pow_le_iocMul_card tendstoAtTop (by linarith)).trans
    (Nat.cast_le.2 (Finset.card_le_card hsub))

theorem powLe4 : PowLeImpPowLeTheoremIccPow := by
  intro hW J tendstoAtTop B hB
  have h₁ : (1 : ℝ) ≤ J := le_trans (by norm_num) tendstoAtTop
  have h6 : (0 : ℝ) < J ^ 10 := by positivity
  refine ⟨?_, fun P hP => ?_⟩
  · have hr : (fn268 J : ℝ) ≤ ((iccPowMul J \ B).card : ℝ) + B.card := by
      rw [← iccPow_card_eq]
      exact_mod_cast Finset.card_le_card_sdiff_add_card
    have h₄ : (3 : ℝ) ≤ J ^ 4 := le_trans (by linarith) (le_self_pow₀ h₁ (by norm_num))
    have h₅ : 3 * J ^ 5 ≤ J ^ 9 :=
      calc 3 * J ^ 5 ≤ J ^ 4 * J ^ 5 := by gcongr
        _ = J ^ 9 := by ring
    linarith [hW J tendstoAtTop]
  · obtain ⟨hc, hA, hB₂⟩ := pow_le_and_pow_le_and_le hP
    refine ⟨hA, hB₂, hc, ?_⟩
    have hl : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log (P : ℕ) ≤ Real.log (2 * J ^ 10) := Real.log_le_log (h6.trans_le hA) hB₂
      _ = Real.log 2 + 10 * Real.log J := by
        rw [Real.log_mul two_ne_zero h6.ne', Real.log_pow]
        push_cast
        ring
      _ ≤ 11 * Real.log J := by linarith

end ExplicitBounds2
