import Arithmetic.CoreLib.ModP.AlmostAll
import Arithmetic.CoreLib.ModP.IocMulFilter
import Mathlib.Analysis.SpecialFunctions.Log.Basic

section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.NSDef
open CoreLib CoreLib.ModP

class Def2 where
  m : ℕ
  al : ℕ
  be : ℕ
  t : ℝ
  addLe : m + 4 ≤ al
  le5 : 530 ≤ be
def Def2.T [K : Def2] : ℝ := 10 ^ 6 * ((K.m : ℝ) + 1) ^ 3
def fn284 [K : Def2] (_s : Sc) : ℝ := K.t
def invPow [Def2] (s : Sc) : ℝ := (Arithmetic2.NSDef.fn284 s)⁻¹ ^ 2
def invPowDefDef [Def2] (s : Sc) (a : ℕ) : ℝ := (Arithmetic2.NSDef.fn284 s)⁻¹ ^ a
def Def2.IsValid [K : Def2] (s : Sc) : Prop := Def2.T ≤ (Arithmetic2.NSDef.fn284 s) ∧ (Arithmetic2.NSDef.fn284 s) ^ K.al ≤ s.lam ∧ s.lam ^ K.be ≤ s.J ∧ Real.log s.J ≤ (Arithmetic2.NSDef.fn284 s)
def abs5 [Def2] : Filter Sc := 𝓟 {s | Def2.IsValid s}
class Pred12 [K : Def2] (x : ℝ) : Prop where
  le : x ≤ K.m

variable [K : Def2]

theorem of_abs_iff {p : Sc → Prop} : (∀ᶠ s in abs5, p s) ↔ ∀ s : Sc, Def2.IsValid s → p s := eventually_principal
theorem one_le_add_one : (1 : ℝ) ≤ (K.m : ℝ) + 1 := le_add_of_nonneg_left K.m.cast_nonneg
theorem le195 {x : ℝ} (h : x ≤ 10 ^ 6 * ((K.m : ℝ) + 1)) : x ≤ Def2.T :=
  h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ one_le_add_one (by norm_num)) (by norm_num))
theorem le204 {x : ℝ} (h : x ≤ 10 ^ 6) : x ≤ Def2.T := le195 (by linarith [one_le_add_one (K := K)])

theorem fn261 {p : Prop} (h : K.m + 4 ≤ K.al → 530 ≤ K.be → p) : p := h K.addLe K.le5

section Sites
variable (x : ℝ) [hx : Pred12 x]
theorem le247 : x ≤ Def2.T := le195 (by linarith [hx.le, one_le_add_one (K := K)])
theorem mul_le19 : 2 * x ≤ Def2.T := le195 (by linarith [hx.le, one_le_add_one (K := K)])
theorem mul_le18 : 8 * x ≤ Def2.T := le195 (by linarith [hx.le, one_le_add_one (K := K)])
theorem add_mul_le3 : 6 + 6 * x ≤ Def2.T := le195 (by linarith [hx.le, one_le_add_one (K := K)])
theorem mul_add_le5 : 2 * x + 2 ≤ Def2.T := le195 (by linarith [hx.le, one_le_add_one (K := K)])
end Sites
section Nat
variable (n : ℕ) [hn : Pred12 (n : ℝ)]
theorem add_one_le : (n : ℝ) + 1 ≤ Def2.T := le195 (by linarith [hn.le, one_le_add_one (K := K)])
variable (C₀ : ℕ) [hC : Pred12 (C₀ : ℝ)]
theorem mul_le5 {x y : ℝ} (hx : x ≤ 400 * (2 * n + 52)) (hy₀ : 0 ≤ y) (hy : y ≤ (n + 4) * C₀ + 23) : x * y ≤ Def2.T := by
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : x ≤ 20800 * ((K.m : ℝ) + 1) := by linarith [hn.le]
  have h₂ : ((n : ℝ) + 4) * C₀ ≤ (K.m + 4) * K.m := mul_le_mul (by linarith [hn.le]) hC.le C₀.cast_nonneg (by linarith)
  have h₃ : y ≤ 23 * ((K.m : ℝ) + 1) ^ 2 := by nlinarith [mul_nonneg hm hm]
  calc x * y ≤ 20800 * ((K.m : ℝ) + 1) * (23 * ((K.m : ℝ) + 1) ^ 2) := mul_le_mul h₁ h₃ hy₀ (by positivity)
    _ = 478400 * ((K.m : ℝ) + 1) ^ 3 := by ring
    _ ≤ Def2.T := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
theorem mul_add_one_le3 : (n : ℝ) * (C₀ + 1) ≤ Def2.T :=
  mul_le5 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
    (by nlinarith [n.cast_nonneg (α := ℝ), C₀.cast_nonneg (α := ℝ)])
theorem add_mul_add_le : ((n : ℝ) + 4) * C₀ + 21 ≤ Def2.T :=
  (one_mul _).symm.trans_le (mul_le5 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith))
theorem mul_add_mul_add_mul_add_le : (2 * (n : ℝ) + 52) * ((n + 4) * C₀ + 21) ≤ Def2.T :=
  mul_le5 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
theorem mul_add_mul_add_le : (n : ℝ) * ((n + 4) * C₀ + 22) ≤ Def2.T :=
  mul_le5 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
end Nat

theorem Def2.IsValid.pow_le_lam {s : Sc} (h : Def2.IsValid s) {a : ℕ} (ha : a ≤ K.al) : (Arithmetic2.NSDef.fn284 s) ^ a ≤ s.lam :=
  (pow_le_pow_right₀ ((le204 (by norm_num)).trans h.1) ha).trans h.2.1
theorem Def2.IsValid.lam_pow_le {s : Sc} (h : Def2.IsValid s) {a : ℕ} (ha : a ≤ K.be) : s.lam ^ a ≤ s.J :=
  (pow_le_pow_right₀ (by simpa using h.pow_le_lam (Nat.zero_le _)) ha).trans h.2.2.1
theorem isValid2 : ∀ᶠ s : Sc in abs5, Def2.IsValid s := of_abs_iff.2 fun _ h => h
theorem log_le5 : ∀ᶠ s : Sc in abs5, Real.log s.J ≤ (Arithmetic2.NSDef.fn284 s) := isValid2.mono fun _ h => h.2.2.2
theorem le254 (c : ℝ) (hc : c ≤ Def2.T) : ∀ᶠ s : Sc in abs5, c ≤ (Arithmetic2.NSDef.fn284 s) := isValid2.mono fun _ h => hc.trans h.1
theorem mul_pow_le_lam (c : ℝ) (a : ℕ) (hT : c ≤ Def2.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in abs5, c * (Arithmetic2.NSDef.fn284 s) ^ a ≤ s.lam := by
  filter_upwards [le254 c hT, le254 0 (Arithmetic2.NSDef.le204 (by norm_num)), isValid2] with s hc h0 h
  calc c * (Arithmetic2.NSDef.fn284 s) ^ a ≤ (Arithmetic2.NSDef.fn284 s) * (Arithmetic2.NSDef.fn284 s) ^ a := by gcongr
    _ = (Arithmetic2.NSDef.fn284 s) ^ (a + 1) := by ring
    _ ≤ s.lam := h.pow_le_lam ha
theorem le_lam (c : ℝ) (hT : c ≤ Def2.T) : ∀ᶠ s : Sc in abs5, c ≤ s.lam := by simpa using mul_pow_le_lam c 0 hT (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
theorem mul_lam_pow_le (c : ℝ) (a : ℕ) (hT : c ≤ Def2.T) (ha : a + 1 ≤ K.be) : ∀ᶠ s : Sc in abs5, c * s.lam ^ a ≤ s.J := by
  filter_upwards [le_lam c hT, le_lam 0 (Arithmetic2.NSDef.le204 (by norm_num)), isValid2] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.lam_pow_le ha
theorem le269 (c : ℝ) (hT : c ≤ Def2.T) : ∀ᶠ s : Sc in abs5, c ≤ s.J := by simpa using mul_lam_pow_le c 0 hT (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
theorem aux494 : ∀ᶠ s : Sc in abs5, 2 ≤ (Arithmetic2.NSDef.fn284 s) ∧ (Arithmetic2.NSDef.fn284 s) ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [le254 2 (Arithmetic2.NSDef.le204 (by norm_num)), isValid2] with s h2 h
  exact ⟨h2, by simpa using h.pow_le_lam (a := 1) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)), by simpa using h.lam_pow_le (a := 1) (Arithmetic2.NSDef.fn261 (by intro _ _; omega))⟩
theorem pow_add_le (n : ℕ) [hn : Pred12 (n : ℝ)] : ∀ᶠ s : Sc in abs5, 2 ^ (n + 3) ≤ s.J := by
  have : n ≤ K.m := by exact_mod_cast hn.le
  filter_upwards [aux494, isValid2] with s ⟨h2, _, tendstoAtTop⟩ h
  exact (pow_le_pow_left₀ (by norm_num) h2 _).trans ((h.pow_le_lam (Arithmetic2.NSDef.fn261 (by intro _ _; omega))).trans tendstoAtTop)
omit K in
private theorem mul_pow_mul_inv_pow_add_one {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
theorem mul_pow_mul_invPow_add_one_le (c : ℝ) (b a : ℕ) (hT : c ≤ Def2.T) : ∀ᶠ s : Sc in abs5, c * (Arithmetic2.NSDef.fn284 s) ^ b * (Arithmetic2.NSDef.invPowDefDef s) (a + b + 1) ≤ (Arithmetic2.NSDef.invPowDefDef s) a := by
  filter_upwards [le254 c hT, le254 1 (Arithmetic2.NSDef.le204 (by norm_num))] with s hc h1
  exact mul_pow_mul_inv_pow_add_one (one_pos.trans_le h1) hc b a
theorem mul_lam_pow_mul_lamInv_add_one (c : ℝ) (b a : ℕ) (hT : c ≤ Def2.T) : ∀ᶠ s : Sc in abs5, c * s.lam ^ b * s.lamInvPow (a + b + 1) ≤ s.lamInvPow a := by
  filter_upwards [le_lam c hT, le_lam 1 (Arithmetic2.NSDef.le204 (by norm_num))] with s hc h1
  exact mul_pow_mul_inv_pow_add_one (one_pos.trans_le h1) hc b a
theorem mul_lamInv_one_le_invPow (c : ℝ) (a : ℕ) (hT : c ≤ Def2.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in abs5, c * s.lamInvPow 1 ≤ (Arithmetic2.NSDef.invPowDefDef s) a := by
  filter_upwards [mul_pow_le_lam c a hT ha, le254 1 (Arithmetic2.NSDef.le204 (by norm_num)), le_lam 1 (Arithmetic2.NSDef.le204 (by norm_num))] with s hc ht hl
  have h6 : 0 < (Arithmetic2.NSDef.fn284 s) ^ a := by positivity
  rw [Sc.lamInvPow, Arithmetic2.NSDef.invPowDefDef, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) h6, one_mul]
  exact hc
theorem zero_lt_invPow_and_antitone_invPow_and : ∀ᶠ s : Sc in abs5, (∀ a, 0 < (Arithmetic2.NSDef.invPowDefDef s) a) ∧ Antitone (Arithmetic2.NSDef.invPowDefDef s) ∧ (∀ a, 0 < s.lamInvPow a) ∧ Antitone s.lamInvPow := by
  filter_upwards [le254 1 (Arithmetic2.NSDef.le204 (by norm_num)), le_lam 1 (Arithmetic2.NSDef.le204 (by norm_num))] with s ht hl
  refine ⟨fun a => by unfold Arithmetic2.NSDef.invPowDefDef; positivity, fun a b hab => ?_, fun a => by unfold Sc.lamInvPow; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
theorem le_logDef_and_logDef_le_add_mul (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) [Pred12 (n : ℝ)] : ∀ᶠ s : Sc in abs5, 20 ≤ s.logDefFilter n C₀ ∧
    s.logDefFilter n C₀ ≤ ((n + 4) * C₀ + 21) * (Arithmetic2.NSDef.fn284 s) ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.eqEq16 n C₀ := by
  filter_upwards [le269 2 (Arithmetic2.NSDef.le204 (by norm_num)), pow_add_le n, log_le5, le269 3 (Arithmetic2.NSDef.le204 (by norm_num))] with s h2 hn x2 h3
  set N := (n + 4) * C₀ + 20 with hN
  have tendstoAtTop : 0 < s.J := by linarith
  have h6 : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have h8 : s.J ^ N ≤ s.eqEq16 n C₀ := Nat.le_ceil _
  have h9 : (s.eqEq16 n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.eqEq16 n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ h8⟩
  · have one : 1 ≤ Real.log s.J := (Real.le_log_iff_exp_le tendstoAtTop).2 (by linarith [Real.exp_one_lt_d9])
    have h10 : (20 : ℝ) ≤ N := by exact_mod_cast Nat.le_add_left _ _
    calc (20 : ℝ) ≤ (N : ℝ) * Real.log s.J := h10.trans (le_mul_of_one_le_right N.cast_nonneg one)
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.logDefFilter n C₀ := Real.log_le_log (by positivity) h8
  · calc s.logDefFilter n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) h9
      _ = ((n + 4) * C₀ + 21) * Real.log s.J := by rw [Real.log_pow, hN]; push_cast; ring
      _ ≤ ((n + 4) * C₀ + 21) * (Arithmetic2.NSDef.fn284 s) := mul_le_mul_of_nonneg_left x2 (by positivity)
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
theorem pow_le6 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in abs5, s.J ^ 9 ≤ fn98 C₀ s.J := by
  filter_upwards [le269 (361 ^ 2) (Arithmetic2.NSDef.le204 (by norm_num))] with s tendstoAtTop
  have h1 : 1 ≤ s.J := le_trans (by norm_num) tendstoAtTop
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : ZeroZero2.iocMulFilter m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨h6, h8⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast h6)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast h8
    linarith
  have h9 : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (ZeroZero2.pow_le_iocMul_card tendstoAtTop h9).trans (by exact_mod_cast Finset.card_le_card hsub)
theorem zero_lt25 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in abs5, 0 < fn98 C₀ s.J := by
  filter_upwards [pow_le6 h, le269 1 (Arithmetic2.NSDef.le204 (by norm_num))] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs

end Arithmetic2.NSDef
