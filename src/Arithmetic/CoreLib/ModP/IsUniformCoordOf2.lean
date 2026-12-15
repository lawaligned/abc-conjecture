module

public import Arithmetic.CoreLib.ModP.ToInt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.PosPath
open MetricCone

structure LeLamMulPowLe (s : Sc) : Prop where
  t : 100 ≤ s.t
  lam : 100 * s.t ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem leLam2 : ∀ᶠ s : Sc in abs5, LeLamMulPowLe s := by
  filter_upwards [le254 100, mul_pow_le_lam 100 2, aux494] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩

namespace LeLamMulPowLe
variable {s : Sc} (h : LeLamMulPowLe s)
include h
theorem zero_lt : 0 < s.t := by linarith [h.t]
theorem mul_le_pow2 : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
theorem le24 : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.mul_le_pow2]
theorem one_le15 : 1 ≤ s.lam := by linarith [h.le24]
theorem zero_lt_lam : 0 < s.lam := by linarith [h.le24]
theorem zero_lt_invPow (a : ℕ) : 0 < s.invPowDefDef a := pow_pos (inv_pos.2 h.zero_lt) a
theorem zero_lt_lamInv (c : ℕ) : 0 < s.lamInvPow c := pow_pos (inv_pos.2 h.zero_lt_lam) c
theorem invPow_le_invPow {a b : ℕ} (hab : a ≤ b) : s.invPowDefDef b ≤ s.invPowDefDef a :=
  pow_le_pow_of_le_one (inv_pos.2 h.zero_lt).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem lamInv_le_lamInv {a b : ℕ} (hab : a ≤ b) : s.lamInvPow b ≤ s.lamInvPow a :=
  pow_le_pow_of_le_one (inv_pos.2 h.zero_lt_lam).le (inv_le_one_of_one_le₀ h.one_le15) hab
theorem lamInv_le_one (c : ℕ) : s.lamInvPow c ≤ 1 := h.lamInv_le_lamInv (Nat.zero_le c)
theorem lam_mul_lamInv_one_eq_one : s.lam * s.lamInvPow 1 = 1 := by rw [Sc.lamInvPow, pow_one, mul_inv_cancel₀ h.zero_lt_lam.ne']
theorem pow_mul_invPow_add_eq_invPow (r a : ℕ) : s.t ^ r * s.invPowDefDef (a + r) = s.invPowDefDef a := by
  rw [Sc.invPowDefDef, Sc.invPowDefDef, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.zero_lt.ne', one_pow, mul_one]
theorem mul_invPow_add_one_le_invPow (a : ℕ) : 100 * s.invPowDefDef (a + 1) ≤ s.invPowDefDef a := by
  rw [← h.pow_mul_invPow_add_eq_invPow 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.zero_lt_invPow _).le
theorem mul_invPow_le_invPow {a b : ℕ} (hab : a < b) : 100 * s.invPowDefDef b ≤ s.invPowDefDef a :=
  le_trans (mul_le_mul_of_nonneg_left (h.invPow_le_invPow hab) (by norm_num)) (h.mul_invPow_add_one_le_invPow a)
theorem mul_invPow_le_one {a : ℕ} (ha : 0 < a) : 100 * s.invPowDefDef a ≤ 1 := h.mul_invPow_le_invPow ha
theorem pow_le_pow4 {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.one_le15 hab
theorem mul_lam_pow_le_lam_pow {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.le24 (pow_pos h.zero_lt_lam a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.pow_le_pow4 hab
theorem one_le_pow_one2 (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.one_le15
theorem pow_add_pow_le3 {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.mul_lam_pow_le_lam_pow ha, h.mul_lam_pow_le_lam_pow hb, h.one_le_pow_one2 m]
theorem mul_lam_mul_pow_le_lam_pow : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.zero_lt_lam]
theorem le_pow19 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.one_le15.trans h.J) three_ne_zero
theorem le_mul_pow3 : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.one_le15]
end LeLamMulPowLe

theorem mul_log_eqEq_pow (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in abs5, ∀ k ≤ m,
    400 * Real.log (s.eqEq16 n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [le_logDef_and_logDef_le_add_mul n h, le254 (400 * ((m + 1) * ((n + 4) * C₀ + 21))), le254 1] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.eqEq16 n C₀ := by
    have := Real.log_le_self (x := s.eqEq16 n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.logDefFilter at this
    linarith
  have h6 : (1 : ℝ) ≤ s.eqEq16 n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.eqEq16 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.eqEq16 n C₀ ^ (m + 1) :=
    calc ((s.eqEq16 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.eqEq16 n C₀ * s.eqEq16 n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.eqEq16 n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.eqEq16 n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.logDefFilter n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.logDefFilter
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem one_le_eqEq (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in abs5, 1 ≤ s.eqEq16 n C₀ := by
  filter_upwards [le_logDef_and_logDef_le_add_mul n h, le254 1] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.logDefFilter, h0, Nat.cast_zero, Real.log_zero] at this
  linarith

theorem almostAll_eq_gt {C₀ : ℕ} {J ε : ℝ} {α : PrimeWindow C₀ J → Type*} [∀ p, Nonempty (α p)] {Q : ∀ p, α p → Prop}
    (h : AlmostAll ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, AlmostAll ε fun p => Q p (f p) :=
  ⟨fun p => Classical.epsilon (Q p), h.mono le_rfl fun _ hp => Classical.epsilon_spec hp⟩

theorem isUniform_coordOf {q : ℕ} [NeZero q] (hq : 2 ≤ q) (l : ℕ) : IsUniform (coordOf q l) :=
  (isUniform_eq_gt_coordOf2 hq (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩).comp (cardDiv (Equiv.funUnique Unit _))
theorem loc_toInt {q : ℕ} {X : Omega → ZMod q} (h : Loc X) : Loc (toInt X) := h.comp fun x => (x.val : ℤ)
theorem abs_toInt_abs_le2 {q : ℕ} [NeZero q] (X : Omega → ZMod q) (ω : Omega) : |(toInt X ω : ℝ)| ≤ q := by
  rw [toInt, Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt _).le
theorem isUniform14 {q : ℕ} [NeZero q] {X : Omega → ZMod q} {V : Omega → ℤ} (hX : IsUniform X) (hi : Indep X V) : IsUniform (fn210 X V) :=
  (Indep.eq_gt hX hi fun v => Equiv.addRight (v : ZMod q)).1
theorem permute_inv_permute_eq {Γ : Type} (g : Ren) (Z : Omega → Γ) : permute g⁻¹ (permute g Z) = Z :=
  funext fun ω => congrArg Z (g.1.symm_apply_apply ω)
theorem permute_inv_eq {Γ : Type} (g : Ren) (Z : Omega → Γ) : permute g (permute g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
theorem ne_coordIdx (q : ℕ) (m : CoordIdx) : ∃ l, m ≠ coordIdx q l :=
  (coordIdx_not_mem2 q {m}).imp fun _ h e => h (Finset.mem_singleton.2 e.symm)

theorem and6 {Y : Type*} {St : ℕ → Y → Prop} {And3 : Y → Prop} {N : Y → ℝ} {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → And3 y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) :
    ∃ i < M, ∃ y, St i y ∧ And3 y := by
  by_contra none
  have h6 : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i hi
    induction i with
    | zero => simpa using start
    | succ i ih =>
      obtain ⟨y, hy, x2⟩ := ih (by omega)
      have : 0 ≤ (i : ℝ) * κ := by positivity
      rcases step i hi y hy (by linarith) with good | ⟨y', hy', hN'⟩
      · exact absurd ⟨i, hi, y, hy, good⟩ none
      · exact ⟨y', hy', by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := h6 M le_rfl
  linarith [hN y]

end CoreLib.ModP.PosPath
