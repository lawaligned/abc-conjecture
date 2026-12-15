module

public import Arithmetic.CoreLib.ImpZeroImp.Lemmas
import Arithmetic.CoreLib.NSComapImpZero.ExistsImpTensorProdAllEq
import Arithmetic.CoreLib.NSComapImpZero.ComapImpZeroImp

@[expose] public section

open Finset Filter Topology

namespace CoreLib

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem ExistsImpEq.aux197 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : ImpZeroImp V, F.val (defSumLogStruct S id) ≤ F.val (defSumLogStruct T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧
      ExistsImpEq (powerOf n S) (tensorProd (allEq (A := Fin J) univ) (powerOf n T)) :=
  NSComapImpZero.le_exp_mul_and_existsImp_powerOf h0 h hη

namespace ImpZeroImp
variable {P : Type} (F : ImpZeroImp P)

theorem pullback_inl_eq_and_struct_le_sum {Z Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : ImpZeroImp (P ⊕ Z), G.pullback Sum.inl = F ∧
      ∀ x : Struct33 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.pullback (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  exacts [NSComapImpZero.pullback_inl_eq_and F σ hw1, NSComapImpZero.pullback_inl_eq_and_le_average F σ hw hw1]

theorem aux104 (T : (∀ v, X v) → ℚ) (y y' m : V → P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.d (y v) (m v) = r * F.d (y v) (y' v) ∧ F.d (m v) (y' v) = (1 - r) * F.d (y v) (y' v)) :
    F.val (defSumLogStruct T m) ≤ (1 - r) * F.val (defSumLogStruct T y) + r * F.val (defSumLogStruct T y') := by
  obtain ⟨G, hG, hle⟩ := F.pullback_inl_eq_and_struct_le_sum (Z := V) (fun b : Bool => cond b r (1 - r))
    (fun b => by cases b <;> simp [hr.1, hr.2]) (by simp) fun b => cond b y' y
  have eqEq21 : ∀ p q, G.d (.inl p) (.inl q) = F.d p q := fun p q => by rw [← hG, pullback_eq]
  have hd : ∀ a b, G.d a b ≤ r * F.d (Sum.elim id y' a) (Sum.elim id y' b) +
      (1 - r) * F.d (Sum.elim id y a) (Sum.elim id y b) := fun a b => by
    have := div_le_div_of_nonneg_right (hle (defSumLogStruct (allEq (A := Bool) univ) ![a, b])) (Real.log_nonneg one_le_two)
    rw [Fintype.sum_bool, add_div, mul_div_assoc, mul_div_assoc] at this
    rw [← F.pullback_eq, ← F.pullback_eq]
    exact this
  have hz : ∀ v, G.d (.inr v) (.inl (m v)) = 0 := fun v => by
    have h₁ : G.d (.inl (y v)) (.inr v) ≤ r * F.d (y v) (y' v) := by simpa [F.eq_zero44] using hd (.inl (y v)) (.inr v)
    have h₂ : G.d (.inr v) (.inl (y' v)) ≤ (1 - r) * F.d (y v) (y' v) := by
      simpa [F.eq_zero44] using hd (.inr v) (.inl (y' v))
    have fn103 := G.le_add4 (.inl (y v)) (.inr v) (.inl (y' v))
    rw [eqEq21] at fn103
    have cn := G.fn50 (x := .inl (y v)) (v := .inl (y' v)) (c := .inr v) hr (by rw [eqEq21]; linarith)
      (by rw [eqEq21]; linarith) (.inl (m v))
    rw [eqEq21, eqEq21, eqEq21, (h v).1, F.eq137 (y' v), (h v).2] at cn
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have h6 := G.le_add_sum_log_card T Sum.inr (Sum.inl ∘ m) (fun _ => univ) fun _ _ _ => mem_univ _
  have h8 := hle (defSumLogStruct T Sum.inr)
  rw [Fintype.sum_bool] at h8
  simp only [Function.comp, hz, mul_zero, sum_const_zero, add_zero] at h6
  calc F.val (defSumLogStruct T m) = G.val (defSumLogStruct T (Sum.inl ∘ m)) := by rw [← hG]; rfl
    _ ≤ G.val (defSumLogStruct T Sum.inr) := h6
    _ ≤ r * F.val (defSumLogStruct T y') + (1 - r) * F.val (defSumLogStruct T y) := h8
    _ = _ := add_comm ..

end ImpZeroImp

end CoreLib
