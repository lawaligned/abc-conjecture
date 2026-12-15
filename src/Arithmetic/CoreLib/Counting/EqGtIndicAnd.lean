module

public import Arithmetic.CoreLib.Counting.CardLeMulAdd

@[expose] public section

namespace CoreLib.Counting.Pred28
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary)
open Fintype (card)
noncomputable section

theorem eq_gt_indic_and : ∃ l, 1 ≤ l ∧ ∀ [Val] {Struct60 : Frame} {T h i W W' N j k τ τ' w : ℕ} {p : F670928AddEq} (Q J : Type) [Fintype Q]
    [Fintype J], card Q ≤ W → card J ≤ 2 ^ j * 64 * N → N ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ N * w → τ + 1 ≤ w → k + 6 ≤ w → j + τ ≤ τ' → 64 * l ^ 2 * (j + 1) ^ 5 * W ≤ l * (j + 1) * 2 ^ j * 64 * W' →
    FintypeCardLe8 Struct60 T h i p W' (l * (j + 1) * 2 ^ j * 64 * N) τ' w →
    ∃ And3 : (BoolCube T × Q × J → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → And3 S) ∧
      Box Struct60 h i (p + ⟨0, l * 8 ^ j * 64 * (W * N) * (2 * w),
          l * 8 ^ j * 64 * (W * N) * (3 * w) + l * 8 ^ j * 64 * (W * N) * (2 * w), 0, 0⟩)
        fun y : BoolCube T → Q × J × ((Bool ⊕ Fin τ) ⊕ Fin w) → F =>
          indic (And3 fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * prodEqGtEq y := by
  obtain ⟨l₀, inrOneLemma⟩ := card_le_mul_add
  refine ⟨l₀ + 1, by omega, fun {_ Struct60 T h i W W' N j k τ τ' w p} Q J _ _ hQ tendstoAtTop hN hW h6 hj hT hτ hk hτ' hc pb => ?_⟩
  have hl : l₀ ≤ l₀ + 1 := by omega
  have relAlgDef : 0 < l₀ + 1 := by omega
  generalize l₀ + 1 = l at *
  obtain ⟨Q', J', _, _, And3, a1, a2, a3, x2⟩ := inrOneLemma T W (64 * N) j (k + 6) Q J (Fin τ) (Fin w) hQ
    (tendstoAtTop.trans_eq (mul_assoc ..)) (by rw [pow_add]; omega) hW h6 hj
    (hT.trans (Nat.mul_le_mul (by omega) (by simp; omega)))
  have fn269 : l₀ * 8 ^ j * W * (64 * N) ≤ l * 8 ^ j * 64 * (W * N) :=
    le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (8 ^ j * 64 * (W * N)) hl) |>.trans_eq (by ring)
  refine ⟨And3, a3, Box.use (x2.mono (Nat.mul_le_mul fn269 (by simp; omega)) le_rfl
    (Nat.mul_le_mul fn269 (by simp; omega))) (pb Q' J' _ _ ?_ ?_ (by simpa using hτ') (by simp))⟩
  · refine Nat.le_of_mul_le_mul_left (le_trans ?_ hc) (by positivity)
    calc _ = 64 * l * (j + 1) * (2 ^ j * card Q') := by ring
      _ ≤ 64 * l * (j + 1) * (l * (j + 1) ^ 4 * W) := Nat.mul_le_mul_left _ (a2.trans (by gcongr))
      _ = _ := by ring
  · rw [mul_assoc _ 64]
    exact a1.trans (by gcongr)

end
end CoreLib.Counting.Pred28
