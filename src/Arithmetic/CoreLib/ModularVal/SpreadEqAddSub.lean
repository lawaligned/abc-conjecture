module

public import Arithmetic.CoreLib.ModularVal.ZeroLeRel

@[expose] public section

noncomputable section
namespace CoreLib

namespace ModularVal
variable {L : Type*} [Lattice L] [ModularVal L]

theorem le212 {a b : L} (h : a ≤ b) : val a ≤ val b := ModularVal.strict.monotone h

theorem spread_eq_add_sub (a b : L) : spread a b = val a + val b - 2 * val (a ⊓ b) := by
  have := ModularVal.modular a b
  rw [spread]; linarith

theorem zero_le_spread (a b : L) : 0 ≤ spread a b :=
  sub_nonneg.2 (le212 (inf_le_left.trans le_sup_left))

theorem abs_sub_abs_le2 (a b : L) : |val a - val b| ≤ spread a b := by
  have h₁ := le212 (inf_le_left : a ⊓ b ≤ a)
  have h₂ := le212 (inf_le_right : a ⊓ b ≤ b)
  rw [spread_eq_add_sub, abs_le]
  constructor <;> linarith

theorem spread_add_spread_le (a b c : L) : spread (a ⊔ c) (b ⊔ c) + spread (a ⊓ c) (b ⊓ c) ≤ spread a b := by
  have h₁ : val ((a ⊓ b) ⊔ c) ≤ val ((a ⊔ c) ⊓ (b ⊔ c)) :=
    le212 (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c))
  have h₂ : val ((a ⊓ c) ⊔ (b ⊓ c)) ≤ val ((a ⊔ b) ⊓ c) :=
    le212 (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right))
  have h₃ := ModularVal.modular (a ⊔ b) c
  have h₄ := ModularVal.modular (a ⊓ b) c
  rw [spread, spread, spread, ← sup_sup_distrib_right, ← inf_inf_distrib_right]
  linarith

theorem spread_add_spread_le_spread_add_spread (a b a' b' : L) :
    spread (a ⊔ a') (b ⊔ b') + spread (a ⊓ a') (b ⊓ b') ≤ spread a b + spread a' b' := by
  have h₁ := spread_add_spread_le a b a'
  have h₂ := spread_add_spread_le a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h₂
  have h₃ := le_add18 (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have h₄ := le_add18 (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith

theorem abs_sub_abs_le_spread (u a b : L) : |val (u ⊓ a) - val (u ⊓ b)| ≤ spread a b := by
  have h₁ := spread_add_spread_le a b u
  have h₂ := zero_le_spread (a ⊔ u) (b ⊔ u)
  have h₃ := abs_sub_abs_le2 (a ⊓ u) (b ⊓ u)
  rw [inf_comm u a, inf_comm u b]
  linarith

theorem add_le_add9 (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h₁ := ModularVal.modular (u ⊓ a) (u ⊓ b)
  have h₂ : val ((u ⊓ a) ⊔ (u ⊓ b)) ≤ val (u ⊓ (a ⊔ b)) := le212 le_inf_sup
  rw [← inf_inf_distrib_left] at h₁
  linarith

theorem sub_le_sub4 (u : L) {a b : L} (h : a ≤ b) : val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h₁ := abs_sub_abs_le_spread u a b
  rw [spread_eq_sub h, abs_sub_comm] at h₁
  exact (le_abs_self _).trans h₁

end ModularVal

namespace ValLattice
variable {L : Type*} [ValLattice L]

theorem eq_bot10 {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (ModularVal.eq179 bot_le (h.trans_eq ValLattice.val_bot.symm)).symm

theorem eq_top8 {a : L} (h : totalOf L ≤ val a) : a = ⊤ := ModularVal.eq179 le_top h

end ValLattice
end CoreLib
