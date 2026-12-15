module

public import Arithmetic.CoreLib.ModularVal.SpreadLeSpread

@[expose] public section

open Filter Topology
noncomputable section
namespace CoreLib

namespace ModularVal
variable {L L' : Type*} [Lattice L] [ModularVal L] [Lattice L'] [ModularVal L']

theorem rel_le_spread2 (a b : L) : rel a b ≤ spread a b := by linarith [spread_eq_rel_add a b, zero_le_rel b a]

theorem rel_le_rel_add_spread_add_spread (a b a' b' : L) : rel a b ≤ rel a' b' + spread a a' + spread b b' := by
  linarith [rel_le_rel_add_rel a a' b, rel_le_rel_add_rel a' b' b, rel_le_spread2 a a', rel_le_spread2 b' b, spread_eq_spread2 b b']

section Extend
variable {P : L → L' → Prop} (short : ∀ {a a' b b'}, P a a' → P b b' → rel a' b' ≤ rel a b)
  (dense : ∀ a, a ∈ absExistsZero {b | ∃ b', P b b'})
include short

theorem spread_le_spread3 {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : spread a' b' ≤ spread a b := by
  rw [spread_eq_rel_add, spread_eq_rel_add]
  exact add_le_add (short ha hb) (short hb ha)

include dense

theorem spread_le_spread (a : L) : ∃ c : L', ∀ x x', P x x' → spread c x' ≤ spread a x := by
  choose b hb imp2 using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := aux363 b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    linarith [spread_le_spread3 short (hb' m) (hb' n), le_add18 (b m) a (b n), spread_eq_spread2 (b m) a, imp2 m, imp2 n,
      hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (spread a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [spread_le_spread3 short (hb' n) hx, le_add18 c (b' n) x', spread_eq_spread2 c (b' n), le_add18 (b n) a x,
    spread_eq_spread2 (b n) a, imp2 n]

theorem imp_eq_and_eq_of_exists (val_eq : ∀ {a a'}, P a a' → val a' = val a) :
    ∃ f : L →o L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  choose f hf using spread_le_spread short dense
  refine ⟨⟨f, fun a b hab => le161 (le_of_forall_pos_le_add fun ε hε => ?_)⟩, fun a a' h =>
    eq345 (le_antisymm ((hf a a a' h).trans_eq (spread_eq_zero a)) (zero_le_spread2 _ _)), fun a => ?_⟩
  · obtain ⟨x, ⟨x', hx⟩, imp2⟩ := dense a (ε / 4) (by positivity)
    obtain ⟨y, ⟨y', hy⟩, distFrobIterInv⟩ := dense b (ε / 4) (by positivity)
    linarith [rel_le_rel_add_spread_add_spread (f a) (f b) x' y', short hx hy, rel_le_rel_add_spread_add_spread x y a b, rel2 hab, hf a x x' hx,
      hf b y y' hy, spread_eq_spread2 x a, spread_eq_spread2 y b]
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, imp2⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (abs_sub_abs_le3 (f a) x')
    have h₂ := abs_le.1 (abs_sub_abs_le3 a x)
    change |val (f a) - val a| ≤ _
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
end Extend

theorem le134 {s : Set L} (dense : ∀ a, a ∈ absExistsZero s) {f : L → ℝ} {c : ℝ}
    (hf : ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ b, spread a b < δ → f a ≤ f b + ε) (h : ∀ a ∈ s, f a ≤ c) (a : L) : f a ≤ c :=
  le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨δ, hδ, imp2⟩ := hf a ε hε
    obtain ⟨b, hb, hab⟩ := dense a δ hδ
    linarith [imp2 b hab, h b hb]

end ModularVal

namespace ValLattice
variable {L L' : Type*} [ValLattice L] [ValLattice L']

theorem eq392 {f : L → L'} (hf : Monotone f) (fn94 : ∀ a, val (f a) = val a) {x a b : L} (ha : a ≤ x) (hb : b ≤ x)
    (sum : val x ≤ val a + val b) (ind : Disjoint (f a) (f b)) : f x = f a ⊔ f b := by
  refine (ModularVal.eq179 (sup_le (hf ha) (hf hb)) ?_).symm
  have := ModularVal.modular (f a) (f b)
  rw [ind.eq_bot, val_bot, fn94, fn94] at this
  rw [fn94]
  linarith

end ValLattice

end CoreLib
