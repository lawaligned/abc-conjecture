module

public import Arithmetic.CoreLib.ModularVal.SpreadEqAddSub

@[expose] public section

open Filter Topology
noncomputable section
namespace CoreLib

namespace ModularVal
variable {L L' L'' : Type*} [Lattice L] [ModularVal L] [Lattice L'] [ModularVal L'] [Lattice L''] [ModularVal L'']

theorem spread_le_spread2 {f : L → L'} (hf : Monotone f)
    (fn94 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) : spread (f a) (f b) ≤ spread a b :=
  (sub_le_sub (le79 (hf.le_map_sup a b)) (le79 (hf.map_inf_le a b))).trans (fn94 _ _ inf_le_sup)

theorem eq194 {s : Set L} (dense : ∀ a, a ∈ absExistsZero s) {f g : L → L'} (hf : ∀ a b, spread (f a) (f b) ≤ spread a b)
    (hg : ∀ a b, spread (g a) (g b) ≤ spread a b) (h : ∀ a ∈ s, f a = g a) (a : L) : f a = g a := by
  refine eq345 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (zero_le_spread2 _ _))
  obtain ⟨b, hb, hab⟩ := dense a (ε / 2) (half_pos hε)
  have h₁ := le_add18 (f a) (f b) (g a)
  have h₂ := hg a b
  rw [← h b hb, spread_eq_spread2] at h₂
  linarith [hf a b]

section Extend
variable {P : L → L' → Prop} (val_eq : ∀ {a a'}, P a a' → val a' = val a)
  (inf : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊓ b) (a' ⊓ b')) (dense : ∀ a, a ∈ absExistsZero {b | ∃ b', P b b'})
include val_eq inf

theorem spread_eq_spread {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : spread a' b' = spread a b := by
  rw [spread_eq_add_sub, spread_eq_add_sub, val_eq ha, val_eq hb, val_eq (inf ha hb)]

include dense

theorem spread_le_spread_of_exists (a : L) : ∃ c : L', ∀ x x', P x x' → spread c x' ≤ spread a x := by
  choose b hb imp2 using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := aux363 b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [spread_eq_spread val_eq inf (hb' m) (hb' n)]
    linarith [le_add18 (b m) a (b n), spread_eq_spread2 (b m) a, imp2 m, imp2 n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (spread a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  have e := spread_eq_spread val_eq inf (hb' n) hx
  linarith [le_add18 c (b' n) x', spread_eq_spread2 c (b' n), le_add18 (b n) a x, spread_eq_spread2 (b n) a, imp2 n]

theorem aux290 : ∃ f : L → L', (∀ a a', P a a' → f a = a') ∧ (∀ a, val (f a) = val a) ∧
    ∀ a b, f (a ⊓ b) = f a ⊓ f b := by
  choose f hf using spread_le_spread_of_exists val_eq inf dense
  have ext : ∀ a a', P a a' → f a = a' := fun a a' h =>
    eq345 (le_antisymm ((hf a a a' h).trans_eq (spread_eq_zero a)) (zero_le_spread2 _ _))
  have subLe : ∀ a b, spread (f a) (f b) ≤ spread a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, imp2⟩ := dense b (ε / 2) (half_pos hε)
    linarith [le_add18 (f a) x' (f b), spread_eq_spread2 x' (f b), hf a x x' hx, hf b x x' hx, le_add18 a b x]
  refine ⟨f, ext, fun a => ?_, fun a b => ?_⟩
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, imp2⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (abs_sub_abs_le3 (f a) x')
    have h₂ := abs_le.1 (abs_sub_abs_le3 a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  · refine eq194 dense (f := fun a => f (a ⊓ b)) (g := fun a => f a ⊓ f b)
      (fun _ _ => (subLe _ _).trans (spread_le_spread4 ..)) (fun _ _ => (spread_le_spread4 ..).trans (subLe _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [inf_comm a, inf_comm (f a)]
    refine eq194 dense (f := fun b => f (b ⊓ a)) (g := fun b => f b ⊓ f a)
      (fun _ _ => (subLe _ _).trans (spread_le_spread4 ..)) (fun _ _ => (spread_le_spread4 ..).trans (subLe _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (inf hb ha), ext _ _ ha, ext _ _ hb]
end Extend
end ModularVal

end CoreLib
