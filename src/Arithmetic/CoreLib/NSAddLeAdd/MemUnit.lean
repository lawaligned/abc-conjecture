module

public import Arithmetic.CoreLib.Closed.EqMapAddPullbackBotImports
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRel

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace CoreLib.NSAddLeAdd2
open LatticeSystem LatticeSystem.Sub Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.toLatticeSystem.Sub ι} {n : T.toLatticeSystem.Sub Unit}

theorem eq_zero89 (X : T.toLatticeSystem.Sub ι) : T.fn248 X X = 0 := sub_self _

theorem eq_sub_rel_toReal (h : X ≤ Y) : T.fn248 X Y = -(T.rel Y X).toReal := by
  rw [fn248, T.rel2 h, ENNReal.toReal_zero, zero_sub]

theorem eq_rel_toReal (h : Y ≤ X) : T.fn248 X Y = (T.rel X Y).toReal := by
  rw [fn248, T.rel2 h, ENNReal.toReal_zero, sub_zero]

theorem le198 (h : X ≤ Y) (hX : T.rel S X ≠ ∞) (hY : T.rel Y S ≠ ∞) : T.fn248 X S ≤ T.fn248 Y S :=
  sub_le_sub (ENNReal.toReal_mono hY (T.rel_le_rel7 h S)) (ENNReal.toReal_mono hX (T.rel_le_rel3 S h))

theorem rel_ne4 {Z : T.toLatticeSystem.Sub ι} (h : T.rel X Y ≠ ∞) (h' : T.rel Y Z ≠ ∞) : T.rel X Z ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.rel_le_rel_add_rel X Y Z)

theorem rel_ne6 (hX : X ∈ T.C ι) (hY : Y ∈ T.L ι) : T.rel X Y ≠ ∞ :=
  rel_ne4 (rel_ne9 hX) (T.fin Y hY).2

theorem mem_unit7 : T.o ∈ T.L Unit := LatticeSystem.Sub.pow_unit_eq2 T.o ▸ T.mem_unit Unit

theorem zero_le38 (S : T.toLatticeSystem.Sub ι) : 0 ≤ T.fn262 S := ENNReal.toReal_nonneg

theorem le234 (hS' : T.MemAndLe S') (h : S ≤ S') : T.fn262 S ≤ T.fn262 S' :=
  ENNReal.toReal_mono (rel_ne6 hS'.1 (powerOf_mem 1 (T.mem_unit ι))) (T.rel_le_rel7 h _)

theorem eq331 (hS : T.MemAndLe S) : T.eq2 S = S :=
  le_antisymm (le221 hS.1 hS le_rfl) (memAnd_and_le_and2 hS.1 hS.2.1).2.1

theorem powerOf_powerOf_eq_powerOf (hS : T.MemAndLe S) {r s : ℝ} (h : r ≤ s) : T.powerOf r S ⊓ T.powerOf s (T.o.pow ι) = T.powerOf s S := by
  have e : s = r + (s - r) := by ring
  rw [e, powerOf_add_powerOf _ _ hS.1, powerOf_add_powerOf _ _ mem54, ← powerOf_eq_powerOf2 r hS.1 (T.fintypeMemPowerOf _ _ mem54), hS.2.2 _ (sub_nonneg.2 h)]

theorem rel_powerOf_eq_ofReal_sub_mul (hS : T.MemAndLe S) (r s : ℝ) :
    T.rel (T.powerOf r S) (T.powerOf s S) = ENNReal.ofReal ((s - r) * T.fn262 S) := by
  rcases le_total r s with h | h
  · have e : s = r + (s - r) := by ring
    rw [← hS.rel_powerOf_eq (sub_nonneg.2 h), ← rel_powerOf_eq r hS.1 (T.fintypeMemPowerOf _ _ hS.1), ← powerOf_add_powerOf _ _ hS.1, ← e]
  · rw [T.rel2 (powerOf_le_powerOf2 h hS.1), ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (zero_le38 S))]

theorem rel_powerOf_eq_ofReal2 (hS : T.MemAndLe S) (r : ℝ) : T.rel (T.powerOf r S) S = ENNReal.ofReal (-r * T.fn262 S) := by
  simpa only [powerOf_zero_eq2 hS.1, zero_sub] using rel_powerOf_eq_ofReal_sub_mul hS r 0

theorem rel_powerOf_eq_ofReal3 (hS : T.MemAndLe S) (r : ℝ) : T.rel S (T.powerOf r S) = ENNReal.ofReal (r * T.fn262 S) := by
  simpa only [powerOf_zero_eq2 hS.1, sub_zero] using rel_powerOf_eq_ofReal_sub_mul hS 0 r

theorem powerOf_sub_eq_mul (hS : T.MemAndLe S) (φ : ℝ) : T.fn248 (T.powerOf (-φ) S) S = φ * T.fn262 S := by
  rw [fn248, rel_powerOf_eq_ofReal2, rel_powerOf_eq_ofReal3, neg_neg, neg_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  · exact max_zero_sub_max_neg_zero_eq_self _
  all_goals exact hS

theorem add_le_add14 {S'' : T.toLatticeSystem.Sub ι} (hS : T.MemAndLe S) (hS' : T.MemAndLe S') (hS'' : T.MemAndLe S'') (h : S ⊔ S' ≤ S'') :
    T.fn262 S + T.fn262 S' ≤ T.fn262 S'' + T.fn262 (S ⊓ S') := by
  have e := add_eq_add22 hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [eq331 hS, eq331 hS', eq331 (hS.aux41 hS')] at e
  linarith [le234 hS'' (le221 ((T.C ι).sup_mem hS.1 hS'.1) hS'' h)]

theorem le_pullback_bot_add (t : Matrix κ ι ℤ) {B : T.toLatticeSystem.Sub κ} (hS : T.MemAndLe S) (hK : T.MemAndLe (S ⊓ pullback t ⊥))
    (hB : T.MemAndLe B) (h : S.map t ≤ B) : T.fn262 S ≤ T.fn262 (S ⊓ pullback t ⊥) + T.fn262 B := by
  have e := eq_map_add_pullback_bot t hS.1 hS.2.1
  rw [eq331 hS, eq331 hK] at e
  linarith [le234 hB (le221 (T.fintypeMatrixMemMapMem t S hS.1) hB h)]

theorem rel_powerOf_pow_ne3 (hS : T.MemAndLe S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel (T.powerOf φ S) (n.pow ι) ≠ ∞ :=
  rel_ne6 (T.fintypeMemPowerOf φ S hS.1) (pow_mem5 hn)

theorem rel_powerOf_pow_powerOf (hS : T.MemAndLe S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel (T.powerOf φ S) (n.pow ι ⊓ T.powerOf φ S) ≠ ∞ := by
  rw [inf_comm, T.fintypeSubRelEqRel]
  exact rel_powerOf_pow_ne3 hS hn φ

theorem rel_ne7 (hS : T.MemAndLe S) {φ : ℝ} (h : X ≤ T.powerOf φ S) : T.rel X S ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.rel_le_rel7 h S).trans (rel_powerOf_eq_ofReal2 hS φ).le)

theorem rel_pow_powerOf_ne (hS : T.MemAndLe S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel S (n.pow ι ⊓ T.powerOf φ S) ≠ ∞ :=
  rel_ne4 ((rel_powerOf_eq_ofReal3 hS φ).trans_ne ENNReal.ofReal_ne_top) (rel_powerOf_pow_powerOf hS hn φ)

theorem pow_powerOf_sub_eq (hS : T.MemAndLe S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.fn248 (n.pow ι ⊓ T.powerOf (-φ) S) S =
    φ * T.fn262 S - (T.rel (T.powerOf (-φ) S) (n.pow ι)).toReal := by
  rw [eq_add7 (S' := T.powerOf (-φ) S) ((T.rel2 inf_le_right).trans_ne ENNReal.zero_ne_top)
    (rel_powerOf_pow_powerOf hS hn _) (rel_ne7 hS le_rfl)
    ((rel_powerOf_eq_ofReal3 hS _).trans_ne ENNReal.ofReal_ne_top), powerOf_sub_eq_mul hS, eq_sub_rel_toReal inf_le_right, inf_comm, T.fintypeSubRelEqRel]
  ring

theorem pow_powerOf_sub_le (hS : T.MemAndLe S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : 0 ≤ φ) :
    T.fn248 (n.pow ι ⊓ T.powerOf (-φ) S) S ≤ (T.rel (n.pow ι) (T.o.pow ι)).toReal := by
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono (T.fin _ (pow_mem5 hn)).1 ?_)
  have e := powerOf_powerOf_eq_powerOf hS (neg_nonpos.2 h)
  rw [powerOf_zero_eq2 mem54, powerOf_zero_eq2 hS.1] at e
  calc T.rel (n.pow ι ⊓ T.powerOf (-φ) S) S ≤ T.rel (n.pow ι ⊓ T.powerOf (-φ) S) (n.pow ι ⊓ T.powerOf (-φ) S ⊓ T.o.pow ι) :=
        T.rel_le_rel3 _ ((inf_le_inf_right _ inf_le_right).trans e.le)
    _ ≤ T.rel (n.pow ι) (T.o.pow ι) := (T.fintypeSubRelEqRel _ _).trans_le (T.rel_le_rel7 inf_le_left _)

theorem zero_eq_zero11 (hS : T.MemAndLe S) {φ ψ : ℝ} (h : n ≤ T.powerOf (-φ) T.o) (hψ : φ ≤ ψ) :
    n.pow ι ⊓ T.powerOf (-ψ) S = n.pow ι ⊓ T.powerOf (-φ) S := by
  have hn : n.pow ι ≤ T.powerOf (-φ) (T.o.pow ι) := by
    rw [powerOf_pow_eq_powerOf _ (T.fintypeLe _ mem_unit7)]
    exact pow_le_pow9 h
  rw [← powerOf_powerOf_eq_powerOf hS (neg_le_neg hψ), ← inf_assoc, inf_right_comm, inf_eq_left.2 hn]

theorem zero_le49 {φ : ℝ} (h : T.powerOf φ T.o ≤ T.powerOf (-φ) T.o) : 0 ≤ φ := by
  have := (T.toSubUnitFintype.strictMono_eq_gt_one Unit).monotone
    (show (⟨_, powerOf_mem φ mem_unit7⟩ : T.L Unit) ≤ ⟨_, powerOf_mem (-φ) mem_unit7⟩ from h)
  simp only [powerOf_eq_sub_mul _ mem_unit7, Fintype.card_unit, Nat.cast_one] at this
  linarith

theorem rel_powerOf_sub_pow (hS : T.MemAndLe S) (hS' : T.MemAndLe S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.powerOf φ T.o ≤ n) : T.rel (T.powerOf (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.fn262 S' - T.fn262 S)) + T.rel (T.powerOf (-φ) S) (n.pow ι) := by
  have ho : T.powerOf φ (T.o.pow ι) ≤ n.pow ι := by
    rw [powerOf_pow_eq_powerOf _ (T.fintypeLe _ mem_unit7)]
    exact pow_le_pow9 hn
  refine (T.rel_le_rel_add_rel _ (T.powerOf (-φ) S ⊔ n.pow ι) _).trans (add_le_add ?_ (T.rel_eq_rel8 _ _).le)
  have hw := hS'.rel_window_le_ofReal_mul hS (by positivity : 0 ≤ 2 * φ)
  rw [inf_eq_right.2 h, window, ← rel_powerOf_eq (-φ) hS'.1 ((T.C ι).sup_mem hS.1 (T.fintypeMemPowerOf _ _ mem54)),
    powerOf_eq_powerOf _ hS.1 (T.fintypeMemPowerOf _ _ mem54), ← powerOf_add_powerOf _ _ mem54, show -φ + 2 * φ = φ by ring] at hw
  exact (T.rel_le_rel3 _ (sup_le_sup_left ho _)).trans hw

end CoreLib.NSAddLeAdd2
