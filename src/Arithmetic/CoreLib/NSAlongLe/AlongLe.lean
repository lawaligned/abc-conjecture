module

public import Arithmetic.CoreLib.Closed.AlongUnitEqGtOneEq
public import Arithmetic.CoreLib.GaussianRealZeroOneRealAbs
import Arithmetic.CoreLib.NSAddEqAdd.RelPowerOfPowEqRelWindowAdd
import Arithmetic.CoreLib.NSAlongEqGt.FromColsOneEqGt

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace CoreLib.NSAlongLe
open Closed2 LatticeSystem.Sub

variable {T : Closed2} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem mem_unit : T.o ∈ T.C Unit := LatticeSystem.Sub.pow_unit_eq2 T.o ▸ mem54

omit [Fintype ρ] in
theorem existsEq [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : ExistsEqOne v) : ExistsEq v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]

theorem powerOf_along_eq_powerOf_along (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (hU : U ∈ T.C Unit) :
    T.powerOf t (U.along v) = (T.powerOf t U).along v := powerOf_map_eq_powerOf_map t _ hU

theorem le255 (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') : T.eq2 S ≤ T.eq2 S' :=
  le221 hS (memAnd_and_le_and2 hS' ho).1 (le.trans (memAnd_and_le_and2 hS' ho).2.1)

theorem eq347 (h : T.MemAndLe S) : T.eq2 S = S := le_antisymm (le221 h.1 h le_rfl) (memAnd_and_le_and2 h.1 h.2.1).2.1

theorem div_le3 (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) {φ : ℝ} (hφ : 0 < φ) :
    T.fn87 S φ / φ ≤ T.fn262 (T.eq2 S) := by
  obtain ⟨pure, le, -⟩ := memAnd_and_le_and2 hS ho
  rw [div_le_iff₀' hφ, ← (eq_mul_of_memAnd_iff pure.1 pure.2.1).1 pure φ hφ.le]
  exact NSAddEqAdd2.le258 pure.2.1 le hφ.le

theorem le_card (ho : S ≤ T.o.pow ρ) : T.fn262 S ≤ Fintype.card ρ :=
  (NSAddEqAdd2.le258 le_rfl ho zero_le_one).trans_eq memAnd_pow_pow.2

variable {v : Matrix ρ κ ℤ} {U : κ → T.Sub Unit} (hU : ∀ i, T.MemAndLe (U i))
include hU

theorem le_pow24 : fn46 v U ≤ T.o.pow ρ := NSAlongEqGt.le_pow17 v fun i => (hU i).2.1.trans (LatticeSystem.Sub.pow_unit_eq2 _).le

theorem le_sum3 : T.fn262 (T.eq2 (fn46 v U)) ≤ ∑ i, T.fn262 (U i) := by
  have h := NSAlongEqGt.sub_le_sum_sub v hU (fun _ => memAnd_bot_sub_bot_sub.1) fun _ => bot_le
  have e : fn46 v (fun _ => (⊥ : T.Sub Unit)) = ⊥ :=
    le_bot_iff.1 ((NSAlongEqGt.le_pow17 v fun _ => le_rfl).trans LatticeSystem.Sub.bot_sub_unit_pow.le)
  simpa only [e, eq347 memAnd_bot_sub_bot_sub.1, memAnd_bot_sub_bot_sub.2, sub_zero] using h

theorem sum_le_div [DecidableEq ρ] {c : ρ → κ} (hc : ∀ j j', v j' (c j) = if j' = j then 1 else 0) {φ : ℝ}
    (hφ : 0 < φ) : ∑ j, T.fn262 (U (c j)) ≤ T.fn87 (fn46 v U) φ / φ := by
  have nonneg : ∀ i, 0 ≤ φ * (1 - T.fn262 (U i)) := fun i =>
    mul_nonneg hφ.le (sub_nonneg.2 (by simpa using le_card (hU i).2.1))
  have window : T.rel (T.o.pow ρ) (T.window φ (fn46 v U)) ≤ ENNReal.ofReal (∑ j, φ * (1 - T.fn262 (U (c j)))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => nonneg _, ← eq_gt_one_eq_pow]
    refine (NSAlongEqGt.rel_le_sum_rel T.toLatticeSystemRelFintypeSubImp 1 _ (V := fun j => T.window φ (U (c j))) fun j => ?_).trans
      (Finset.sum_le_sum fun j _ => ?_)
    · simp only [Closed2.window, powerOf_pow_eq_powerOf φ mem_unit, LatticeSystem.Sub.pow_unit_eq2]
      refine (LatticeSystem.Sub.map3 _ _ _).trans_le (sup_le_sup ?_ (NSAlongEqGt.along_le_pow _ _))
      simpa only [hc, Matrix.one_apply, along] using NSAlongEqGt.along_eq_gt_le v U (c j)
    · have h := memAnd_pow_pow.1.rel_window_le_ofReal_mul (hU (c j)) hφ.le
      rwa [inf_eq_right.2 (hU _).2.1, memAnd_pow_pow.2, LatticeSystem.Sub.pow_unit_eq2, Fintype.card_unit, Nat.cast_one] at h
  have split := NSAddEqAdd2.rel_powerOf_pow_eq_rel_window_add (le_pow24 (v := v) hU) φ
  rw [NSAddEqAdd2.rel_pow_powerOf_pow hφ.le, ← NSAddEqAdd2.ofReal_eq_rel (le_pow24 hU) hφ.le] at split
  have real := split.le.trans (add_le_add window le_rfl)
  rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => nonneg _) (NSAddEqAdd2.zero_le63 _ _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg fun j _ => nonneg _) (NSAddEqAdd2.zero_le63 _ _)),
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_one] at real
  rw [le_div_iff₀' hφ]
  linarith

omit hU in
theorem along_le {A : ℝ → T.Sub Unit} (hA : ∀ b, A b ∈ T.C Unit) {U : T.Sub Unit}
    (h : T.MemAndMem2 (Set.range fun b => T.powerOf (-b) (A b)) U) (w : ρ → ℤ) (hS : S ∈ T.C ρ)
    (le : ∀ b, T.powerOf (-b) ((A b).along w) ≤ S) : U.along w ≤ S := by
  refine map_le_iff_le_pullback.2 ((h.2.2 _ (T.field52 _ U h.1 S hS) (Set.forall_mem_range.2 fun b => ?_)).trans inf_le_right)
  exact le_inf (h.2.1 _ ⟨b, rfl⟩) (map_le_iff_le_pullback.1 ((powerOf_along_eq_powerOf_along (-b) w (hA b)).ge.trans (le b)))

end CoreLib.NSAlongLe
