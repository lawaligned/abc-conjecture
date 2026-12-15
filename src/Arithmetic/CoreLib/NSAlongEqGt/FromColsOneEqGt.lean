module

public import Arithmetic.CoreLib.Closed.EqMapAddPullbackBotImports
public import Arithmetic.CoreLib.GaussianRealZeroOneRealAbs
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRel

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace CoreLib.NSAlongEqGt
open LatticeSystem LatticeSystem.Sub
universe u

section PP
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem along_eq_gt_le (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) : (U i).along (fun j => v j i) ≤ fn46 v U :=
  Finset.le_sup (f := fun i => (U i).along fun j => v j i) (Finset.mem_univ i)

theorem le230 (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : fn46 v U ≤ fn46 v V :=
  Finset.sup_mono_fun fun i _ => along_along _ (h i)

theorem along_le_pow (v : ρ → R) (U : M.Sub Unit) : U.along v ≤ U.pow ρ :=
  (Sub.map_le_map2 _ (pow_unit_eq2 U).ge).trans (pow_map_le_pow _ U)

theorem le_pow17 (v : Matrix ρ κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    fn46 v U ≤ V.pow ρ := Finset.sup_le fun i _ => (along_along _ (h i)).trans (along_le_pow _ V)

theorem fromCols_one_eq_gt [DecidableEq ρ] (v : Matrix ρ κ R) {U : κ ⊕ ρ → M.Sub Unit} {V : M.Sub Unit}
    (h : ∀ j, U (.inr j) = V) : fn46 (Matrix.fromCols v 1) U = fn46 v (fun i => U (.inl i)) ⊔ V.pow ρ := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (Finset.sup_le fun i _ => ?_) fun x hx => ?_)
  · rintro (i | j) -
    · exact (along_eq_gt_le v (fun i => U (.inl i)) i).trans le_sup_left
    · exact h j ▸ (along_le_pow _ _).trans le_sup_right
  · exact along_eq_gt_le (Matrix.fromCols v 1) U (.inl i)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun j _ => along_eq_gt_le (Matrix.fromCols v 1) U (.inr j)
      (mem_along_one_iff_exists_eq.2 ⟨x j, h j ▸ mem_one_iff_eq_gt_mem.1 hx j, funext fun j' => ?_⟩)
    simp [Matrix.one_apply, Pi.single_apply]
end PP

theorem rel_le_sum_rel {R : Type} [CommRing R] (M : LatticeSystemRelFintypeSubImp.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.toLatticeSystem.Sub Unit) {V : κ → M.toLatticeSystem.Sub Unit} {B : M.toLatticeSystem.Sub ρ}
    (h : ∀ i, (V i).along (fun j => v j i) ≤ B) : M.rel (fn46 v U) B ≤ ∑ i, M.rel (U i) (V i) := by
  classical
  unfold fn46
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [M.rel2 bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (le_self_add.trans (M.rel_add_rel_le_rel_add_rel _ _ B)).trans
      (add_le_add ((M.rel_le_rel3 _ (h i)).trans (M.rel_le_rel6 _ _ _)) ih)

theorem dimOf_eq_sub_dimOf_eq_le_sum {R : Type} [CommRing R] {M : FinSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, V i ≤ U i) :
    FinSystem.dimOf (M := M) (fn46 v U) - FinSystem.dimOf (M := M) (fn46 v V) ≤ ∑ i, (FinSystem.dimOf (U i) - FinSystem.dimOf (V i)) := by
  simp only [← FinSystem.rel_toReal_eq_dimOf (h _), ← FinSystem.rel_toReal_eq_dimOf (le230 v h)]
  rw [← ENNReal.toReal_sum fun i _ => FinSystem.rel_ne6 _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => FinSystem.rel_ne6 _ _)
    (rel_le_sum_rel M.toLatticeSystemRelFintypeSubImp v U (along_eq_gt_le v V))

section Closed
variable {T : Closed2} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem rel_powerOf_pow_ne2 (ho : S ≤ T.o.pow ρ) (φ : ℝ) : T.rel S (T.powerOf φ (T.o.pow ρ)) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (Closed2.powerOf_mem φ (T.mem_unit ρ))).2 (T.rel_le_rel7 ho _)

theorem le258 (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') (φ : ℝ) : T.fn87 S φ ≤ T.fn87 S' φ :=
  ENNReal.toReal_mono (rel_powerOf_pow_ne2 ho φ) (T.rel_le_rel7 le _)

theorem le228 (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') :
    T.fn262 (T.eq2 S) ≤ T.fn262 (T.eq2 S') := by
  refine le_of_tendsto_of_tendsto (Closed2.memAnd_and_le_and2 hS (le.trans ho)).2.2 (Closed2.memAnd_and_le_and2 hS' ho).2.2 ?_
  filter_upwards [eventually_ge_atTop 0] with φ hφ using div_le_div_of_nonneg_right (le258 ho le φ) hφ

theorem pow_eq_card2 : T.fn262 (T.eq2 (T.o.pow ρ)) = Fintype.card ρ := by
  rw [le_antisymm (Closed2.le221 Closed2.mem54 Closed2.memAnd_pow_pow.1 le_rfl) (Closed2.memAnd_and_le_and2 Closed2.mem54 le_rfl).2.1,
    Closed2.memAnd_pow_pow.2]

theorem monotoneOn_eq_gt_div (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) :
    MonotoneOn (fun φ => T.fn87 S φ / φ) (Set.Ioi 0) := fun φ hφ φ' hφ' h => by
  have zero : T.fn87 S 0 = 0 := by
    rw [Closed2.fn87, Closed2.powerOf_zero_eq2 Closed2.mem54, T.rel2 ho, ENNReal.toReal_zero]
  simpa only [zero, sub_zero] using (Closed2.convexOn hS ho).secant_mono Set.self_mem_Ici (le_of_lt hφ)
    (le_of_lt hφ') (ne_of_gt hφ) (ne_of_gt hφ') h

theorem sub_le_sum_sub (v : Matrix ρ κ ℤ) {U V : κ → T.Sub Unit} (hU : ∀ i, T.MemAndLe (U i)) (hV : ∀ i, T.MemAndLe (V i))
    (h : ∀ i, V i ≤ U i) :
    T.fn262 (T.eq2 (fn46 v U)) - T.fn262 (T.eq2 (fn46 v V)) ≤ ∑ i, (T.fn262 (U i) - T.fn262 (V i)) := by
  have o : ∀ {U : κ → T.Sub Unit}, (∀ i, T.MemAndLe (U i)) → fn46 v U ≤ T.o.pow ρ :=
    fun hU => le_pow17 v fun i => (hU i).2.1.trans (pow_unit_eq2 _).le
  have lim : ∀ {U : κ → T.Sub Unit}, (∀ i, T.MemAndLe (U i)) →
      Tendsto (fun φ => T.fn87 (fn46 v U) φ / φ) atTop (𝓝 (T.fn262 (T.eq2 (fn46 v U)))) :=
    fun hU => (Closed2.memAnd_and_le_and2 (Closed2.mem60 v fun i => (hU i).1) (o hU)).2.2
  refine le_of_tendsto ((lim hU).sub (lim hV)) ?_
  filter_upwards [eventually_gt_atTop 0] with φ hφ
  have nonneg : ∀ i, 0 ≤ φ * (T.fn262 (U i) - T.fn262 (V i)) := fun i => mul_nonneg hφ.le (sub_nonneg.2
    (ENNReal.toReal_mono (rel_powerOf_pow_ne2 (hU i).2.1 1) (T.rel_le_rel7 (h i) _)))
  have window : T.rel (fn46 v U) (T.window φ (fn46 v V)) ≤ ENNReal.ofReal (∑ i, φ * (T.fn262 (U i) - T.fn262 (V i))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => nonneg i]
    refine (rel_le_sum_rel T.toLatticeSystemRelFintypeSubImp v U (V := fun i => T.window φ (V i)) fun i => ?_).trans
      (Finset.sum_le_sum fun i _ => ?_)
    · have hC : T.o ∈ T.C Unit := pow_unit_eq2 T.o ▸ Closed2.mem54
      simp only [Closed2.window, Closed2.powerOf_pow_eq_powerOf φ hC, pow_unit_eq2]
      exact (LatticeSystem.Sub.map3 _ _ _).trans_le (sup_le_sup (along_eq_gt_le v V i) (along_le_pow _ _))
    · simpa only [inf_eq_right.2 (h i)] using (hU i).rel_window_le_ofReal_mul (hV i) hφ.le
  have fn103 := T.rel_le_rel_add_rel (fn46 v U) (T.window φ (fn46 v V)) (T.powerOf φ (T.o.pow ρ))
  rw [Closed2.window, T.rel_eq_rel8] at fn103
  have real := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, rel_powerOf_pow_ne2 (o hV) φ⟩)
    (fn103.trans (add_le_add window le_rfl))
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (rel_powerOf_pow_ne2 (o hV) φ),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => nonneg i), ← Finset.mul_sum] at real
  rw [← sub_div, div_le_iff₀' hφ, sub_le_iff_le_add]
  exact real
end Closed

end CoreLib.NSAlongEqGt
