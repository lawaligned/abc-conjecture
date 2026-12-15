module

public import Arithmetic.CoreLib.Closed.EqMapAddPullbackBotImports
public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.RelEqRel

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace LatticeSystem.Sub
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem along_unit_eq_gt (q : R) (U : M.Sub Unit) : U.along (fun _ : Unit => q) = U.map (q • (1 : Matrix Unit Unit R)) := by
  rw [along]
  congr 1
  ext
  simp
theorem along_unit_eq_gt_one_eq (U : M.Sub Unit) : U.along (fun _ : Unit => 1) = U := by rw [along_unit_eq_gt, one_smul, map_one_matrix_eq]
theorem eq_false_along_eq (v : Matrix ρ Bool R) (U : Bool → M.Sub Unit) :
    fn46 v U = (U false).along (fun j => v j false) ⊔ (U true).along fun j => v j true := by
  simp [fn46, sup_comm]
theorem one_matrix_unit_eq (U : M.Sub Unit) : fn46 (1 : Matrix Unit Unit R) (fun _ => U) = U := by
  simpa [fn46] using along_unit_eq_gt_one_eq U
theorem fromCols_eq (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    fn46 (fromCols v v') (Sum.elim U U') = fn46 v U ⊔ fn46 v' U' := by
  simp only [fn46, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
theorem eq_gt_one_eq_pow [DecidableEq ρ] (U : M.Sub Unit) : fn46 (1 : Matrix ρ ρ R) (fun _ => U) = U.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) fun x hx => ?_
  · exact (map_le_map2 _ (pow_unit_eq2 U).ge).trans (pow_map_le_pow _ U)
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine (Finset.le_sup (f := fun i => along (fun j => (1 : Matrix ρ ρ R) j i) U) (Finset.mem_univ i) :) ?_
    refine mem_along_one_iff_exists_eq.2 ⟨x i, mem_one_iff_eq_gt_mem.1 hx i, funext fun j => ?_⟩
    simp [one_apply, Pi.single_apply]
end LatticeSystem.Sub

theorem AbsGenUnit.eval_eq_eval2 {R : Type} [CommRing R] {A B : Type} {M : LatticeSystem.{u} R} {U : A → M.Sub Unit}
    {V : B → M.Sub Unit} (h : ∀ a, ∃ e : AbsGenUnit R B Unit, e.eval V = U a) {ι : Type} [Fintype ι] (e : AbsGenUnit R A ι) :
    ∃ e' : AbsGenUnit R B ι, e'.eval V = e.eval U := by
  induction e with
  | gen a => exact h a
  | oplus _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.oplus b, by simp only [AbsGenUnit.eval, ha, hb]⟩
  | map t ht _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨a.map t ht, by simp only [AbsGenUnit.eval, ha]⟩
  | fn60 t _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a.fn60 t b, by simp only [AbsGenUnit.eval, ha, hb]⟩

theorem AbsGenUnit.eq481 {R : Type} [CommRing R] {A : Type} {M : LatticeSystem.{u} R} (U : A → M.Sub Unit) (a b : A) :
    ∃ e : AbsGenUnit R A Unit, e.eval U = U a ⊔ U b := by
  refine ⟨((AbsGenUnit.gen a).oplus (.gen b)).map (fromCols 1 1) ⟨fromRows 1 0, fun _ _ => ?_⟩, ?_⟩
  · simp [fromCols_mul_fromRows]
  · simp only [AbsGenUnit.eval, LatticeSystem.Sub.oplus_map_fromCols_eq, LatticeSystem.Sub.map_one_matrix_eq]

namespace Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem rel_ne3 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel S S' ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.rel_le_rel_add_rel S _ S')

theorem rel_toReal_eq_rel (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    (T.rel S S').toReal = T.toSubUnitFintype.fn269 (S ⊔ S') - T.toSubUnitFintype.fn269 S' := by
  rw [← eq_sub4 ((T.L ι).sup_mem hS hS') hS', fn248, T.rel_eq_rel8, T.rel2 le_sup_right]
  simp

theorem eq324 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S ≤ S')
    (h : T.toSubUnitFintype.fn269 S' ≤ T.toSubUnitFintype.fn269 S) : S = S' := by
  by_contra h6
  exact (T.toSubUnitFintype.strictMono_eq_gt_one ι (show (⟨S, hS⟩ : T.L ι) < ⟨S', hS'⟩ from le.lt_of_ne h6)).not_ge h

theorem window_mem3 (φ : ℝ) (hS : S ∈ T.C ι) : T.window φ S ∈ T.L ι := T.fintypeMemPowerOfPowMem φ S hS
theorem window_mem2 (φ : ℝ) (hS : S ∈ T.C ι) : T.window φ S ∈ T.C ι := T.fintypeLe ι (window_mem3 φ hS)
theorem le_window (φ : ℝ) (S : T.Sub ι) : S ≤ T.window φ S := le_sup_left
theorem window_le_window {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.window φ' S ≤ T.window φ S :=
  sup_le_sup_left (powerOf_le_powerOf2 h mem54) S

theorem mem45 (hS : S ∈ T.C ι) {c : ℝ} (h : ∀ φ, c ≤ T.toSubUnitFintype.fn269 (T.window φ S)) : S ∈ T.L ι := by
  rw [mem_iff_rel_pow hS, T.field63 _ mem54 S hS]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (T.toSubUnitFintype.fn269 (T.window 0 S) - c)) ENNReal.ofReal_ne_top
    (iSup_le fun φ => ?_)
  have le : T.window φ S ≤ T.window 0 S := window_le_window φ.cast_nonneg S
  have e : T.o.pow ι ⊔ S ⊔ T.powerOf φ (T.o.pow ι) ≤ T.window 0 S :=
    sup_le (sup_le (le_sup_of_le_right (powerOf_zero_eq2 mem54).ge) le_sup_left) (le_sup_right.trans le)
  refine (T.rel_le_rel7 e _).trans ?_
  have h₀ := window_mem3 0 hS
  have h₁ := window_mem3 φ hS
  refine (ENNReal.le_ofReal_iff_toReal_le (rel_ne3 h₀ h₁) (sub_nonneg.2 (h 0))).2 ?_
  refine (rel_toReal_eq_rel h₀ h₁).trans_le ?_
  rw [sup_eq_left.2 le]
  linarith [h φ]
end Closed2

end CoreLib
