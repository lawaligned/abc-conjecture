module

public import Arithmetic.CoreLib.ProjLine.EqEqPtMatrixSmul
import Arithmetic.CoreLib.ProjLine.IsLUB
import Arithmetic.CoreLib.ModularVal.SpreadEqAddSub

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] [Infinite K] {Λ : Struct34 K} {M : FinSystem.{0} K}

namespace Pred36
theorem isLUB5 (S : Set (Pred36 Λ M)) : ∃ b, IsLUB S b := NSAddEqAdd.isLUB3 S
instance : SupSet (Pred36 Λ M) := ⟨fun S => (isLUB5 S).choose⟩
instance : CompleteLattice (Pred36 Λ M) := completeLatticeOfSup _ fun S => (isLUB5 S).choose_spec
theorem add_eq_add18 (x y : Pred36 Λ M) : fn262 (x ⊔ y) + fn262 (x ⊓ y) = fn262 x + fn262 y :=
  NSAddEqAdd.add_eq_add18 isLUB_pair isGLB_pair
set_option linter.unusedSectionVars false in
theorem strictMono_pred_imp : StrictMono (fn262 : Pred36 Λ M → ℝ) := NSAddEqAdd.strictMono_pred_imp
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem le_and_tendsto_eq_gt_atTop (a : ℕ → Pred36 Λ M) (h : Monotone a) (hb : BddAbove (Set.range fun n => fn262 (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => fn262 (a n)) atTop (𝓝 (fn262 b)) := NSAddEqAdd.le_and_tendsto_eq_gt_atTop a h
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem le_and_tendsto_eq_gt_atTop2 (a : ℕ → Pred36 Λ M) (h : Antitone a) (hb : BddBelow (Set.range fun n => fn262 (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => fn262 (a n)) atTop (𝓝 (fn262 b)) := NSAddEqAdd.le_and_tendsto_eq_gt_atTop2 a h
private theorem bot_pred_one_eq_bot (s : OnePoint K) : (⊥ : Pred36 Λ M).1 s = ⊥ :=
  le_bot_iff.1 ((bot_le : (⊥ : Pred36 Λ M) ≤ ⟨_, NSAddEqAdd.gtZero_eq_gt3 ⊥⟩) s)
theorem bot_eq_zero : fn262 (⊥ : Pred36 Λ M) = 0 := by rw [fn262, bot_pred_one_eq_bot, FinSystem.dimOf_bot_sub_eq]
instance : ValLattice (Pred36 Λ M) where
  val := fn262
  modular := add_eq_add18
  strict := strictMono_pred_imp
  up := le_and_tendsto_eq_gt_atTop
  down := le_and_tendsto_eq_gt_atTop2
  val_bot := bot_eq_zero

theorem eq66 (s : OnePoint K) (x : Pred36 Λ M) : val (x.1 s) = val x := NSAddEqAdd.eq66 x s
theorem top_pred_one_eq (s : OnePoint K) : (⊤ : Pred36 Λ M).1 s = ⊤ :=
  top_le_iff.1 (le_top (α := Pred36 Λ M) (a := ⟨_, NSAddEqAdd.gtZero_eq_gt3 ⊤⟩) s)
theorem bot_pred_one_eq (s : OnePoint K) : (⊥ : Pred36 Λ M).1 s = ⊥ := bot_pred_one_eq_bot s
theorem totalOf_eq : totalOf (Pred36 Λ M) = M.totalOf := congrArg FinSystem.dimOf (top_pred_one_eq OnePoint.infty)
def ev (s : OnePoint K) : Pred36 Λ M →o M.Sub Unit := ⟨fun x => x.1 s, fun _ _ h => h s⟩
theorem tendsto_eq_gt5 (x y : Pred36 Λ M) : Tendsto (fun s => val (x.1 s ⊓ y.1 s)) cofinite (𝓝 (val (x ⊓ y))) :=
  NSAddEqAdd.tendsto_eq_gt_cofinite (NSAddEqAdd.tendsto_eq_gt_spread_one_cofinite_zero isGLB_pair)
theorem spread_le_iff_spread (x y : Pred36 Λ M) (ε : ℝ) : ModularVal.spread x y ≤ ε ↔ ∀ s, ModularVal.spread (x.1 s) (y.1 s) ≤ ε := by
  refine ⟨fun h s => (ModularVal.spread_le_spread5 (ev s).monotone (eq66 s) x y).trans h, fun h => ?_⟩
  simp only [ModularVal.spread_eq_add_sub, eq66] at h ⊢
  exact le_of_tendsto' (((tendsto_eq_gt5 x y).const_mul 2).const_sub (val x + val y)) h
theorem gen_eq3 (f : ℕ) (𝔟 : SatIsSaturatedNamespace M) (h : 𝔟.BddAboveRangeEq) : val (gen Λ f 𝔟 h) = 𝔟.fn262 := NSAddEqAdd.eq333 𝔟 f _
theorem gen_aux_eq_gen (f : ℕ) {𝔟 s3 : SatIsSaturatedNamespace M} (h : 𝔟.BddAboveRangeEq) (h' : s3.BddAboveRangeEq) :
    gen Λ f (𝔟.aux41 s3) (h.aux41 h') = gen Λ f 𝔟 h ⊓ gen Λ f s3 h' :=
  IsGLB.unique (NSAddEqAdd.isGLB (x := gen Λ f 𝔟 h) (y := gen Λ f s3 h') (NSAddEqAdd.tendsto_eq_gt_spread_aux_cofinite_zero h h' f)) isGLB_pair
theorem gen_eq_gen (f : ℕ) {𝔟 s3 : SatIsSaturatedNamespace M} (h : 𝔟.BddAboveRangeEq) (h' : s3.BddAboveRangeEq) :
    gen Λ f (𝔟.fn251 s3) (h.fn251 h') = gen Λ f 𝔟 h ⊔ gen Λ f s3 h' :=
  IsLUB.unique (NSAddEqAdd.isLUB4 (x := gen Λ f 𝔟 h) (y := gen Λ f s3 h') (NSAddEqAdd.tendsto_eq_gt_spread_cofinite_zero h h' f)) isLUB_pair
set_option linter.unusedSectionVars false in
theorem gen_add_one_pull (f : ℕ) {𝔟 : SatIsSaturatedNamespace M} (h : 𝔟.BddAboveRangeEq) :
    gen Λ (f + 1) (𝔟.pull Λ) ((𝔟.pull_eq3 Λ).2.1.2 h) = gen Λ f 𝔟 h := Subtype.ext (NSAddEqAdd.pull_add_one_eq 𝔟 f)
set_option linter.unusedSectionVars false in
theorem gtZero_eq_gt3 (S : M.Sub Unit) : GtZeroExistsDefPred Λ fun _ => S := NSAddEqAdd.gtZero_eq_gt3 S
def fn274 (Λ : Struct34 K) (S : M.Sub Unit) : Pred36 Λ M := ⟨_, gtZero_eq_gt3 S⟩
theorem eq559 (S T : M.Sub Unit) : fn274 Λ (S ⊓ T) = fn274 Λ S ⊓ fn274 Λ T :=
  (NSAddEqAdd.isGLB (by simp [fn274, ModularVal.spread_eq_zero])).unique isGLB_pair
theorem eq522 (S T : M.Sub Unit) : fn274 Λ (S ⊔ T) = fn274 Λ S ⊔ fn274 Λ T :=
  (NSAddEqAdd.isLUB4 (by simp [fn274, ModularVal.spread_eq_zero])).unique isLUB_pair
theorem top_sub_unit_eq : fn274 Λ (⊤ : M.Sub Unit) = ⊤ := ext fun s => (top_pred_one_eq s).symm
theorem bot_sub_unit_eq : fn274 Λ (⊥ : M.Sub Unit) = ⊥ := ext fun s => (bot_pred_one_eq s).symm
def eqMap_sup'Eq (Λ : Struct34 K) (M : FinSystem.{0} K) : BoundedLatticeHom (M.Sub Unit) (Pred36 Λ M) where
  toFun := fn274 Λ
  map_sup' := eq522
  map_inf' := eq559
  map_top' := top_sub_unit_eq
  map_bot' := bot_sub_unit_eq

theorem le109 {x y : Pred36 Λ M} (h : Tendsto (fun s => ModularVal.rel (x.1 s) (y.1 s)) cofinite (𝓝 0)) :
    x ≤ y := NSAddEqAdd.le109 h fun _ => le_rfl
theorem eq146 {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : Pred36 Λ M, ∀ᶠ s in cofinite, ModularVal.spread (c.1 s) (g s) ≤ ε) :
    ∃ c : Pred36 Λ M, Tendsto (fun s => ModularVal.spread (c.1 s) (g s)) cofinite (𝓝 0) := NSAddEqAdd.eq146 h
theorem spread_gen_le_and_spread_gen_le (x y : Pred36 Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ f 𝔞 𝔟 ha hb,
    ModularVal.spread x (gen Λ f 𝔞 ha) ≤ ε ∧ ModularVal.spread y (gen Λ f 𝔟 hb) ≤ ε := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := NSAddEqAdd.one_and_one x y hε
  exact ⟨f, 𝔞, 𝔟, ha.1, hb.1, (spread_le_iff_spread ..).2 ha.2, (spread_le_iff_spread ..).2 hb.2⟩

end Pred36
end ProjLine
end CoreLib
