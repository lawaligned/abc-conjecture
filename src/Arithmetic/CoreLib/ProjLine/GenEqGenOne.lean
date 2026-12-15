module

public import Arithmetic.CoreLib.ProjLine.EqEqGenEqEqEq
import Arithmetic.CoreLib.ProjLine.EqGtAppUnit

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] [Infinite K] {Λ : Struct34 K} {M : FinSystem.{0} K}

namespace Pred36
set_option linter.unusedSectionVars false
section Hom
variable {N : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom N.toLatticeSystem)
  (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A)
include hφ in
theorem gtZero_eq_gt_app (x : Pred36 Λ M) : GtZeroExistsDefPred Λ (M := N) fun s => φ.app Unit (x.1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, NSAddOneEq3.eq_gt_app_unit φ hφ h⟩
def hom : Pred36 Λ M →o Pred36 Λ N := ⟨fun x => ⟨_, gtZero_eq_gt_app φ hφ x⟩, fun _ _ h s => OrderHomClass.mono (φ.app Unit) (h s)⟩
theorem eq400 (x : Pred36 Λ M) : val (hom φ hφ x) = val x := hφ _
theorem top_pred_eq_top : hom φ hφ (⊤ : Pred36 Λ M) = ⊤ :=
  Pred36.ext fun s => (congrArg (φ.app Unit) (top_pred_one_eq s)).trans (φ.app_top_eq_top.trans (top_pred_one_eq s).symm)
theorem eq329 (x y : Pred36 Λ M) : hom φ hφ (x ⊓ y) = hom φ hφ x ⊓ hom φ hφ y := by
  refine ModularVal.eq179 ((hom φ hφ).monotone.map_inf_le x y) (le_of_eq ?_)
  rw [eq400]
  exact tendsto_nhds_unique (tendsto_eq_gt5 _ _)
    ((tendsto_eq_gt5 x y).congr fun s => ((congrArg val (φ.app_eq_app _ _)).symm.trans (hφ _)).symm)
theorem eq426 (x y : Pred36 Λ M) : hom φ hφ (x ⊔ y) = hom φ hφ x ⊔ hom φ hφ y := by
  refine (ModularVal.eq179 ((hom φ hφ).monotone.le_map_sup x y) ?_).symm
  have := ModularVal.modular (hom φ hφ x) (hom φ hφ y)
  rw [← eq329, eq400, eq400, eq400] at this
  rw [eq400]
  linarith [ModularVal.modular x y]
theorem le251 (x : Pred36 Λ M) : fn179 (hom φ hφ x) ≤ fn179 x :=
  NSAddOneEq3.le97 fun _ _ 𝔟 h => ⟨_, NSAddOneEq3.eq_gt_app_unit φ hφ h, (𝔟.eq_and_bddAbove_iff φ hφ).2.2.le⟩
private theorem gen_eq_gen_one (f : ℕ) {𝔟 : SatIsSaturatedNamespace M} (h : 𝔟.BddAboveRangeEq) :
    hom φ hφ (gen Λ f 𝔟 h) = gen Λ f (𝔟.hom φ) ((𝔟.eq_and_bddAbove_iff φ hφ).2.1.2 h) :=
  Pred36.ext fun s => (NSAddOneEq3.eq_app_unit φ hφ 𝔟 f s).symm
theorem eqEq_eq_eqEq7 (s : OnePoint K) (z : M.F) (x : Pred36 Λ M) : eqEq3 s (FinSystem.fn101 φ hφ z) (hom φ hφ x) = eqEq3 s z x := by
  simpa using NSAddOneEq3.eqEq_eq_mul_eqEq (hom φ hφ).monotone (eq400 φ hφ) zero_le_one
    (fun f 𝔟 h => by rw [gen_eq_gen_one, eqEq_gen_eq_eqEq, NSAddOneEq3.eqEq_eq_eqEq10, one_mul]) x
end Hom
section Sec132
variable [DecidableEq K] (γ : GL (Fin 2) K)
theorem gtZero_eq_gt_one_smul (x : Pred36 Λ M) : GtZeroExistsDefPred Λ fun s => x.1 (γ • s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, NSAddOneEq3.eq_gt_smul γ h⟩
def eqGtOneSmulDef (x : Pred36 Λ M) : Pred36 Λ M := ⟨fun s => x.1 (γ • s), gtZero_eq_gt_one_smul γ x⟩
def fn217 : Pred36 Λ M ≃o Pred36 Λ M where
  toFun := eqGtOneSmulDef γ
  invFun := eqGtOneSmulDef γ⁻¹
  left_inv x := Pred36.ext fun s => by simp [eqGtOneSmulDef]
  right_inv x := Pred36.ext fun s => by simp [eqGtOneSmulDef]
  map_rel_iff' := fun {x y} => ⟨fun h s => by
    have := h (γ⁻¹ • s)
    simpa [eqGtOneSmulDef] using this, fun h s => h _⟩
theorem eq514 (x : Pred36 Λ M) : val (fn217 γ x) = val x := eq66 _ x
theorem eq516 (x : Pred36 Λ M) : fn179 (fn217 γ x) = fn179 x := by
  have le : ∀ (γ : GL (Fin 2) K) (x : Pred36 Λ M), fn179 (fn217 γ x) ≤ fn179 x := fun γ x =>
    NSAddOneEq3.le97 fun _ _ 𝔟 h => ⟨_, NSAddOneEq3.eq_gt_smul γ h, (𝔟.eq_and_bddAbove_iff2 _).2.2.le⟩
  exact (le γ x).antisymm ((congrArg fn179 ((fn217 γ).left_inv x)).ge.trans (le γ⁻¹ _))
theorem eqEq_eq_eqEq5 (s : OnePoint K) (z : M.F) (x : Pred36 Λ M) : eqEq3 s z (fn217 γ x) = eqEq3 (γ • s) z x := by
  refine (NSAddOneEq3.eqEq_eq_mul_eqEq (fn217 γ).monotone (eq514 γ) zero_le_one (fun f 𝔟 h => ?_) x).trans (one_mul _)
  have e : fn217 γ (gen Λ f 𝔟 h) = gen Λ f (𝔟.fn217 (NSAddOneEq3.fn4 Λ f γ)) ((𝔟.eq_and_bddAbove_iff2 _).2.1.2 h) :=
    Pred36.ext fun s => (NSAddOneEq3.eq_smul5 γ 𝔟 f s).symm
  rw [e, eqEq_gen_eq_eqEq, NSAddOneEq3.eqEq_eq_eqEq_smul, one_mul]
end Sec132
theorem gtZero_eq_gt_one (x : Pred36 Λ M) : GtZeroExistsDefPred Λ fun s => x.1 (Λ.up 1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, NSAddOneEq3.aux486 h⟩
theorem gtZero_eq_gt_one2 (x : Pred36 Λ M) : GtZeroExistsDefPred Λ fun s => x.1 (Λ.fn21 1 s) := fun ε hε =>
  let ⟨_, 𝔟, h⟩ := x.2 ε hε
  ⟨_, 𝔟, NSAddOneEq3.eq_gt_one_add_one h⟩
def eqGtOneDefPred (x : Pred36 Λ M) : Pred36 Λ M := ⟨fun s => x.1 (Λ.up 1 s), gtZero_eq_gt_one x⟩
def eqGtOneDefFrobIter (x : Pred36 Λ M) : Pred36 Λ M := ⟨fun s => x.1 (Λ.fn21 1 s), gtZero_eq_gt_one2 x⟩
def frobIter : Pred36 Λ M ≃o Pred36 Λ M where
  toFun := eqGtOneDefPred
  invFun := eqGtOneDefFrobIter
  left_inv x := Pred36.ext fun s => by simp [eqGtOneDefPred, eqGtOneDefFrobIter, Struct34.eq196]
  right_inv x := Pred36.ext fun s => by simp [eqGtOneDefPred, eqGtOneDefFrobIter, Struct34.eq192]
  map_rel_iff' := fun {x y} => ⟨fun h s => by
    have := h (Λ.fn21 1 s)
    simpa [eqGtOneDefPred, Struct34.eq196] using this, fun h s => h _⟩
theorem frobIter_one_eq_one (x : Pred36 Λ M) (s : OnePoint K) : (frobIter x).1 s = x.1 (Λ.up 1 s) := rfl
theorem frobIter_eq (x : Pred36 Λ M) : val (frobIter x) = val x := eq66 _ x
theorem frobIter_eq_mul (x : Pred36 Λ M) : fn179 (frobIter x) = Λ.q * fn179 x := by
  rw [← one_mul (fn179 (frobIter x)), ← Nat.cast_one]
  refine le_antisymm (NSAddOneEq3.mul_le_mul8 one_ne_zero Λ.q_pos.ne' fun ε f 𝔟 h => ⟨f, _, NSAddOneEq3.aux486 h, ?_⟩)
    (NSAddOneEq3.mul_le_mul8 Λ.q_pos.ne' one_ne_zero fun ε f 𝔟 h => ⟨f + 1, 𝔟, ?_, ?_⟩)
  · rw [(𝔟.pull_eq3 Λ).2.2, Nat.cast_one, one_mul, mul_div_assoc]
  · simpa only [frobIter_one_eq_one, Struct34.eq196] using NSAddOneEq3.eq_gt_one_add_one h
  · rw [NSAddOneEq3.mul_div_add_one_eq_div, Nat.cast_one, one_mul]
private theorem frobIter_gen_eq_gen (f : ℕ) {𝔟 : SatIsSaturatedNamespace M} (h : 𝔟.BddAboveRangeEq) :
    frobIter (gen Λ f 𝔟 h) = gen Λ f (𝔟.pull Λ) ((𝔟.pull_eq3 Λ).2.1.2 h) :=
  Pred36.ext fun s => (NSAddOneEq3.pull_eq_one2 𝔟 f s).symm
theorem eqEq_ge_zero_smul (s : OnePoint K) (z : M.F) (x : Pred36 Λ M) :
    eqEq3 s ((Λ.q : ℝ≥0) • z) (frobIter x) = Λ.q * eqEq3 (Λ.up 1 s) z x :=
  NSAddOneEq3.eqEq_eq_mul_eqEq frobIter.monotone frobIter_eq Λ.q.cast_nonneg (fun f 𝔟 h => by rw [frobIter_gen_eq_gen, eqEq_gen_eq_eqEq, NSAddOneEq3.pull_eqEq_eq_eqEq]) x
section FintypeSubImp
variable {N : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M N)
theorem eq_and2 : ∃ F : Pred36 Λ M →o Pred36 Λ N, (∀ x, val (F x) = val x) ∧ F ⊤ = ⊤ ∧
    ∀ x, Tendsto (fun s => ModularVal.spread ((F x).1 s) (d.eq53 Unit (x.1 s))) cofinite (𝓝 0) := by
  choose F hF using NSAddOneEq3.tendsto_eq_gt_spread_one_unit_one (Λ := Λ) d
  refine ⟨⟨F, fun x y h => NSAddOneEq3.le192 (hF x) (hF y) fun s => (d.eq53 Unit).monotone (h s)⟩,
    fun x => NSAddOneEq3.eq367 (hF x) fun s => (d.dimOfEqDimOf Unit _).trans (eq66 s x),
    NSAddOneEq3.eq251 (hF ⊤) ?_, hF⟩
  simp only [top_pred_one_eq, d.top_eq, ModularVal.spread_eq_zero, tendsto_const_nhds]
def eq54 : Pred36 Λ M →o Pred36 Λ N := (eq_and2 d).choose
theorem eq493 (x : Pred36 Λ M) : val (eq54 d x) = val x := (eq_and2 d).choose_spec.1 x
theorem top_pred_eq_top3 : eq54 d (⊤ : Pred36 Λ M) = ⊤ := (eq_and2 d).choose_spec.2.1
theorem tendsto_eq_gt_spread7 (x : Pred36 Λ M) :
    Tendsto (fun s => ModularVal.spread ((eq54 d x).1 s) (d.eq53 Unit (x.1 s))) cofinite (𝓝 0) :=
  (eq_and2 d).choose_spec.2.2 x
theorem gen_eq_gen_one2 (f : ℕ) {𝔟 : SatIsSaturatedNamespace M} (h : 𝔟.BddAboveRangeEq) :
    eq54 d (gen Λ f 𝔟 h) = gen Λ f (𝔟.eq54 d) (𝔟.bddAbove_and_eq_and d h).1 :=
  NSAddOneEq3.eq251 (tendsto_eq_gt_spread7 d _) (NSAddOneEq3.tendsto_eq_gt_spread_unit_cofinite_zero d h f)
theorem le267 (x : Pred36 Λ M) : fn179 (eq54 d x) ≤ fn179 x := by
  refine NSAddOneEq3.le97 fun ε f 𝔟 h => ?_
  obtain ⟨fin, -, le, -⟩ := 𝔟.bddAbove_and_eq_and d h.1
  have imp2 := (spread_le_iff_spread x (gen Λ f 𝔟 h.1) ε).2 h.2
  have distFrobIterInv := (ModularVal.spread_le_spread5 (eq54 d).monotone (eq493 d) x (gen Λ f 𝔟 h.1)).trans imp2
  rw [gen_eq_gen_one2] at distFrobIterInv
  exact ⟨𝔟.eq54 d, ⟨fin, (spread_le_iff_spread (eq54 d x) (gen Λ f _ fin) ε).1 distFrobIterInv⟩, le⟩
end FintypeSubImp
end Pred36
end ProjLine
end CoreLib
