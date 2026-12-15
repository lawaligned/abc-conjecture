module

public import Arithmetic.CoreLib.JetTheory.CarrierEqAbs

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp.NSFinSystemZero
open FinSystem LatticeSystem

variable {K : Type} [Field K] {M : FinSystem.{0} K} {κ : Type} [Fintype κ]

structure FinSystemZeroRep (A : M.Sub κ) (c : ℝ) where
  N : FinSystem.{0} K
  rep : N.toLatticeSystem.W →ₗ[K] (κ → M.toLatticeSystem.W)
  inj : Function.Injective rep
  rep_mem : ∀ y, rep y ∈ A.1
  lift : M.Sub Unit → N.Sub Unit
  mem_lift : ∀ S y, y ∈ (lift S).1 ↔ ∀ k, (fun _ : Unit => rep (y ()) k) ∈ S.1
  dimOfLiftDimOf : ∀ S, dimOf (lift S) = c * dimOf (S.pow κ ⊓ A)
  op : ∀ t : Matrix κ κ M.toLatticeSystem.carrierEqAbsExistsMemMul_mem', A.oneMapEqGt t ≤ A → ∃ g : N.toLatticeSystem.carrierEqAbsExistsMemMul_mem', ∀ y, rep (g.1 y) = eqGtSumOneComp t (rep y)

section Construction
variable (A : M.Sub κ)

abbrev botBot_leDef : FinSystem.{0} K := M.toLatticeSystemStrictFintypeSubRel.fn148 A ⊥ bot_le (rel_ne6 _ _)

def botSubOne : (botBot_leDef A).toLatticeSystem.W →ₗ[K] (κ → M.toLatticeSystem.W) :=
  ((⊥ : M.Sub κ).1.comap A.1.subtype).liftQ A.1.subtype fun _ hx => hx

theorem eq225 (y : (botBot_leDef A).toLatticeSystem.W) : ∃ x : A.1, Submodule.Quotient.mk x = y :=
  Submodule.Quotient.mk_surjective _ y

theorem injective_botSub : Function.Injective (botSubOne A) := fun y y' e => by
  obtain ⟨x, rfl⟩ := eq225 A y
  obtain ⟨x', rfl⟩ := eq225 A y'
  exact congrArg _ (Subtype.ext e)

def bot_lePowEqGt (S : M.Sub Unit) : (botBot_leDef A).Sub Unit := LatticeSystemStrictFintypeSubRel.eq52 bot_le (rel_ne6 _ _) ((S.pow κ).eqGt15 Unit)

theorem lift_botLe_eq_pow (S : M.Sub Unit) : LatticeSystemStrictFintypeSubRel.lift (bot_lePowEqGt A S) = (S.pow κ ⊓ A).eqGt15 Unit := by
  have bot : (⊥ : M.Sub κ).eqGt15 Unit ≤ (S.pow κ).eqGt15 Unit ⊓ A.eqGt15 Unit := fun x hx =>
    ⟨Sub.mem_eqGt_one_iff_eq_gt.2 fun i => (bot_le : ⊥ ≤ S.pow κ) (Sub.mem_eqGt_one_iff_eq_gt.1 hx i),
      Sub.mem_eqGt_one_iff_eq_gt.2 fun i => (bot_le : ⊥ ≤ A) (Sub.mem_eqGt_one_iff_eq_gt.1 hx i)⟩
  rw [bot_lePowEqGt, LatticeSystemStrictFintypeSubRel.lift_eq_eqGt, sup_eq_left.2 bot]
  exact Sub.ext fun x => by simp only [Sub.one_eq_one3, Submodule.mem_inf, Sub.mem_eqGt_one_iff_eq_gt, forall_and]

theorem mem_botLe_one_iff (S : M.Sub Unit) (y : Unit → (botBot_leDef A).toLatticeSystem.W) :
    y ∈ (bot_lePowEqGt A S).1 ↔ ∀ k, (fun _ : Unit => botSubOne A (y ()) k) ∈ S.1 := by
  obtain ⟨x, hx⟩ := eq225 A (y ())
  obtain rfl : (fun _ => Submodule.Quotient.mk x) = y := funext fun _ => hx
  have above : (fun _ => Submodule.Quotient.mk x) ∈ (bot_lePowEqGt A S).1 ↔
      (fun q : Unit × κ => x.1 q.2) ∈ (LatticeSystemStrictFintypeSubRel.lift (bot_lePowEqGt A S)).1 := ⟨fun h => ⟨fun _ => x.2, h⟩, fun h => h.2⟩
  refine above.trans ?_
  rw [lift_botLe_eq_pow, Sub.mem_eqGt_one_iff_eq_gt]
  exact ⟨fun h => Sub.mem_one_iff_eq_gt_mem.1 (h ()).1, fun h _ => ⟨Sub.mem_one_iff_eq_gt_mem.2 h, x.2⟩⟩

theorem dimOf_botLe_eq_dimOf (S : M.Sub Unit) : dimOf (bot_lePowEqGt A S) = dimOf (S.pow κ ⊓ A) := by
  rw [LatticeSystemStrictFintypeSubRel.dimOf_eq_rel_lift, lift_botLe_eq_pow, M.rel_eqGt_eq_card_mul_rel, dimOf]
  simp

theorem botSub_one_eq_eqGt (t : Matrix κ κ M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (ht : A.oneMapEqGt t ≤ A) :
    ∃ g : (botBot_leDef A).toLatticeSystem.carrierEqAbsExistsMemMul_mem', ∀ y, botSubOne A (g.1 y) = eqGtSumOneComp t (botSubOne A y) := by
  have bot : (⊥ : M.Sub κ).oneMapEqGt t ≤ ⊥ := (Submodule.map_bot (eqGtSumOneComp t)).le
  obtain ⟨g, hg⟩ := one_eq_eqGt_one bot_le t ht bot
  refine ⟨g, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := eq225 A y
  exact congrArg (botSubOne A) (hg x)

theorem nonempty_finSystem3 (c : ℝ≥0) (hc : c ≠ 0) : Nonempty (FinSystemZeroRep A c) :=
  ⟨{ N := (botBot_leDef A).fn250 c hc
     rep := botSubOne A
     inj := injective_botSub A
     rep_mem y := by
       obtain ⟨x, rfl⟩ := eq225 A y
       exact x.2
     lift := bot_lePowEqGt A
     mem_lift := mem_botLe_one_iff A
     dimOfLiftDimOf S := (dimOf_eq_mul_dimOf _ c hc _).trans (congrArg _ (dimOf_botLe_eq_dimOf A S))
     op := botSub_one_eq_eqGt A }⟩
end Construction

namespace FinSystemZeroRep
variable {A : M.Sub κ} {c : ℝ} (Z : FinSystemZeroRep A c)

theorem lift_eq_lift (S S' : M.Sub Unit) : Z.lift (S ⊓ S') = Z.lift S ⊓ Z.lift S' :=
  Sub.ext fun y => by simp only [Sub.one_eq_one3, Submodule.mem_inf, Z.mem_lift, forall_and]

theorem lift_top_eq_top : Z.lift ⊤ = ⊤ := top_unique fun y _ => (Z.mem_lift ⊤ y).2 fun _ => trivial

theorem eq290 {g g' : Z.N.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (h : ∀ y, Z.rep (g.1 y) = Z.rep (g'.1 y)) : g = g' :=
  Subtype.ext (LinearMap.ext fun y => Z.inj (h y))

theorem dimOf_lift_le_dimOf (hc : 0 ≤ c) (S : M.Sub Unit) : dimOf (Z.lift S) ≤ c * (Fintype.card κ * dimOf S) := by
  rw [Z.dimOfLiftDimOf, ← dimOf_eq_pow_eq_card_mul_dimOf]
  exact mul_le_mul_of_nonneg_left (strictMono_dimOf_sub_imp.monotone inf_le_left) hc

theorem dimOf_le_dimOf_lift (hc : 0 ≤ c) {ι : Type} [Fintype ι] {f : ι → κ} (hf : Function.Injective f)
    (hA : ∀ x, (∀ k, k ∉ Set.range f → x k = 0) → x ∈ A.1) (S : M.Sub Unit) :
    c * (Fintype.card ι * dimOf S) ≤ dimOf (Z.lift S) := by
  have field49 : S.pow ι ≤ (S.pow κ ⊓ A).map (selMat K f) := fun x hx => by
    refine Sub.mem_map_selMat_one.2 ⟨Function.extend f x 0, ⟨Sub.mem_one_iff_eq_gt_mem.2 fun k => ?_, hA _ fun k hk => ?_⟩,
      Function.extend_comp hf x 0⟩
    · by_cases hk : ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := hk
        rw [hf.extend_apply]
        exact Sub.mem_one_iff_eq_gt_mem.1 hx i
      · rw [Function.extend_apply' _ _ _ hk]
        exact S.1.zero_mem
    · exact Function.extend_apply' _ _ _ hk
  rw [Z.dimOfLiftDimOf, ← dimOf_eq_pow_eq_card_mul_dimOf]
  exact mul_le_mul_of_nonneg_left ((strictMono_dimOf_sub_imp.monotone field49).trans (dimOf_eq_map_le_dimOf _ _)) hc
end FinSystemZeroRep

end CoreLib.JetTheory.TransferProp.NSFinSystemZero
