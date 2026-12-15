module

public import Arithmetic.CoreLib.FinSystem.EqDimOf
public import Arithmetic.CoreLib.ValLattice.ClsLeClsIff
import Arithmetic.CoreLib.NSCompleteVarieties.LimUnderFilterEq
import Arithmetic.CoreLib.NSCompleteVarieties.IInfEqGtPow

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace FinSystem
variable {R : Type} [CommRing R]
structure Struct29 {I : Type} (𝒰 : Ultrafilter I) (M : I → FinSystem.{u} R) (N : FinSystem.{u} R) where
  hom : (LatticeSystem.piProd fun i => (M i).toLatticeSystem).Hom N.toLatticeSystem
  surj : ∀ ι [Fintype ι], Function.Surjective (hom.app ι)
  fintypeEq : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι) (A : (LatticeSystem.piProd fun i => (M i).toLatticeSystem).Sub ι),
    (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) → dimOf (M := N) (hom.app ι A) = fn139 𝒰 fun i => dimOf (S i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), (M i).totalOf ≤ C
theorem nonempty_struct2 {I : Type} (𝒰 : Ultrafilter I) (M : I → FinSystem.{u} R) (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), (M i).totalOf ≤ C) : ∃ N, Nonempty (Struct29 𝒰 M N) := by
  obtain ⟨N, φ, hs, lim⟩ := NSCompleteVarieties.fintype_and_fintype 𝒰 (fun i => (M i).toLatticeSystemRelFintypeSubImp)
    ⟨fun _ => Set.univ, fun _ => univ_mem, fun i _ => (M i).complete⟩
  have h6 : ∀ ι [Fintype ι] (S : ∀ i, (M i).Sub ι),
      Tendsto (fun i => (M i).rel (S i) ⊥) 𝒰 (𝓝 (N.rel (φ.app ι (LatticeSystem.iInfOneComap S)) ⊥)) := fun ι _ S => by
    simpa only [LatticeSystem.iInf_bot_sub_eq, φ.appBotEqBot, Pi.bot_apply] using lim ι S ⊥
  have fin : N.rel (⊤ : N.toLatticeSystem.Sub Unit) ⊥ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
    rw [← φ.app_top_eq_top, ← LatticeSystem.iInf_top_sub_eq]
    exact le_of_tendsto (h6 Unit ⊤) (h.mono fun i hi =>
      (ENNReal.ofReal_toReal (M i).fin).ge.trans (ENNReal.ofReal_le_ofReal hi))
  refine ⟨⟨N, fin⟩, ⟨φ, hs, fun ι _ S A hA => ?_, C, h⟩⟩
  obtain rfl : A = LatticeSystem.iInfOneComap S := LatticeSystem.Sub.ext fun x => (hA x).trans LatticeSystem.mem_iInf_one_iff_eq_gt_mem.symm
  exact (eq_eq5 ((ENNReal.tendsto_toReal (rel_ne6 (M := ⟨N, fin⟩) _ _)).comp (h6 ι S))).symm
theorem nonempty_struct4 {I : Type} (𝒰 : Ultrafilter I) (M : I → FinSystem.{u} R) (C : ℝ) (h : ∀ i, (M i).totalOf ≤ C) :
    ∃ N, Nonempty (Struct29 𝒰 M N) := nonempty_struct2 𝒰 M C (.of_forall h)
theorem fintype_surjective_app_and {I : Type} (𝒰 : Ultrafilter I) (M : I → LatticeSystemRelFintypeSubImp.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : LatticeSystemStrictFintypeSubRel.{u} R) (φ : (LatticeSystem.piProd fun i => (M i).toLatticeSystem).Hom N.toLatticeSystem), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toLatticeSystem.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (LatticeSystem.iInfOneComap S)) (φ.app ι (LatticeSystem.iInfOneComap T)))) :=
  let ⟨s, hs, empty⟩ := hc
  NSCompleteVarieties.fintype_and_fintype 𝒰 M ⟨s, hs, fun _ hi => absurd (empty ▸ Set.mem_iInter.2 hi) (Set.notMem_empty _)⟩
theorem tendsto_eq_gt_rel_of_exists_latticeSystem {I : Type} (𝒰 : Ultrafilter I) (M : I → LatticeSystemRelFintypeSubImp.{u} R)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N : LatticeSystemStrictFintypeSubRel.{u} R) (φ : (LatticeSystem.piProd fun i => (M i).toLatticeSystem).Hom N.toLatticeSystem), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toLatticeSystem.Sub ι) (A B : (LatticeSystem.piProd fun i => (M i).toLatticeSystem).Sub ι),
        (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) → (∀ x, x ∈ B.1 ↔ ∀ i, (fun k => x k i) ∈ (T i).1) →
        Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (N.rel (φ.app ι A) (φ.app ι B))) := by
  obtain ⟨N, φ, hs, h⟩ := fintype_surjective_app_and 𝒰 M hc
  refine ⟨N, φ, hs, fun ι _ S T A B hA hB => ?_⟩
  rw [show A = LatticeSystem.iInfOneComap S from LatticeSystem.Sub.ext fun x => (hA x).trans LatticeSystem.mem_iInf_one_iff_eq_gt_mem.symm,
    show B = LatticeSystem.iInfOneComap T from LatticeSystem.Sub.ext fun x => (hB x).trans LatticeSystem.mem_iInf_one_iff_eq_gt_mem.symm]
  exact h ι S T

namespace Struct29
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → FinSystem.{u} R} {N : FinSystem.{u} R} (U : Struct29 𝒰 M N)
  {ι κ : Type} [Fintype ι] [Fintype κ]
def eqEq6 (S : ∀ i, (M i).Sub ι) : N.Sub ι := U.hom.app ι (LatticeSystem.iInfOneComap S)
theorem dimOfEqGt3 (S : ∀ i, (M i).Sub ι) : dimOf (U.eqEq6 S) = fn139 𝒰 fun i => dimOf (S i) :=
  U.fintypeEq ι S _ fun _ => LatticeSystem.mem_iInf_one_iff_eq_gt_mem
theorem surjective_eqEq : Function.Surjective (U.eqEq6 : (∀ i, (M i).Sub ι) → N.Sub ι) :=
  (U.surj ι).comp LatticeSystem.bijective_iInf_sub_imp.2
theorem eq65 (S T : ∀ i, (M i).Sub ι) : U.eqEq6 (S ⊓ T) = U.eqEq6 S ⊓ U.eqEq6 T :=
  (congrArg _ (LatticeSystem.iInf_eq_iInf11 S T)).trans (U.hom.app_eq_app _ _)
theorem eq68 (S T : ∀ i, (M i).Sub ι) : U.eqEq6 (S ⊔ T) = U.eqEq6 S ⊔ U.eqEq6 T :=
  (congrArg _ (LatticeSystem.iInf_eq_iInf10 S T)).trans (U.hom.appEqApp2 _ _)
theorem top_eq_top : U.eqEq6 (⊤ : ∀ i, (M i).Sub ι) = ⊤ := (congrArg _ LatticeSystem.iInf_top_sub_eq).trans U.hom.app_top_eq_top
theorem eq_bot_eq_bot : U.eqEq6 (⊥ : ∀ i, (M i).Sub ι) = ⊥ := (congrArg _ LatticeSystem.iInf_bot_sub_eq).trans U.hom.appBotEqBot
theorem eqGt25 (t : Matrix κ ι R) (S : ∀ i, (M i).Sub ι) : U.eqEq6 (fun i => (S i).map t) = (U.eqEq6 S).map t :=
  (congrArg _ (LatticeSystem.iInf_eq_gt_map t S)).trans (U.hom.fintypeMatrix2 _ _)
theorem field62 (t : Matrix κ ι R) (S : ∀ i, (M i).Sub κ) :
    U.eqEq6 (fun i => (S i).pullback t) = (U.eqEq6 S).pullback t :=
  (congrArg _ (LatticeSystem.iInf_eq_gt_pullback t S)).trans (U.hom.fintypeMatrix3 _ _)
theorem eqEq_eq_gt_oplus (S : ∀ i, (M i).Sub ι) (T : ∀ i, (M i).Sub κ) :
    U.eqEq6 (fun i => (S i).oplus (T i)) = (U.eqEq6 S).oplus (U.eqEq6 T) := by
  simp only [LatticeSystem.Sub.oplus_eq_pullback_selMat, ← field62, ← eq65]; rfl
theorem eqEq_pow_eqEq_pow (S : ∀ i, (M i).Sub Unit) : U.eqEq6 (fun i => (S i).pow ι) = (U.eqEq6 S).pow ι :=
  (congrArg _ (NSCompleteVarieties.iInf_eq_gt_pow S)).trans (U.hom.app_pow_eq_app _)
include U in
theorem totalOf_sub_le (ι : Type) [Fintype ι] : ∃ C, ∀ᶠ i in (𝒰 : Filter I), CoreLib.totalOf ((M i).Sub ι) ≤ C := by
  obtain ⟨C, h⟩ := U.bdd
  exact ⟨Fintype.card ι * C, h.mono fun i hi => by rw [totalOf_sub_eq_card]; gcongr⟩
def clsEqEqEqMap_sup'Eq (ι : Type) [Fintype ι] : ValLattice.Struct29 𝒰 (fun i => (M i).Sub ι) (N.Sub ι) where
  cls := { toFun := U.eqEq6, map_sup' := U.eq68, map_inf' := U.eq65 }
  surj := U.surjective_eqEq
  clsEqGt2 := U.dimOfEqGt3
  bdd := U.totalOf_sub_le ι
@[simp] theorem clsEq_cls_eq_eqEq (S : ∀ i, (M i).Sub ι) : (U.clsEqEqEqMap_sup'Eq ι).cls S = U.eqEq6 S := rfl
theorem eqEq24 : Monotone (U.eqEq6 (ι := ι)) := OrderHomClass.mono (U.clsEqEqEqMap_sup'Eq ι).cls
theorem eq405 {S T : ∀ i, (M i).Sub ι} (h : ∀ᶠ i in (𝒰 : Filter I), S i = T i) : U.eqEq6 S = U.eqEq6 T :=
  (U.clsEqEqEqMap_sup'Eq ι).eq405 h
include U in
theorem tendsto_eq_gt_totalOf : Tendsto (fun i => (M i).totalOf) 𝒰 (𝓝 N.totalOf) := (U.clsEqEqEqMap_sup'Eq Unit).tendsto_eq_gt_totalOf
end Struct29
end FinSystem

end CoreLib
