module

public import Arithmetic.CoreLib.FinSystem
public import Arithmetic.CoreLib.LatticeSystem.Lemmas
public import Arithmetic.CoreLib.LatticeSystem.FintypeSurjectiveAppAndFintypeSubApp
import Arithmetic.CoreLib.NSEq.OfDataAppEqTheorem

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace LatticeSystemRelFintypeSubImp
variable {R : Type} [CommRing R] (M : LatticeSystemRelFintypeSubImp.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem rel_le_rel_add_rel (A B C : M.toLatticeSystem.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := NSEq23.rel_le_rel_add_rel M A B C
theorem rel_le_rel2 (A B C : M.toLatticeSystem.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := NSEq23.rel_le_rel2 M A B C
theorem rel_le_rel4 (A B C : M.toLatticeSystem.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := NSEq23.rel_le_rel4 M A B C
theorem rel_le_rel6 (t : Matrix κ ι R) (A B : M.toLatticeSystem.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  NSEq23.rel_le_rel6 M t A B
theorem rel_pullback_le_rel (t : Matrix κ ι R) (A B : M.toLatticeSystem.Sub κ) : M.rel (A.pullback t) (B.pullback t) ≤ M.rel A B :=
  NSEq23.rel_pullback_le_rel M t A B
end LatticeSystemRelFintypeSubImp
namespace LatticeSystemRelFintypeSubImp
variable {R : Type} [CommRing R]
theorem fintype_and_fintype (M : LatticeSystemRelFintypeSubImp.{u} R) (h : M.CompleteVarieties) : ∃ (N : LatticeSystemStrictFintypeSubRel.{u} R) (φ : M.toLatticeSystem.Hom N.toLatticeSystem),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toLatticeSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := NSEq23.fintype_and_fintype M h
def _root_.CoreLib.LatticeSystem.Hom.FintypeSubGt {M : LatticeSystem.{u} R} {N : LatticeSystemRelFintypeSubImp.{u} R} (φ : M.Hom N.toLatticeSystem) : Prop :=
  ∀ ι [Fintype ι] (B : N.toLatticeSystem.Sub ι), ∀ ε > 0, ∃ A, N.rel (φ.app ι A) B + N.rel B (φ.app ι A) < ε
theorem CompleteVarieties.aux363 {M : LatticeSystemRelFintypeSubImp.{u} R} (h : M.CompleteVarieties) {ι : Type} [Fintype ι]
    (A : ℕ → M.toLatticeSystem.Sub ι) (hA : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) :
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0) :=
  (NSEq23.aux363 h (NSEq23.cauchySeq_iff_gt_zero.2 hA)).imp fun _ => NSEq23.tendsto_iff_tendsto_eq_gt_rel_add.1
theorem completeVarieties2 {M : LatticeSystemRelFintypeSubImp.{u} R} (h : ∀ ι [Fintype ι] (A : ℕ → M.toLatticeSystem.Sub ι),
    (∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) →
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : M.CompleteVarieties :=
  NSEq23.completeVarieties2 fun ι _ A hA => (h ι A (NSEq23.cauchySeq_iff_gt_zero.1 hA)).imp fun _ => NSEq23.tendsto_iff_tendsto_eq_gt_rel_add.2
theorem _root_.CoreLib.LatticeSystem.Hom.FintypeSubGt.extend2 {M : LatticeSystem.{u} R} {N P : LatticeSystemStrictFintypeSubRel.{u} R} {φ : M.Hom N.toLatticeSystem}
    (hφ : LatticeSystem.Hom.FintypeSubGt (N := N.toLatticeSystemRelFintypeSubImp) φ) (ψ : M.Hom P.toLatticeSystem) (c : ℝ≥0)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toLatticeSystem.Hom P.toLatticeSystem, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := NSEq23.aux290 hφ h
theorem rel_oneMap_eq_rel_oneComap (M : LatticeSystemRelFintypeSubImp.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι M.toLatticeSystem.carrierEqAbsExistsMemMul_mem')
    (A : M.toLatticeSystem.Sub ι) (B : M.toLatticeSystem.Sub κ) : M.rel (A.oneMapEqGt t ⊔ B) B = M.rel A (B.oneComapEqGtDefCarrierEq t) :=
  (NSEq23.rel_eq_rel8 M _ B).trans (NSEq23.rel_oneMap_eq_rel M t A B)
theorem rel_mapEnd_eq_rel_oneComap (M : LatticeSystemRelFintypeSubImp.{u} R) {ι : Type} [Fintype ι] (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (A B : M.toLatticeSystem.Sub ι) :
    M.rel (A.mapEnd f ⊔ B) B = M.rel A (B.oneComapCompLeft f) :=
  (NSEq23.rel_eq_rel8 M _ B).trans (NSEq23.rel_mapEnd_eq_rel M f A B)
theorem rel_piProd_eq_sum_rel (M : LatticeSystemRelFintypeSubImp.{u} R) {ι J : Type} [Fintype ι] [Fintype J] (A B : J → M.toLatticeSystem.Sub ι) :
    M.rel (LatticeSystem.Sub.piProd A) (LatticeSystem.Sub.piProd B) = ∑ j, M.rel (A j) (B j) := NSEq23.rel_piProd_eq_sum_rel M A B
theorem rel_eqGt_eq_card_mul_rel (M : LatticeSystemRelFintypeSubImp.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (A B : M.toLatticeSystem.Sub κ) :
    M.rel (A.eqGt15 ι) (B.eqGt15 ι) = Fintype.card ι * M.rel A B := NSEq23.rel_eqGt_eq_card_mul_rel M A B
theorem fintypeSub_eq_tow924590_and (M : LatticeSystemRelFintypeSubImp.{u} R) :
    ∃ (N : LatticeSystemStrictFintypeSubRel.{u} R) (φ : M.toLatticeSystem.Hom N.toLatticeSystem), LatticeSystem.Hom.FintypeSubGt (N := N.toLatticeSystemRelFintypeSubImp) φ ∧
      ∀ ι [Fintype ι] (A B : M.toLatticeSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := NSEq23.app3 M
theorem app3 (M : LatticeSystemRelFintypeSubImp.{u} R) : ∃ (N : LatticeSystemStrictFintypeSubRel.{u} R) (φ : M.toLatticeSystem.Hom N.toLatticeSystem),
    ∀ ι [Fintype ι] (A B : M.toLatticeSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B :=
  let ⟨N, φ, h⟩ := M.fintypeSub_eq_tow924590_and
  ⟨N, φ, h.2⟩
end LatticeSystemRelFintypeSubImp

end CoreLib
