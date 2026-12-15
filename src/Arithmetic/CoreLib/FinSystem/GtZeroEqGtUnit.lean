module

public import Arithmetic.CoreLib.FinSystem.ClsEqEqEqMapSupEq
public import Arithmetic.CoreLib.FinSystem.NrmUnitEqNrm
public import Arithmetic.CoreLib.ValLattice.GtZeroEqGtIndic
import Arithmetic.CoreLib.NSCompleteVarieties.EqEqEqGtApp

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace FinSystem.Struct29
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → FinSystem.{u} R} {N N' : FinSystem.{u} R}
  (U : Struct29 𝒰 M N)
open MetricCone
abbrev eq25 (x : ∀ i, (M i).F) : N.F := (U.clsEqEqEqMap_sup'Eq Unit).eq25 x
theorem app_eq9 (U' : Struct29 𝒰 M' N') (φ : ∀ i, (M i).toLatticeSystem.Hom (M' i).toLatticeSystem)
    (h : ∀ᶠ i in (𝒰 : Filter I), FintypeSubDimOf (φ i)) : ∃ Φ : N.toLatticeSystem.Hom N'.toLatticeSystem, FintypeSubDimOf Φ ∧
      ∀ ι [Fintype ι] S, Φ.app ι (U.eqEq6 S) = U'.eqEq6 fun i => (φ i).app ι (S i) := by
  obtain ⟨π, hπ⟩ := LatticeSystem.Hom.app_iInf_eq_iInf_eq_gt_app φ
  have h6 : ∀ ι [Fintype ι] S, (U'.hom.comp π).app ι (LatticeSystem.iInfOneComap S) = U'.eqEq6 fun i => (φ i).app ι (S i) :=
    fun ι _ S => congrArg _ (hπ ι S)
  obtain ⟨Φ, hΦ⟩ := U.hom.aux70 (U'.hom.comp π) U.surj fun ι _ A B e => by
    obtain ⟨S, rfl⟩ := LatticeSystem.bijective_iInf_sub_imp.2 A
    obtain ⟨T, rfl⟩ := LatticeSystem.bijective_iInf_sub_imp.2 B
    rw [h6, h6, NSCompleteVarieties.eqEq_eq_gt_app U U' h e]
  have h8 : ∀ ι [Fintype ι] S, Φ.app ι (U.eqEq6 S) = U'.eqEq6 fun i => (φ i).app ι (S i) :=
    fun ι _ S => (hΦ ι _).trans (h6 ι S)
  refine ⟨Φ, fun ι _ A => ?_, h8⟩
  obtain ⟨S, rfl⟩ := U.surjective_eqEq A
  rw [h8, U'.dimOfEqGt3, U.dimOfEqGt3]
  exact eq346 (h.mono fun i hi => hi ι (S i))
theorem app_eq7 {G : I → Type} [∀ i, Group (G i)] (a : ∀ i, SysAction (G i) (M i)) : ∃ b : SysAction (∀ i, G i) N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.eqEq6 S) = U.eqEq6 fun i => ((a i).hom (g i)).app ι (S i) := by
  choose Φ pred5 hΦ using fun g : ∀ i, G i =>
    U.app_eq9 U (fun i => (a i).hom (g i)) (.of_forall fun i => (a i).fintypeSub4 (g i))
  refine ⟨⟨⟨Φ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, pred5⟩, hΦ⟩ <;> obtain ⟨S, rfl⟩ := U.surjective_eqEq A
  · simp only [hΦ, Pi.one_apply, LatticeSystem.SysAction.one]
  · simp only [hΦ, Pi.mul_apply, LatticeSystem.SysAction.mul]
theorem app_eqEq_eq_eqEq {G : Type} [Group G] (a : ∀ i, SysAction G (M i)) : ∃ b : SysAction G N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.eqEq6 S) = U.eqEq6 fun i => ((a i).hom g).app ι (S i) :=
  let ⟨b, hb⟩ := U.app_eq7 a
  ⟨b.pullback (Pi.constMonoidHom I G), fun g => hb fun _ => g⟩
theorem eq_and2 (U' : Struct29 𝒰 M' N') (d : ∀ i, FintypeSubImp (M i) (M' i)) : ∃ D : FintypeSubImp N N',
    ∀ ι [Fintype ι] S, D.eq53 ι (U.eqEq6 S) = U'.eqEq6 fun i => (d i).eq53 ι (S i) := by
  have pass : ∀ ι [Fintype ι], ∃ F : N.Sub ι →o N'.Sub ι, ∀ S, F (U.eqEq6 S) = U'.eqEq6 fun i => (d i).eq53 ι (S i) :=
    fun ι _ => ((U.clsEqEqEqMap_sup'Eq ι).eq491 (U'.clsEqEqEqMap_sup'Eq ι) (fun i => (d i).eq53 ι) 1 (.of_forall fun i =>
      ⟨((d i).eq53 ι).mono, fun a b _ => by simp only [eq_dimOf, FintypeSubImp.dimOfEqDimOf, one_mul, le_refl]⟩)).imp fun _ => And.left
  choose F hF using pass
  refine ⟨⟨F, fun ι _ A => ?_, fun ι _ => ?_, fun t A => ?_, fun t A => ?_, fun A B => ?_⟩, hF⟩
  · obtain ⟨S, rfl⟩ := U.surjective_eqEq A
    simp only [hF, dimOfEqGt3, FintypeSubImp.dimOfEqDimOf]
  · rw [← U.top_eq_top, hF, ← U'.top_eq_top]
    exact congrArg _ (funext fun i => (d i).top_eq ι)
  · obtain ⟨S, rfl⟩ := U.surjective_eqEq A
    rw [← eqGt25, hF, hF, ← eqGt25]
    exact U'.eqEq24 fun i => (d i).map_le t (S i)
  · obtain ⟨S, rfl⟩ := U.surjective_eqEq A
    rw [← field62, hF, hF, ← field62]
    exact U'.eqEq24 fun i => (d i).le_comap t (S i)
  · obtain ⟨S, rfl⟩ := U.surjective_eqEq A
    obtain ⟨T, rfl⟩ := U.surjective_eqEq B
    simp only [← eqEq_eq_gt_oplus, hF, FintypeSubImp.field86]
theorem dimOf_eqEq_eq_gt {M₀ : FinSystem.{u} R} (d : ∀ i, FintypeSubImp M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    dimOf (U.eqEq6 fun i => (d i).eq53 ι A) = dimOf A := by simp only [U.dimOfEqGt3, FintypeSubImp.dimOfEqDimOf, eq_gt_eq7]
def eq54 {M₀ : FinSystem.{u} R} (d : ∀ i, FintypeSubImp M₀ (M i)) : FintypeSubImp M₀ N where
  eq53 ι _ := ⟨fun A => U.eqEq6 fun i => (d i).eq53 ι A, fun _ _ h => U.eqEq24 fun i => ((d i).eq53 ι).mono h⟩
  dimOfEqDimOf := U.dimOf_eqEq_eq_gt d
  top_eq ι _ := (congrArg U.eqEq6 (funext fun i => (d i).top_eq ι)).trans U.top_eq_top
  map_le t A := (U.eqGt25 t _).ge.trans (U.eqEq24 fun i => (d i).map_le t A)
  le_comap t B := (U.eqEq24 fun i => (d i).le_comap t B).trans (U.field62 t _).le
  field86 A B := (congrArg U.eqEq6 (funext fun i => (d i).field86 A B)).trans (U.eqEq_eq_gt_oplus _ _)
theorem eq_eqEq_eq_gt {M₀ : FinSystem.{u} R} (d : ∀ i, FintypeSubImp M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.eq54 d).eq53 ι A = U.eqEq6 fun i => (d i).eq53 ι A := rfl
theorem gtZero_eq_gt_unit {M₀ : FinSystem.{u} R} (d : ∀ i, FintypeSubImp M₀ (M i)) (x : M₀.F) : RFiltration.GtZeroExistsZero 𝒰 fun i => (d i).unit2 x :=
  .gtZero15 (.of_forall fun i => (d i).unit_lawOn_eq_lawOn2 x)
theorem unit_eq_unit6 {M₀ : FinSystem.{u} R} (d : ∀ i, FintypeSubImp M₀ (M i)) (x : M₀.F) :
    (U.eq54 d).unit2 x = U.eq25 fun i => (d i).unit2 x :=
  (U.clsEqEqEqMap_sup'Eq Unit).pushforward_eq_gt_pushforward (fun i => (d i).eq53 Unit) _ _ _ _ _ (fun _ => rfl) x
theorem fintypeSub5 {M₀ : FinSystem.{u} R} (d : ∀ i, FintypeSubImp M₀ (M i)) {G : Type} [Group G] {a₀ : SysAction G M₀}
    {a : ∀ i, SysAction G (M i)} (h : ∀ i, (d i).FintypeSubAppEqApp a₀ (a i)) {b : SysAction G N}
    (hb : ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.eqEq6 S) = U.eqEq6 fun i => ((a i).hom g).app ι (S i)) :
    (U.eq54 d).FintypeSubAppEqApp a₀ b := fun g ι _ A => by
  rw [eq_eqEq_eq_gt, eq_eqEq_eq_gt, hb]; exact congrArg U.eqEq6 (funext fun i => h i g ι A)
def compAppEqTheorem {M₀ : FinSystem.{u} R} (φ : ∀ i, M₀.toLatticeSystem.Hom (M i).toLatticeSystem) : M₀.toLatticeSystem.Hom N.toLatticeSystem := U.hom.comp (LatticeSystem.Hom.appEqIInf φ)
theorem compApp_app_eq_eqEq {M₀ : FinSystem.{u} R} (φ : ∀ i, M₀.toLatticeSystem.Hom (M i).toLatticeSystem) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.compAppEqTheorem φ).app ι A = U.eqEq6 fun i => (φ i).app ι A := rfl
theorem fintypeSub_compApp {M₀ : FinSystem.{u} R} {φ : ∀ i, M₀.toLatticeSystem.Hom (M i).toLatticeSystem}
    (h : ∀ᶠ i in (𝒰 : Filter I), FintypeSubDimOf (φ i)) : FintypeSubDimOf (U.compAppEqTheorem φ) := fun ι _ A => by
  rw [compApp_app_eq_eqEq, dimOfEqGt3, eq346 (g := fun _ => dimOf A) (h.mono fun _ e => e ι A), eq_gt_eq7]
theorem unit_eq_gt_unit2 (U' : Struct29 𝒰 M' N') (d : ∀ i, FintypeSubImp (M i) (M' i)) {D : FintypeSubImp N N'}
    (hD : ∀ ι [Fintype ι] S, D.eq53 ι (U.eqEq6 S) = U'.eqEq6 fun i => (d i).eq53 ι (S i)) {x : ∀ i, (M i).F}
    (hx : RFiltration.GtZeroExistsZero 𝒰 x) : D.unit2 (U.eq25 x) = U'.eq25 fun i => (d i).unit2 (x i) :=
  (U.clsEqEqEqMap_sup'Eq Unit).pushforward_eq_gt_pushforward2 (U'.clsEqEqEqMap_sup'Eq Unit) (fun i => (d i).eq53 Unit) _ _ _ _ _ (hD Unit) hx
theorem unit_eq_gt_unit3 {G : Type} [Group G] {b : SysAction G N} {g : G} {φ : ∀ i, (M i).toLatticeSystem.Hom (M i).toLatticeSystem}
    (h : ∀ i, FintypeSubDimOf (φ i)) (hb : ∀ S, (b.hom g).app Unit (U.eqEq6 S) = U.eqEq6 fun i => (φ i).app Unit (S i))
    {x : ∀ i, (M i).F} (hx : RFiltration.GtZeroExistsZero 𝒰 x) : b.unit2 g (U.eq25 x) = U.eq25 fun i => fn101 (φ i) (h i Unit) (x i) :=
  (U.clsEqEqEqMap_sup'Eq Unit).pushforward_eq_gt_pushforward2 (U.clsEqEqEqMap_sup'Eq Unit) _ (fun i => h i Unit) (fun i => (φ i).app_top_eq_top) _ (b.dimOf g Unit)
    (b.hom g).app_top_eq_top hb hx
end FinSystem.Struct29

end CoreLib
