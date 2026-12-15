module

public import Arithmetic.CoreLib.LatticeSystemRelFintypeSubImp.FintypeSubGt
public import Arithmetic.CoreLib.RFiltration.Opposite
import Arithmetic.CoreLib.NSEq.IInfEqIInf

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace FinSystem
variable {R : Type} [CommRing R] (M : FinSystem.{u} R)
abbrev Sub (ι : Type) := M.toLatticeSystem.Sub ι
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
def dimOf (A : M.Sub ι) : ℝ := (M.rel A ⊥).toReal
theorem isLUB5 (s : Set (M.Sub ι)) : ∃ b, IsLUB s b := NSEq23.isLUB3 s
theorem isGLB3 (s : Set (M.Sub ι)) : ∃ b, IsGLB s b := NSEq23.isGLB_isGLB s
theorem dimOf_add_dimOf_eq_dimOf_add_dimOf (A B : M.Sub ι) : dimOf (A ⊔ B) + dimOf (A ⊓ B) = dimOf A + dimOf B := NSEq23.add_eq_add15 A B
theorem strictMono_dimOf_sub_imp : StrictMono (dimOf : M.Sub ι → ℝ) := NSEq23.strictMono_sub_imp
theorem le_and_tendsto_eq_gt_dimOf_atTop (a : ℕ → M.Sub ι) (h : Monotone a) (_ : BddAbove (Set.range fun n => dimOf (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => dimOf (a n)) atTop (𝓝 (dimOf b)) := NSEq23.le_and_tendsto_eq4 a h
theorem dimOf_eq_dimOf4 (a : ℕ → M.Sub ι) (h : Antitone a) (_ : BddBelow (Set.range fun n => dimOf (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => dimOf (a n)) atTop (𝓝 (dimOf b)) := NSEq23.le_and_tendsto_eq5 a h
theorem dimOf_bot_sub_eq : dimOf (⊥ : M.Sub ι) = 0 := by rw [dimOf, M.rel2 le_rfl]; rfl
instance : ValLattice (M.Sub ι) where
  __ := (inferInstance : Lattice (M.toLatticeSystem.Sub ι))
  __ := (inferInstance : BoundedOrder (M.toLatticeSystem.Sub ι))
  sSup s := (isLUB5 s).choose
  sInf s := (isGLB3 s).choose
  isLUB_sSup s := (isLUB5 s).choose_spec
  isGLB_sInf s := (isGLB3 s).choose_spec
  val := dimOf
  modular := dimOf_add_dimOf_eq_dimOf_add_dimOf
  strict := strictMono_dimOf_sub_imp
  up := le_and_tendsto_eq_gt_dimOf_atTop
  down := dimOf_eq_dimOf4
  val_bot := dimOf_bot_sub_eq
theorem eq_dimOf (A : M.Sub ι) : val A = dimOf A := rfl
def totalOf (M : FinSystem.{u} R) : ℝ := dimOf (⊤ : M.Sub Unit)
theorem dimOf_top_sub_eq : dimOf (⊤ : M.Sub ι) = Fintype.card ι * M.totalOf := by
  rw [dimOf, NSEq23.rel_top_sub_bot_eq_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, totalOf, dimOf]
theorem dimOf_eq_dimOf_map (t : Matrix κ ι R) (A : M.Sub ι) : dimOf A = dimOf (A.map t) + dimOf (A ⊓ LatticeSystem.Sub.pullback t ⊥) :=
  NSEq23.eq_add9 (NSEq23.rel_map_eq_rel_pullback _ t A ⊥)
theorem dimOf_oplus_sub_eq (A : M.Sub ι) (B : M.Sub κ) : dimOf (A.oplus B : M.Sub (ι ⊕ κ)) = dimOf A + dimOf B := by
  rw [dimOf, NSEq23.rel_oplus_bot_eq, ENNReal.toReal_add (NSEq23.rel_ne6 _ _) (NSEq23.rel_ne6 _ _), dimOf, dimOf]
abbrev F (M : FinSystem.{u} R) := RFiltration (M.Sub Unit)
theorem rel_ne6 (A B : M.Sub ι) : M.rel A B ≠ ∞ := NSEq23.rel_ne6 A B
theorem rel_eq_ofReal_rel (A B : M.Sub ι) : M.rel A B = ENNReal.ofReal (ModularVal.rel A B) := by
  have h : ModularVal.rel A B = (M.rel A B).toReal := sub_eq_of_eq_add (NSEq23.eq_rel_toReal_add A B)
  rw [h, ENNReal.ofReal_toReal (rel_ne6 A B)]
theorem rel_toReal_eq_rel (A B : M.Sub ι) : (M.rel A B).toReal = ModularVal.rel A B := by
  rw [rel_eq_ofReal_rel, ENNReal.toReal_ofReal (ModularVal.zero_le_rel A B)]
theorem totalOf_eq : CoreLib.totalOf (M.Sub Unit) = M.totalOf := rfl
theorem totalOf_sub_eq_card : CoreLib.totalOf (M.Sub ι) = Fintype.card ι * M.totalOf := dimOf_top_sub_eq
theorem dimOf_piProd_sub_eq {J : Type} [Fintype J] (A : J → M.Sub ι) : dimOf (LatticeSystem.Sub.piProd A : M.Sub (ι × J)) = ∑ j, dimOf (A j) := by
  rw [dimOf, ← LatticeSystem.Sub.piProd_eq_gt_bot, M.rel_piProd_eq_sum_rel, ENNReal.toReal_sum fun _ _ => rel_ne6 _ _]
  rfl
theorem dimOf_eq_pow_eq_card_mul_dimOf (U : M.Sub Unit) : dimOf (U.pow ι : M.Sub ι) = Fintype.card ι * dimOf U := by
  rw [dimOf, ← LatticeSystem.Sub.bot_sub_unit_pow, NSEq23.rel_pow_eq_card_mul_rel, ENNReal.toReal_mul, ENNReal.toReal_natCast, dimOf]
theorem dimOf_eq_map_le_dimOf (t : Matrix κ ι R) (A : M.Sub ι) : dimOf (A.map t : M.Sub κ) ≤ dimOf A :=
  (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (dimOf_eq_dimOf_map t A).ge
theorem dimOf_eq_dimOf_mapEnd_sub_add_dimOf (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (A : M.Sub ι) :
    dimOf A = dimOf (A.mapEnd f : M.Sub ι) + dimOf (A ⊓ LatticeSystem.Sub.oneComapCompLeft f ⊥) :=
  NSEq23.eq_add9 (NSEq23.rel_mapEnd_eq_rel _ f A ⊥)
theorem spread_map_sub_map (t : Matrix κ ι R) (A B : M.Sub ι) : ModularVal.spread (A.map t : M.Sub κ) (B.map t) ≤ ModularVal.spread A B := by
  simp only [ModularVal.spread_eq_rel_add, ← rel_toReal_eq_rel]
  gcongr
  exacts [rel_ne6 _ _, M.rel_le_rel6 t A B, rel_ne6 _ _, M.rel_le_rel6 t B A]
theorem spread_pullback_sub_pullback (t : Matrix κ ι R) (A B : M.Sub κ) :
    ModularVal.spread (A.pullback t : M.Sub ι) (B.pullback t) ≤ ModularVal.spread A B := by
  simp only [ModularVal.spread_eq_rel_add, ← rel_toReal_eq_rel]
  gcongr
  exacts [rel_ne6 _ _, M.rel_pullback_le_rel t A B, rel_ne6 _ _, M.rel_pullback_le_rel t B A]
theorem map_iSup_sub_eq_iSup_map_sub {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub ι) :
    ((⨆ j, A j).map t : M.Sub κ) = ⨆ j, ((A j).map t : M.Sub κ) := (LatticeSystem.Sub.galoisConnection_map_eq_pullback t).l_iSup
theorem iInf_pullback_sub_eq {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub κ) :
    ((⨅ j, A j).pullback t : M.Sub ι) = ⨅ j, ((A j).pullback t : M.Sub ι) := (LatticeSystem.Sub.galoisConnection_map_eq_pullback t).u_iInf
theorem iSup_one_eq_iSup {J : Type} [Finite J] (A : J → M.Sub ι) : (⨆ j, A j).1 = ⨆ j, (A j).1 := by
  have := Fintype.ofFinite J
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, LatticeSystem.Sub.sup_one_eq_sup]
theorem iSup_along_eq_gt_eq_piProd (t : Matrix κ ι R) (U : ι → M.Sub Unit) : (⨆ i, LatticeSystem.Sub.along (fun k => t k i) (U i) : M.Sub κ) =
    (LatticeSystem.Sub.piProd U).map (Matrix.of fun k (p : Unit × ι) => t k p.2) :=
  Subtype.ext ((iSup_one_eq_iSup _).trans (NSEq23.iSup_along_eq_gt_eq_piProd t U))
theorem pow_sub_pow_sub (S T : M.Sub Unit) (_ : T ≤ S) :
    val (S.pow ι : M.Sub ι) - val (T.pow ι : M.Sub ι) ≤ Fintype.card ι * (val S - val T) := by
  simp only [eq_dimOf, dimOf_eq_pow_eq_card_mul_dimOf, mul_sub, le_refl]
def eq61 (ι : Type) [Fintype ι] (x : M.F) : RFiltration (M.Sub ι) :=
  RFiltration.ofDataEqGtStepTheorem ⟨LatticeSystem.Sub.pow ι, fun _ _ => LatticeSystem.Sub.pow_le_pow6⟩ (Fintype.card ι) pow_sub_pow_sub LatticeSystem.Sub.pow_top_sub_unit_eq_top LatticeSystem.Sub.bot_sub_unit_pow x
@[simp] theorem step_eq_step_pow (x : M.F) (a : ℝ) : (eq61 ι x).step a = (x.step a).pow ι := rfl

def FintypeSubDimOf {M N : FinSystem.{u} R} (φ : M.toLatticeSystem.Hom N.toLatticeSystem) : Prop :=
  ∀ ι [Fintype ι] (A : M.Sub ι), dimOf (M := N) (φ.app ι A) = dimOf A
namespace FintypeSubDimOf
variable {M N P : FinSystem.{u} R} {φ : M.toLatticeSystem.Hom N.toLatticeSystem} (h : FintypeSubDimOf φ)
theorem fn177 (M : FinSystem.{u} R) : FintypeSubDimOf (LatticeSystem.Hom.fn177 M.toLatticeSystem) := fun _ _ _ => rfl
include h
theorem comp {ψ : N.toLatticeSystem.Hom P.toLatticeSystem} (h' : FintypeSubDimOf ψ) : FintypeSubDimOf (ψ.comp φ) := fun ι _ A => (h' ι _).trans (h ι A)
theorem rel_eq_sub_app (A B : M.Sub ι) : ModularVal.rel (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ModularVal.rel A B := by
  simp only [ModularVal.rel, eq_dimOf, ← φ.app_eq_app, h ι]
theorem rel (A B : M.Sub ι) : N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  rw [rel_eq_ofReal_rel, rel_eq_ofReal_rel, h.rel_eq_sub_app]
theorem spread (A B : M.Sub ι) : ModularVal.spread (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = ModularVal.spread A B := by
  rw [ModularVal.spread_eq_rel_add, ModularVal.spread_eq_rel_add, h.rel_eq_sub_app, h.rel_eq_sub_app]
theorem le_iff_le3 {A B : M.Sub ι} : φ.app ι A ≤ φ.app ι B ↔ A ≤ B :=
  ⟨fun l => ModularVal.le161 ((h.rel_eq_sub_app A B).symm.trans (ModularVal.rel2 l)).le, φ.mono⟩
theorem injective2 : Function.Injective (φ.app ι) := fun _ _ e => le_antisymm (h.le_iff_le3.1 e.le) (h.le_iff_le3.1 e.ge)
theorem totalOf : N.totalOf = M.totalOf := by rw [FinSystem.totalOf, ← φ.app_top_eq_top, h, FinSystem.totalOf]
theorem app_iSup_eq_iSup_app {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  NSEq23.iSup_eq_iSup2 (L := M.Sub ι) (L' := N.Sub ι) (φ.app ι) (h ι) A
theorem app_iInf_eq_iInf {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨅ j, A j) = (⨅ j, φ.app ι (A j) : N.Sub ι) :=
  NSEq23.iInf_eq_iInf4 (L := M.Sub ι) (L' := N.Sub ι) (φ.app ι) (h ι) A
end FintypeSubDimOf
theorem fintypeSub6 {M N : FinSystem.{u} R} {φ : M.toLatticeSystem.Hom N.toLatticeSystem}
    (h : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : FintypeSubDimOf φ := fun ι _ A => by
  rw [dimOf, ← φ.appBotEqBot, h, dimOf]
def fn101 {M N : FinSystem.{u} R} (φ : M.toLatticeSystem.Hom N.toLatticeSystem) (h : ∀ A : M.Sub Unit, dimOf (M := N) (φ.app Unit A) = dimOf A)
    (x : M.F) : N.F :=
  RFiltration.pushforward (⟨φ.app Unit, OrderHomClass.mono (φ.app Unit)⟩ : M.Sub Unit →o N.Sub Unit) h (φ.app Unit).map_top' x
end FinSystem

end CoreLib
