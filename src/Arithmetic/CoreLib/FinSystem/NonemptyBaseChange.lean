module

public import Arithmetic.CoreLib.FinSystem.AppEqOneMapSupEq
public import Arithmetic.CoreLib.FinSystem.ClsEqEqEqMapSupEq
import Arithmetic.CoreLib.NSExistsIntermediateField.OfDataEqGtOfRealEq
import Arithmetic.CoreLib.NSExistsIntermediateField.AppEqOfExistsHom

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

structure FinSystem.BaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K'] (M : FinSystem.{u} K) (N : FinSystem.{u} K') where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  fintypeEq : ∀ ι [Fintype ι] A, FinSystem.dimOf (app ι A) = FinSystem.dimOf A
  fintypeMatrix2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap K K'))
  fintypeMatrix3 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) B,
    app ι (B.pullback t) = (app κ B).pullback (t.map (algebraMap K K'))
  reg : ∀ (F : IntermediateField K K') {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
    {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι F) (A : M.Sub ι),
    Fintype.card n * FinSystem.dimOf (M := N) ((app ι A).map (t.map F.val)) = FinSystem.dimOf (M := M)
      ((LatticeSystem.Sub.piProd fun _ : n => A).map
        (Matrix.of fun (k : κ × n) (i : ι × n) => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2))
  dense : ∀ ι [Fintype ι] (B : N.Sub ι), ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
    ModularVal.spread B ((app κ A).map t) < ε
theorem FinSystem.nonempty_baseChange {K K' : Type} [Field K] [Field K'] [Algebra K K'] [Algebra.IsAlgebraic K K']
    (M : FinSystem.{u} K) : ∃ N : FinSystem.{u} K', Nonempty (FinSystem.BaseChange M N) := by
  obtain ⟨N, φ, dense, rel⟩ := (NSExistsIntermediateField.ofDataEqGtOfRealEq K' M).fintypeSub_eq_tow924590_and
  have fin : N.rel (⊤ : N.toLatticeSystem.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.app_top_eq_top, ← φ.appBotEqBot, rel]
    exact NSExistsIntermediateField.rel_ne6 _ _
  obtain ⟨N, rfl⟩ : ∃ N' : FinSystem.{u} K', N'.toLatticeSystemStrictFintypeSubRel = N := ⟨⟨N, fin⟩, rfl⟩
  have subUnitDimOf : ∀ ι [Fintype ι] S, dimOf (M := N) (φ.app ι S) = ((NSExistsIntermediateField.ofDataEqGtOfRealEq K' M).rel S ⊥).toReal :=
    fun ι _ S => by rw [← rel, φ.appBotEqBot]; rfl
  refine ⟨N, ⟨
    { app ι _ := (φ.app ι).comp (NSExistsIntermediateField.eqOneMap_sup' K' M ι)
      fintypeEq ι _ A := (subUnitDimOf ι _).trans (NSExistsIntermediateField.ofData_rel_eqOne_bot A)
      fintypeMatrix2 t A := (congrArg _ (NSExistsIntermediateField.eqOne_map_eq_eqOne_map_algebraMap t A)).trans (φ.fintypeMatrix2 _ _)
      fintypeMatrix3 t A := (congrArg _ (NSExistsIntermediateField.eqOne_pullback_eq_eqOne t A)).trans (φ.fintypeMatrix3 _ _)
      reg F _ _ _ b _ _ _ _ t A := ?_
      dense ι _ B ε hε := ?_ }⟩⟩
  · rw [BoundedLatticeHom.comp_apply, ← φ.fintypeMatrix2, subUnitDimOf]
    exact NSExistsIntermediateField.card_mul_ofData_rel_eqOne_map_bot b t A
  · obtain ⟨S, hS⟩ := dense ι B (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨κ, _, A, t, rfl⟩ := NSExistsIntermediateField.eq_eqOne_map S
    refine ⟨κ, inferInstance, A, t, ?_⟩
    rw [BoundedLatticeHom.comp_apply, ← φ.fintypeMatrix2, ModularVal.spread_eq_rel_add, ← rel_toReal_eq_rel, ← rel_toReal_eq_rel,
      ← ENNReal.toReal_add (rel_ne6 _ _) (rel_ne6 _ _), add_comm]
    exact ENNReal.toReal_lt_of_lt_ofReal hS

namespace FinSystem.BaseChange
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {M M' : FinSystem.{u} K} {N N' : FinSystem.{u} K'}
  (B : BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem app_oplus_eq_app_oplus_app (A : M.Sub ι) (C : M.Sub κ) : B.app _ (A.oplus C) = (B.app ι A).oplus (B.app κ C) := by
  rw [LatticeSystem.Sub.oplus_eq_pullback_selMat, LatticeSystem.Sub.oplus_eq_pullback_selMat, InfHomClass.map_inf, B.fintypeMatrix3, B.fintypeMatrix3, selMat_map_eq_selMat, selMat_map_eq_selMat]
theorem app_piProd_eq_piProd_eq_gt_app {J : Type} [Fintype J] (A : J → M.Sub ι) :
    B.app _ (LatticeSystem.Sub.piProd A) = LatticeSystem.Sub.piProd fun j => B.app ι (A j) := by
  simp only [LatticeSystem.Sub.piProd_eq_inf_eq, map_finset_inf, Function.comp_def, B.fintypeMatrix3, selMat_map_eq_selMat]
variable [Algebra.IsAlgebraic K K']
private theorem dimOf_eq_app_map (B' : BaseChange M' N') (A : M.Sub ι) (A' : M'.Sub ι) (t : Matrix κ ι K')
    (h : ∀ (F : IntermediateField K K') (n : ℕ) (b : Module.Basis (Fin n) K F) (s : Matrix κ ι F),
      dimOf (M := M) ((LatticeSystem.Sub.piProd fun _ : Fin n => A).map (NSExistsIntermediateField.eqGtLeftMulMatrix b s)) =
        dimOf (M := M') ((LatticeSystem.Sub.piProd fun _ : Fin n => A').map (NSExistsIntermediateField.eqGtLeftMulMatrix b s))) :
    dimOf (M := N) ((B.app ι A).map t) = dimOf (M := N') ((B'.app ι A').map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := NSExistsIntermediateField.le_and_map_eq t (⊥ : IntermediateField K K')
  let b := Module.finBasis K F
  refine mul_left_cancel₀ (NSExistsIntermediateField.card2 b).ne' ?_
  rw [B.reg F b, B'.reg F b]
  exact h F _ b s
theorem dimOf_eq_iSup_along (B' : BaseChange M' N') {T : Type} (U : T → M.Sub Unit) (U' : T → M'.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      dimOf (M := M) (⨆ i, LatticeSystem.Sub.along (fun r => t r i) (U (a i))) =
      dimOf (M := M') (⨆ i, LatticeSystem.Sub.along (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    dimOf (M := N) (⨆ i, LatticeSystem.Sub.along (fun r => t r i) (B.app Unit (U (a i)))) =
      dimOf (M := N') (⨆ i, LatticeSystem.Sub.along (fun r => t r i) (B'.app Unit (U' (a i)))) := by
  rw [iSup_along_eq_gt_eq_piProd, iSup_along_eq_gt_eq_piProd, ← B.app_piProd_eq_piProd_eq_gt_app, ← B'.app_piProd_eq_piProd_eq_gt_app]
  refine B.dimOf_eq_app_map B' _ _ _ fun F n b s => ?_
  have e : s = Matrix.of fun k (p : Unit × κ) => Matrix.of (fun k i => s k ((), i)) k p.2 := rfl
  rw [e, NSExistsIntermediateField.piProd_eq_gt_piProd, NSExistsIntermediateField.piProd_eq_gt_piProd]
  exact h _ fun p : κ × Fin n => a p.1
theorem congr {T : Type} (U U' : T → M.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      dimOf (M := M) (⨆ i, LatticeSystem.Sub.along (fun r => t r i) (U (a i))) =
      dimOf (M := M) (⨆ i, LatticeSystem.Sub.along (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    dimOf (M := N) (⨆ i, LatticeSystem.Sub.along (fun r => t r i) (B.app Unit (U (a i)))) =
      dimOf (M := N) (⨆ i, LatticeSystem.Sub.along (fun r => t r i) (B.app Unit (U' (a i)))) := B.dimOf_eq_iSup_along B U U' h t a
theorem fintypeSub_and_fintype_app (B' : BaseChange M' N') (ψ : M.toLatticeSystem.Hom M'.toLatticeSystem) (hψ : FintypeSubDimOf ψ) :
    ∃! χ : N.toLatticeSystem.Hom N'.toLatticeSystem, FintypeSubDimOf χ ∧ ∀ ι [Fintype ι] A, χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) := by
  classical
  let P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop := fun ι _ T T' =>
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
      T = (B.app κ A).map t ∧ T' = (B'.app κ (ψ.app κ A)).map t
  have dense : ∀ ι [Fintype ι] (S : N.Sub ι), S ∈ ModularVal.absExistsZero {T | ∃ T', P ι T T'} := fun ι _ S ε hε =>
    let ⟨κ, _, A, t, h⟩ := B.dense ι S ε hε
    ⟨_, ⟨_, κ, _, A, t, rfl, rfl⟩, h⟩
  have dimOf_eq_dimOf3 : ∀ {ι} [Fintype ι] {T T'}, P ι T T' → dimOf T' = dimOf T := by
    rintro ι _ _ _ ⟨κ, _, A, t, rfl, rfl⟩
    refine B'.dimOf_eq_app_map B _ _ t fun F n b s => ?_
    rw [← ψ.app_piProd_eq_piProd_eq_gt_app, ← ψ.fintypeMatrix2, hψ]
  have top : ∀ ι [Fintype ι], P ι ⊤ ⊤ := fun ι _ => ⟨ι, inferInstance, ⊤, 1, by simp, by simp⟩
  have sup : ∀ {ι} [Fintype ι] {S S' T T'}, P ι S S' → P ι T T' → P ι (S ⊔ T) (S' ⊔ T') := by
    rintro ι _ _ _ _ _ ⟨κ, _, A, t, rfl, rfl⟩ ⟨κ', _, A', t', rfl, rfl⟩
    refine ⟨κ ⊕ κ', inferInstance, A.oplus A', Matrix.fromCols t t', ?_, ?_⟩
    · rw [B.app_oplus_eq_app_oplus_app, LatticeSystem.Sub.oplus_map_fromCols_eq]
    · rw [ψ.app_oplus_eq_app_oplus_app, B'.app_oplus_eq_app_oplus_app, LatticeSystem.Sub.oplus_map_fromCols_eq]
  have map : ∀ {ι ι'} [Fintype ι] [Fintype ι'] (s : Matrix ι' ι K') {T T'}, P ι T T' → P ι' (T.map s) (T'.map s) := by
    rintro ι ι' _ _ s _ _ ⟨κ, _, A, t, rfl, rfl⟩
    exact ⟨κ, inferInstance, A, s * t, LatticeSystem.Sub.map_eq_map_mul .., LatticeSystem.Sub.map_eq_map_mul ..⟩
  obtain ⟨χ, hχ, ext⟩ := NSExistsIntermediateField.app_eq_of_exists_hom dimOf_eq_dimOf3 top sup map dense
  refine ⟨χ, ⟨hχ, fun ι _ A => ext ι _ _ ⟨ι, _, A, 1, (LatticeSystem.Sub.map_one_matrix_eq _).symm, (LatticeSystem.Sub.map_one_matrix_eq _).symm⟩⟩, ?_⟩
  rintro χ' ⟨hχ', e⟩
  refine LatticeSystem.Hom.ext fun ι _ => ModularVal.eq194 (L := N.Sub ι) (L' := N'.Sub ι) (dense ι)
    (fun S T => (hχ'.spread S T).le) (fun S T => (hχ.spread S T).le) ?_
  rintro _ ⟨_, κ, _, A, t, rfl, rfl⟩
  rw [ext ι _ _ ⟨κ, _, A, t, rfl, rfl⟩, χ'.fintypeMatrix2, e]
theorem app_eq7 {G : Type} [Group G] (a : SysAction G M) :
    ∃ b : SysAction G N, ∀ g ι [Fintype ι] A, (b.hom g).app ι (B.app ι A) = B.app ι ((a.hom g).app ι A) := by
  choose χ hχ uniq using fun g => B.fintypeSub_and_fintype_app B (a.hom g) (a.fintypeSub4 g)
  refine ⟨⟨⟨χ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, fun g => (hχ g).1⟩, fun g => (hχ g).2⟩
  · rw [← uniq 1 (LatticeSystem.Hom.fn177 _) ⟨FintypeSubDimOf.fn177 N, fun ι _ A => by rw [a.one]; rfl⟩]; rfl
  · rw [← uniq (g * h) ((χ g).comp (χ h)) ⟨(hχ h).1.comp (hχ g).1, fun ι _ A => by
      rw [LatticeSystem.Hom.comp_app_eq_app, (hχ h).2, (hχ g).2, a.mul]⟩]; rfl
end FinSystem.BaseChange

end CoreLib
