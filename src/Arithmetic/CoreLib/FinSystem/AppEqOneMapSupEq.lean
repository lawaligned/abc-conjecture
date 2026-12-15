module

public import Arithmetic.CoreLib.FinSystem.Isometry
import Arithmetic.CoreLib.FinSystem.AppUnitEqAnd

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace FinSystem
variable {R : Type} [CommRing R]
def exists2 (M : FinSystem.{u} R) (𝒰 : Set (M.Sub Unit)) (ι : Type) [Fintype ι] : Set (M.Sub ι) :=
  {A | ∀ ε > 0, ∃ B, LatticeSystem.Struct70 𝒰 ι B ∧ ModularVal.spread A B < ε}
theorem botMem_eq_gt_abs_exists_mem_fintype (M : FinSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : Bot_memFintypeBot R M.W
    fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.exists2 𝒰 ι} :=
  (botFintype_eq_gt_absExists (LatticeSystem.botFintype_eq_gt_abs 𝒰)).botMem
def ofDataEqGtAbsExists (M : FinSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : LatticeSystem.{u} R :=
  LatticeSystem.ofData M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.exists2 𝒰 ι}) (botMem_eq_gt_abs_exists_mem_fintype M 𝒰)
theorem fintypeSub_ofData_eq_gt_rel_one_sub (M : FinSystem.{u} R) (𝒰 : Set (M.Sub Unit)) :
    FintypeSubLe (ofDataEqGtAbsExists M 𝒰) fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩ :=
  fintypeSub_eqGt_eq_gt (botFintype_eq_gt_absExists (LatticeSystem.botFintype_eq_gt_abs 𝒰))
theorem strictFintype_ofData_eq_gt_rel_one_sub (M : FinSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : StrictFintypeSub
    (LatticeSystemRelFintypeSubImp.ofData (ofDataEqGtAbsExists M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩) (fintypeSub_ofData_eq_gt_rel_one_sub M 𝒰)) :=
  strictFintype_ofData_eqGt_eq (botFintype_eq_gt_absExists (LatticeSystem.botFintype_eq_gt_abs 𝒰)) fun _ _ => (ModularVal.absExists_eq_absExists _).le
def gen (M : FinSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : FinSystem.{u} R := FinSystem.ofData
  (LatticeSystemRelFintypeSubImp.ofData (ofDataEqGtAbsExists M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩) (fintypeSub_ofData_eq_gt_rel_one_sub M 𝒰))
  (strictFintype_ofData_eq_gt_rel_one_sub M 𝒰)
def appEqOneMap_sup'Eq (M : FinSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : (M.gen 𝒰).toLatticeSystem.Hom M.toLatticeSystem where
  app ι _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  fintypeMatrix2 _ _ := rfl
  fintypeMatrix3 _ _ := rfl
section Gen
variable {M : FinSystem.{u} R} {𝒰 : Set (M.Sub Unit)} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem fintypeSub_appEq : FintypeSubDimOf (M.appEqOneMap_sup'Eq 𝒰) := fun _ _ _ => rfl
theorem mem_exists4 {A : M.Sub ι} (h : LatticeSystem.Struct70 𝒰 ι A) : A ∈ M.exists2 𝒰 ι := ModularVal.subset_absExists _ h
theorem range_appEq_app_eq : Set.range ((M.appEqOneMap_sup'Eq 𝒰).app ι) = M.exists2 𝒰 ι :=
  (botFintype_eq_gt_absExists (LatticeSystem.botFintype_eq_gt_abs 𝒰)).range_app_eq
private theorem appEq_eq : ∀ U ∈ 𝒰, ∃ V ∈ (M.appEqOneMap_sup'Eq 𝒰).app Unit ⁻¹' 𝒰, (M.appEqOneMap_sup'Eq 𝒰).app Unit V = U := by
  intro U hU
  obtain ⟨V, rfl⟩ := range_appEq_app_eq.ge (mem_exists4 (.gen hU))
  exact ⟨V, hU, rfl⟩
theorem gen_exists_appEq_app : (M.gen 𝒰).exists2 ((M.appEqOneMap_sup'Eq 𝒰).app Unit ⁻¹' 𝒰) ι = Set.univ :=
  Set.eq_univ_of_forall fun A ε hε => by
    obtain ⟨B, hB, d⟩ := range_appEq_app_eq.le ⟨A, rfl⟩ ε hε
    obtain ⟨B', hB', rfl⟩ := (M.appEqOneMap_sup'Eq 𝒰).eq563 appEq_eq hB
    exact ⟨B', hB', by rwa [fintypeSub_appEq.spread] at d⟩
theorem exists2.fn182 : ModularVal.absExistsZero (M.exists2 𝒰 ι) ⊆ M.exists2 𝒰 ι := (ModularVal.absExists_eq_absExists _).le
theorem exists2.mono {𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ M.exists2 𝒱 Unit) : M.exists2 𝒰 ι ⊆ M.exists2 𝒱 ι := fun _ hA =>
  exists2.fn182 fun ε hε =>
    let ⟨B, hB, d⟩ := hA ε hε
    ⟨B, (botFintype_eq_gt_absExists (LatticeSystem.botFintype_eq_gt_abs 𝒱)).mem11 h hB, d⟩
theorem exists2.fn277 {N : FinSystem.{u} R} {φ : M.toLatticeSystem.Hom N.toLatticeSystem} (hφ : FintypeSubDimOf φ) {𝒱 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ N.exists2 𝒱 Unit) {A : M.Sub ι} (hA : A ∈ M.exists2 𝒰 ι) : φ.app ι A ∈ N.exists2 𝒱 ι :=
  exists2.mono (𝒰 := φ.app Unit '' 𝒰) (Set.forall_mem_image.2 h) fun ε hε =>
    let ⟨B, hB, d⟩ := hA ε hε
    ⟨_, φ.fn212 (fun _ hU => .gen (Set.mem_image_of_mem _ hU)) hB, (hφ.spread A B).trans_lt d⟩
theorem exists2.app_eq_app5 {N : FinSystem.{u} R} {φ ψ : M.toLatticeSystem.Hom N.toLatticeSystem} (hφ : FintypeSubDimOf φ) (hψ : FintypeSubDimOf ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) {A : M.Sub ι} (hA : A ∈ M.exists2 𝒰 ι) : φ.app ι A = ψ.app ι A := by
  refine ModularVal.eq345 (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ModularVal.zero_le_spread2 ..))
  obtain ⟨B, hB, d⟩ := hA (ε / 2) (half_pos hε)
  have fn103 := ModularVal.le_add18 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [hφ.spread, φ.app_eq_app6 h hB, hψ.spread, ModularVal.spread_eq_spread2 B] at fn103
  linarith
theorem range_appEq_fintypeSub_unit :
    Set.range (fn101 (M.appEqOneMap_sup'Eq 𝒰) (fintypeSub_appEq Unit)) = {y | ∀ a, y.step a ∈ M.exists2 𝒰 Unit} := by
  rw [← range_appEq_app_eq]
  exact RFiltration.range_pushforward_eq_abs_step_mem_range _ (fintypeSub_appEq Unit) (M.appEqOneMap_sup'Eq 𝒰).app_top_eq_top (M.appEqOneMap_sup'Eq 𝒰).app_eq_app
theorem SysAction.aux228 {G : Type} [Group G] (a : SysAction G M) (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ M.exists2 𝒰 Unit) :
    ∃ b : SysAction G (M.gen 𝒰), ∀ g ι [Fintype ι] A,
      (M.appEqOneMap_sup'Eq 𝒰).app ι ((b.hom g).app ι A) = (a.hom g).app ι ((M.appEqOneMap_sup'Eq 𝒰).app ι A) := by
  let b : G → (M.gen 𝒰).toLatticeSystem.Hom (M.gen 𝒰).toLatticeSystem := fun g =>
    (botFintype_eq_gt_absExists (LatticeSystem.botFintype_eq_gt_abs 𝒰)).lift ((a.hom g).comp (M.appEqOneMap_sup'Eq 𝒰)) fun _ _ A =>
      exists2.fn277 (a.fintypeSub4 g) (h g) (range_appEq_app_eq.le (Set.mem_range_self A))
  have hb : ∀ g ι [Fintype ι] A,
      (M.appEqOneMap_sup'Eq 𝒰).app ι ((b g).app ι A) = (a.hom g).app ι ((M.appEqOneMap_sup'Eq 𝒰).app ι A) := fun _ _ _ _ => rfl
  refine ⟨⟨⟨b, fun ι _ A => fintypeSub_appEq.injective2 ?_, fun g g' ι _ A => fintypeSub_appEq.injective2 ?_⟩,
    fun g ι _ A => ?_⟩, hb⟩
  · rw [hb, a.one]
  · rw [hb, hb, hb, a.mul]
  · rw [← fintypeSub_appEq, hb, a.dimOf, fintypeSub_appEq]
end Gen
theorem app_eq9 {T : Type} (M N : FinSystem.{u} R) (U : Option T → M.Sub Unit) (V : Option T → N.Sub Unit)
    (hU : U none = ⊤) (hV : V none = ⊤) (hgen : ∀ (ι : Type) [Fintype ι], M.exists2 (Set.range U) ι = Set.univ)
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      dimOf (M := M) (⨆ i, LatticeSystem.Sub.along (fun k => t k i) (U (a i))) =
      dimOf (M := N) (⨆ i, LatticeSystem.Sub.along (fun k => t k i) (V (a i)))) :
    ∃ φ : M.toLatticeSystem.Hom N.toLatticeSystem, (∀ j, φ.app Unit (U j) = V j) ∧
      ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), dimOf (M := N) (φ.app ι A) = dimOf A :=
  app_unit_eq_and hU hV h hgen
theorem eq278 {M N : FinSystem.{u} R} {𝒰 : Set (M.Sub Unit)} (hgen : ∀ (ι : Type) [Fintype ι], M.exists2 𝒰 ι = Set.univ)
    {φ ψ : M.toLatticeSystem.Hom N.toLatticeSystem} (hφ : FintypeSubDimOf φ) (hψ : FintypeSubDimOf ψ) (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) :
    φ = ψ := LatticeSystem.Hom.ext fun ι _ _ => exists2.app_eq_app5 hφ hψ h (by rw [hgen]; trivial)
theorem app_eq7 {T G : Type} [Group G] [MulAction G T] (M : FinSystem.{u} R) (U : T → M.Sub Unit)
    (hgen : ∀ (ι : Type) [Fintype ι], M.exists2 (Set.range U) ι = Set.univ)
    (h : ∀ (g : G) {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      dimOf (M := M) (⨆ i, LatticeSystem.Sub.along (fun k => t k i) ((a i).elim ⊤ U)) =
      dimOf (M := M) (⨆ i, LatticeSystem.Sub.along (fun k => t k i) ((a i).elim ⊤ fun j => U (g • j)))) :
    ∃ b : SysAction G M, ∀ g j, (b.hom g).app Unit (U j) = U (g • j) := by
  have gen : ∀ (ι : Type) [Fintype ι], M.exists2 (Set.range fun o : Option T => o.elim ⊤ U) ι = Set.univ := fun ι _ =>
    Set.eq_univ_of_univ_subset ((hgen ι).ge.trans (exists2.mono (Set.range_subset_iff.2 fun j =>
      mem_exists4 (.gen ⟨some j, rfl⟩))))
  choose φ hφ pred5 using fun g : G => app_eq9 M M (fun o => o.elim ⊤ U) (fun o => o.elim ⊤ fun j => U (g • j))
    rfl rfl gen (h g)
  have app : ∀ g j, (φ g).app Unit (U j) = U (g • j) := fun g j => hφ g (some j)
  have one : φ 1 = LatticeSystem.Hom.fn177 _ := eq278 hgen (pred5 1) (FintypeSubDimOf.fn177 M)
    (Set.forall_mem_range.2 fun j => by rw [app, one_smul, LatticeSystem.Hom.app_eq2])
  have mul : ∀ g g', φ (g * g') = (φ g).comp (φ g') := fun g g' =>
    eq278 hgen (pred5 _) (FintypeSubDimOf.comp (pred5 g') (pred5 g))
      (Set.forall_mem_range.2 fun j => by rw [LatticeSystem.Hom.comp_app_eq_app, app, app, app, mul_smul])
  exact ⟨⟨⟨φ, fun _ _ _ => by rw [one, LatticeSystem.Hom.app_eq2], fun _ _ _ _ _ => by rw [mul, LatticeSystem.Hom.comp_app_eq_app]⟩, pred5⟩, app⟩
end FinSystem

end CoreLib
