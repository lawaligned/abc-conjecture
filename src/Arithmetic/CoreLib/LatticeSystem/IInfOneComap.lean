module

public import Arithmetic.CoreLib.LatticeSystem.MapLeMap
import Arithmetic.CoreLib.NSMemOneIff.InjectiveEqOne

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u

namespace LatticeSystem
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem botMem_eq_gt_abs {I : Type} (M : I → LatticeSystem.{u} R) : Bot_memFintypeBot R (∀ i, (M i).W)
    fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1} where
  bot_mem ι _ := ⟨fun _ => ⊥, fun x => ⟨fun hx i => funext fun k => congrFun (congrFun hx k) i,
    fun hx => funext fun k => funext fun i => congrFun (hx i) k⟩⟩
  inf_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    exact ⟨fun i => S i ⊓ T i, fun x => (and_congr (hS x) (hT x)).trans forall_and.symm⟩
  sup_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨fun i => S i ⊔ T i, fun x => Submodule.mem_sup.trans ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, z, hz, rfl⟩ i
      exact Submodule.add_mem_sup ((hS y).1 hy i) ((hT z).1 hz i)
    · choose y hy z hz e using fun i => Submodule.mem_sup.1 (hx i)
      exact ⟨fun k i => y i k, (hS _).2 hy, fun k i => z i k, (hT _).2 hz,
        funext fun k => funext fun i => congrFun (e i) k⟩
  map_mem := by
    rintro ι κ _ _ t A ⟨S, hS⟩
    refine ⟨fun i => (S i).map t, fun x => ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨_, (hS y).1 hy i, (NSMemOneIff.actOn_eq t y i).symm⟩
    · choose y hy e using hx
      exact ⟨fun k i => y i k, (hS _).2 hy,
        funext fun k => funext fun i => congrFun ((NSMemOneIff.actOn_eq t (fun k i => y i k) i).trans (e i)) k⟩
  fintypeMatrixMemImpComap := by
    rintro ι κ _ _ t B ⟨S, hS⟩
    refine ⟨fun i => (S i).pullback t, fun x => (hS _).trans (forall_congr' fun i => ?_)⟩
    rw [NSMemOneIff.actOn_eq, Sub.mem_pullback_one_iff_actOn_mem_one]
def piProd {I : Type} (M : I → LatticeSystem.{u} R) : LatticeSystem.{u} R := ofData (∀ i, (M i).W)
  (fun ι => {A | ∃ S : ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1}) (botMem_eq_gt_abs M)
def absExistsEq (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) : Set (ι × κ → M.W) :=
  {x | ∃ h : ∀ i, (fun k => x (i, k)) ∈ A.1, (fun i => Submodule.Quotient.mk ⟨_, h i⟩) ∈ S}
omit [Fintype κ] in
theorem add_mem_absExists (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    {x y} (hx : x ∈ absExistsEq A B S) (hy : y ∈ absExistsEq A B S) : x + y ∈ absExistsEq A B S := by
  obtain ⟨h, hx⟩ := hx
  obtain ⟨h', hy⟩ := hy
  exact ⟨fun i => A.1.add_mem (h i) (h' i), S.add_mem hx hy⟩
omit [Fintype κ] in
theorem zero_mem_absExists (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    0 ∈ absExistsEq A B S := ⟨fun _ => A.1.zero_mem, S.zero_mem⟩
omit [Fintype κ] in
theorem smul_mem_absExists (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    (c : R) {x} (hx : x ∈ absExistsEq A B S) : c • x ∈ absExistsEq A B S := by
  obtain ⟨h, hx⟩ := hx
  exact ⟨fun i => A.1.smul_mem c (h i), S.smul_mem c hx⟩
def carrierEqAbsExists (A B : M.Sub κ) {ι : Type} (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Submodule R (ι × κ → M.W) where
  carrier := absExistsEq A B S
  add_mem' := add_mem_absExists A B S
  zero_mem' := zero_mem_absExists A B S
  smul_mem' := smul_mem_absExists A B S
section Sec155
variable (A B : M.Sub κ) {ι ι' : Type}
omit [Fintype κ] in
private theorem carrierEq_eq_eqOne_one (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    carrierEqAbsExists A B S = NSMemOneIff.fn216 (NSMemOneIff.eqOneMap_add' A.1 ι) ((B.1.comap A.1.subtype).mkQ.compLeft ι) S :=
  Submodule.ext fun _ => ⟨fun ⟨h, hx⟩ => ⟨fun i => ⟨_, h i⟩, hx, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ ⟨fun i => (y i).2, hy⟩⟩
omit [Fintype κ] in
private theorem surjective_eqEq (ι : Type) : Function.Surjective ((B.1.comap A.1.subtype).mkQ.compLeft ι) :=
  NSMemOneIff.surjective_compLeft (Submodule.mkQ_surjective _)
omit [Fintype κ] in
private theorem carrierEq_le_carrierEq_iff_le {S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    carrierEqAbsExists A B S ≤ carrierEqAbsExists A B T ↔ S ≤ T := by
  rw [carrierEq_eq_eqOne_one, carrierEq_eq_eqOne_one, NSMemOneIff.le_iff_le5 (NSMemOneIff.injective_eqOne _) (surjective_eqEq A B ι)]
omit [Fintype κ] in
private theorem carrierEq_eq_carrierEq5 (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    carrierEqAbsExists A B (S ⊓ T) = carrierEqAbsExists A B S ⊓ carrierEqAbsExists A B T := by
  rw [carrierEq_eq_eqOne_one, carrierEq_eq_eqOne_one, carrierEq_eq_eqOne_one, NSMemOneIff.eq476 (NSMemOneIff.injective_eqOne _)]
omit [Fintype κ] in
private theorem carrierEq_eq_carrierEq2 (S T : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    carrierEqAbsExists A B (S ⊔ T) = carrierEqAbsExists A B S ⊔ carrierEqAbsExists A B T := by
  simp only [carrierEq_eq_eqOne_one, NSMemOneIff.eq435 (surjective_eqEq A B ι)]
omit [Fintype κ] in
private theorem mem_carrierEq_top_iff {x : ι × κ → M.W} : x ∈ carrierEqAbsExists A B ⊤ ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
omit [Fintype κ] in
private theorem mem_carrierEq_bot_iff_eq_mem (hBA : B.1 ≤ A.1) {x : ι × κ → M.W} :
    x ∈ carrierEqAbsExists A B ⊥ ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 :=
  ⟨fun ⟨_, hx⟩ i => (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun hx i),
    fun h => ⟨fun i => hBA (h i), funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (h i)⟩⟩
private theorem mem_eqGt_one_iff_eq_gt [Fintype ι] {x : ι × κ → M.W} :
    x ∈ ((Sub.piProd fun _ : ι => A).pullback (selMat R Prod.swap)).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.mem_pullback_selMat_one.trans Sub.mem_piProd_one_iff_eq_gt
private theorem carrierEq_eq_top_eq [Fintype ι] :
    carrierEqAbsExists A B (ι := ι) ⊤ = ((Sub.piProd fun _ : ι => A).pullback (selMat R Prod.swap)).1 :=
  Submodule.ext fun _ => (mem_carrierEq_top_iff A B).trans (mem_eqGt_one_iff_eq_gt A).symm
private theorem carrierEq_eq_bot_eq [Fintype ι] (hBA : B ≤ A) :
    carrierEqAbsExists A B (ι := ι) ⊥ = ((Sub.piProd fun _ : ι => B).pullback (selMat R Prod.swap)).1 :=
  Submodule.ext fun _ => (mem_carrierEq_bot_iff_eq_mem A B hBA).trans (mem_eqGt_one_iff_eq_gt B).symm
open Classical in
private theorem carrierEq_map_actOn_eq [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    carrierEqAbsExists A B (S.map (actOn _ t)) =
      (carrierEqAbsExists A B S).map (actOn M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊔ carrierEqAbsExists A B ⊥ := by
  simp only [carrierEq_eq_eqOne_one]
  exact NSMemOneIff.map_eq_map11 (surjective_eqEq A B ι) (NSMemOneIff.actOn_comp_compLeft_eq_compLeft_comp_actOn _ t) (NSMemOneIff.actOn_kroneckerMap_mul_one _ t) S
open Classical in
private theorem carrierEq_comap_actOn_eq [Fintype ι] (t : Matrix ι' ι R) (S : Submodule R (ι' → A.1 ⧸ B.1.comap A.1.subtype)) :
    carrierEqAbsExists A B (S.comap (actOn _ t)) =
      (carrierEqAbsExists A B S).comap (actOn M.W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R))) ⊓ carrierEqAbsExists A B ⊤ := by
  simp only [carrierEq_eq_eqOne_one]
  exact NSMemOneIff.eq230 (NSMemOneIff.injective_eqOne _) (NSMemOneIff.actOn_comp_compLeft_eq_compLeft_comp_actOn _ t) (NSMemOneIff.actOn_kroneckerMap_mul_one _ t) S
omit [Fintype κ] in
private theorem carrierEq_eq_carrierEq_top (X : Submodule R (ι × κ → M.W)) :
    ∃ S, carrierEqAbsExists A B S = X ⊓ carrierEqAbsExists A B ⊤ ⊔ carrierEqAbsExists A B ⊥ := by
  simp only [carrierEq_eq_eqOne_one]
  exact ⟨_, NSMemOneIff.comap_map_eq_top X⟩
end Sec155
theorem botMem_one_comap_one (A B : M.Sub κ) (hBA : B ≤ A) : Bot_memFintypeBot R (A.1 ⧸ B.1.comap A.1.subtype)
    fun ι => {S | carrierEqAbsExists A B S ∈ M.D (ι × κ)} := by
  have top : ∀ ι [Fintype ι], carrierEqAbsExists A B ⊤ ∈ M.D (ι × κ) := fun ι _ => by
    rw [carrierEq_eq_top_eq]
    exact Subtype.prop _
  have bot : ∀ ι [Fintype ι], carrierEqAbsExists A B ⊥ ∈ M.D (ι × κ) := fun ι _ => by
    rw [carrierEq_eq_bot_eq A B hBA]
    exact Subtype.prop _
  refine ⟨bot, fun hS hT => ?_, fun hS hT => ?_, fun t _ hS => ?_, fun t _ hS => ?_⟩ <;> rw [Set.mem_ofPred_eq]
  · exact carrierEq_eq_carrierEq5 A B _ _ ▸ M.inf_mem hS hT
  · exact carrierEq_eq_carrierEq2 A B _ _ ▸ M.sup_mem hS hT
  · exact carrierEq_map_actOn_eq A B t _ ▸ M.sup_mem (M.map_mem _ hS) (bot _)
  · exact carrierEq_comap_actOn_eq A B t _ ▸ M.inf_mem (M.fintypeMatrixMemImpComap _ hS) (top _)
def fn148 (A B : M.Sub κ) (hBA : B ≤ A) : LatticeSystem.{u} R :=
  ofData (A.1 ⧸ B.1.comap A.1.subtype) (fun ι => {S | carrierEqAbsExists A B S ∈ M.D (ι × κ)}) (botMem_one_comap_one A B hBA)
def iInfOneComap {I : Type} {M : I → LatticeSystem.{u} R} {ι : Type} (S : ∀ i, (M i).Sub ι) : (piProd M).Sub ι :=
  ⟨(⨅ i, (S i).1.comap ((LinearMap.proj i : (∀ i, (M i).W) →ₗ[R] (M i).W).compLeft ι) :
    Submodule R (ι → ∀ i, (M i).W)), S, fun _ => Submodule.mem_iInf _⟩
section Sec64
variable {I : Type} {N : I → LatticeSystem.{u} R}
omit [Fintype ι] in
theorem mem_iInf_one_iff_eq_gt_mem {S : ∀ i, (N i).Sub ι} {x} : x ∈ (iInfOneComap S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf (M := ι → ∀ i, (N i).W) _
omit [Fintype ι] in
private theorem sub_mem_iInf_one (i : I) (x : ι → (N i).W) :
    ∃ y : ι → ∀ i, (N i).W, ∀ S : ∀ i, (N i).Sub ι, y ∈ (iInfOneComap S).1 ↔ x ∈ (S i).1 := by
  classical
  refine ⟨fun k => Pi.single i (x k), fun S => mem_iInf_one_iff_eq_gt_mem.trans ⟨fun h => by simpa using h i, fun h j => ?_⟩⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa using h
  · simp only [Pi.single_eq_of_ne hj]
    exact (S j).1.zero_mem
omit [Fintype ι] in
theorem bijective_iInf_sub_imp : Function.Bijective (iInfOneComap : (∀ i, (N i).Sub ι) → (piProd N).Sub ι) := by
  refine ⟨fun S T e => funext fun i => Sub.ext fun x => ?_,
    fun ⟨A, S, hS⟩ => ⟨S, Sub.ext fun x => mem_iInf_one_iff_eq_gt_mem.trans (hS x).symm⟩⟩
  obtain ⟨y, hy⟩ := sub_mem_iInf_one i x
  rw [← hy, ← hy, e]
theorem iInf_le_iInf_iff {S T : ∀ i, (N i).Sub ι} : iInfOneComap S ≤ iInfOneComap T ↔ S ≤ T := by
  refine ⟨fun h i x hx => ?_, fun h x hx => mem_iInf_one_iff_eq_gt_mem.2 fun i => h i (mem_iInf_one_iff_eq_gt_mem.1 hx i)⟩
  obtain ⟨y, hy⟩ := sub_mem_iInf_one i x
  exact (hy T).1 (h ((hy S).2 hx))
private def iInf3 : (∀ i, (N i).Sub ι) ≃o (piProd N).Sub ι := ⟨Equiv.ofBijective iInfOneComap bijective_iInf_sub_imp, iInf_le_iInf_iff⟩
theorem iInf_eq_iInf11 (S T : ∀ i, (N i).Sub ι) : iInfOneComap (S ⊓ T) = iInfOneComap S ⊓ iInfOneComap T := iInf3.map_inf S T
theorem iInf_eq_iInf10 (S T : ∀ i, (N i).Sub ι) : iInfOneComap (S ⊔ T) = iInfOneComap S ⊔ iInfOneComap T := iInf3.map_sup S T
theorem iInf_top_sub_eq : iInfOneComap (⊤ : ∀ i, (N i).Sub ι) = ⊤ := iInf3.map_top
theorem iInf_bot_sub_eq : iInfOneComap (⊥ : ∀ i, (N i).Sub ι) = ⊥ := iInf3.map_bot
theorem iInf_eq_gt_map (t : Matrix κ ι R) (S : ∀ i, (N i).Sub ι) : iInfOneComap (fun i => (S i).map t) = (iInfOneComap S).map t := by
  refine Sub.ext fun x => mem_iInf_one_iff_eq_gt_mem.trans ⟨fun hx => ?_, ?_⟩
  · choose y hy e using hx
    exact ⟨fun k i => y i k, mem_iInf_one_iff_eq_gt_mem.2 hy,
      funext fun k => funext fun i => congrFun ((NSMemOneIff.actOn_eq t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, mem_iInf_one_iff_eq_gt_mem.1 hy i, (NSMemOneIff.actOn_eq t y i).symm⟩
theorem iInf_eq_gt_pullback (t : Matrix κ ι R) (S : ∀ i, (N i).Sub κ) :
    iInfOneComap (fun i => (S i).pullback t) = (iInfOneComap S).pullback t :=
  Sub.ext fun x => mem_iInf_one_iff_eq_gt_mem.trans <| (forall_congr' fun i =>
    iff_of_eq (congrArg (· ∈ (S i).1) (NSMemOneIff.actOn_eq t x i).symm)).trans (Sub.mem_pullback_one_iff_actOn_mem_one.trans mem_iInf_one_iff_eq_gt_mem).symm
def omitFintypeTheorem (A : (piProd N).Sub ι) (i : I) : (N i).Sub ι := A.2.choose i
omit [Fintype ι] in
theorem iInf_omitFintype_eq (A : (piProd N).Sub ι) : iInfOneComap (omitFintypeTheorem A) = A :=
  Sub.ext fun x => mem_iInf_one_iff_eq_gt_mem.trans (A.2.choose_spec x).symm
omit [Fintype ι] in
theorem omitFintype_iInf_eq (S : ∀ i, (N i).Sub ι) : omitFintypeTheorem (iInfOneComap S) = S := bijective_iInf_sub_imp.1 (iInf_omitFintype_eq _)
def Hom.appEqIInf (φ : ∀ i, M.Hom (N i)) : M.Hom (piProd N) where
  app ι _ :=
    { toFun A := iInfOneComap fun i => (φ i).app ι A
      map_sup' A B := by rw [← iInf_eq_iInf10]; congr; funext i; exact (φ i).appEqApp2 A B
      map_inf' A B := by rw [← iInf_eq_iInf11]; congr; funext i; exact (φ i).app_eq_app A B
      map_top' := by rw [← iInf_top_sub_eq]; congr; funext i; exact (φ i).app_top_eq_top
      map_bot' := by rw [← iInf_bot_sub_eq]; congr; funext i; exact (φ i).appBotEqBot }
  fintypeMatrix2 t A := (congrArg iInfOneComap (funext fun i => (φ i).fintypeMatrix2 t A)).trans (iInf_eq_gt_map t _)
  fintypeMatrix3 t A := (congrArg iInfOneComap (funext fun i => (φ i).fintypeMatrix3 t A)).trans (iInf_eq_gt_pullback t _)
theorem Hom.appEq_app_eq_iInf (φ : ∀ i, M.Hom (N i)) (A : M.Sub ι) : (Hom.appEqIInf φ).app ι A = iInfOneComap fun i => (φ i).app ι A := rfl
theorem app_iInf_eq (i : I) : ∃ φ : (piProd N).Hom (N i), ∀ ι [Fintype ι] S, φ.app ι (iInfOneComap S) = S i := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => omitFintypeTheorem A i, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => congrFun (omitFintype_iInf_eq S) i⟩
  · rw [← iInf_omitFintype_eq A, ← iInf_omitFintype_eq B, ← iInf_eq_iInf10]
    simp only [omitFintype_iInf_eq, Pi.sup_apply]
  · rw [← iInf_omitFintype_eq A, ← iInf_omitFintype_eq B, ← iInf_eq_iInf11]
    simp only [omitFintype_iInf_eq, Pi.inf_apply]
  · rw [← iInf_top_sub_eq]
    exact congrFun (omitFintype_iInf_eq _) i
  · rw [← iInf_bot_sub_eq]
    exact congrFun (omitFintype_iInf_eq _) i
  · change omitFintypeTheorem (A.map t) i = (omitFintypeTheorem A i).map t
    rw [← iInf_omitFintype_eq A, ← iInf_eq_gt_map, omitFintype_iInf_eq, omitFintype_iInf_eq]
  · change omitFintypeTheorem (A.pullback t) i = (omitFintypeTheorem A i).pullback t
    rw [← iInf_omitFintype_eq A, ← iInf_eq_gt_pullback, omitFintype_iInf_eq, omitFintype_iInf_eq]
end Sec64
section ImpImp2
variable {A B : M.Sub κ} {hBA : B ≤ A}
def carrierEqOneDef (S : (fn148 A B hBA).Sub ι) : M.Sub (ι × κ) := ⟨carrierEqAbsExists A B S.1, S.2⟩
def Sub.eqGt15 (ι : Type) [Fintype ι] (A : M.Sub κ) : M.Sub (ι × κ) := (Sub.piProd fun _ : ι => A).pullback (selMat R Prod.swap)
theorem Sub.mem_eqGt_one_iff_eq_gt {A : M.Sub κ} {x} : x ∈ (A.eqGt15 ι).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.mem_pullback_selMat_one.trans Sub.mem_piProd_one_iff_eq_gt
theorem carrierEq_le_carrierEq_iff3 {S T : (fn148 A B hBA).Sub ι} : carrierEqOneDef S ≤ carrierEqOneDef T ↔ S ≤ T := carrierEq_le_carrierEq_iff_le A B
theorem carrierEq_eq_carrierEq3 (S T : (fn148 A B hBA).Sub ι) : carrierEqOneDef (S ⊓ T) = carrierEqOneDef S ⊓ carrierEqOneDef T :=
  Subtype.ext (carrierEq_eq_carrierEq5 A B S.1 T.1)
theorem carrierEq_eq_carrierEq4 (S T : (fn148 A B hBA).Sub ι) : carrierEqOneDef (S ⊔ T) = carrierEqOneDef S ⊔ carrierEqOneDef T :=
  Subtype.ext (carrierEq_eq_carrierEq2 A B S.1 T.1)
theorem carrierEq_top_sub_eq : carrierEqOneDef (⊤ : (fn148 A B hBA).Sub ι) = A.eqGt15 ι := Subtype.ext (carrierEq_eq_top_eq A B)
theorem carrierEq_bot_sub_eq : carrierEqOneDef (⊥ : (fn148 A B hBA).Sub ι) = B.eqGt15 ι := Subtype.ext (carrierEq_eq_bot_eq A B hBA)
open Classical in
theorem carrierEq_map_eq_carrierEq {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (fn148 A B hBA).Sub ι) :
    carrierEqOneDef (S.map t) = (carrierEqOneDef S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.eqGt15 ι' :=
  Subtype.ext ((carrierEq_map_actOn_eq A B t S.1).trans (congrArg _ (carrierEq_eq_bot_eq A B hBA)))
open Classical in
theorem carrierEq_pullback_eq_carrierEq {ι' : Type} [Fintype ι'] (t : Matrix ι' ι R) (S : (fn148 A B hBA).Sub ι') :
    carrierEqOneDef (S.pullback t) = (carrierEqOneDef S).pullback (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.eqGt15 ι :=
  Subtype.ext ((carrierEq_comap_actOn_eq A B t S.1).trans (congrArg _ (carrierEq_eq_top_eq A B)))
theorem carrierEq_eq_eqGt (hBA : B ≤ A) (X : M.Sub (ι × κ)) :
    ∃ S : (fn148 A B hBA).Sub ι, carrierEqOneDef S = X ⊓ A.eqGt15 ι ⊔ B.eqGt15 ι := by
  obtain ⟨S, hS⟩ := carrierEq_eq_carrierEq_top A B X.1
  rw [carrierEq_eq_top_eq, carrierEq_eq_bot_eq A B hBA] at hS
  have mem : carrierEqAbsExists A B S ∈ M.D (ι × κ) := Set.mem_of_eq_of_mem hS (X ⊓ A.eqGt15 ι ⊔ B.eqGt15 ι).2
  exact ⟨⟨S, mem⟩, Subtype.ext hS⟩
def theoremSubCarrierEq (hBA : B ≤ A) (X : M.Sub (ι × κ)) : (fn148 A B hBA).Sub ι := (carrierEq_eq_eqGt hBA X).choose
theorem carrierEq_theoremSub_eq_eqGt (X : M.Sub (ι × κ)) : carrierEqOneDef (theoremSubCarrierEq hBA X) = X ⊓ A.eqGt15 ι ⊔ B.eqGt15 ι :=
  (carrierEq_eq_eqGt hBA X).choose_spec
private theorem injective_carrierEq_sub_imp : Function.Injective (carrierEqOneDef : (fn148 A B hBA).Sub ι → _) :=
  fun _ _ e => le_antisymm (carrierEq_le_carrierEq_iff3.1 e.le) (carrierEq_le_carrierEq_iff3.1 e.ge)
private theorem carrierEq_theoremSub_eq {X : M.Sub (ι × κ)} (hB : B.eqGt15 ι ≤ X) (hA : X ≤ A.eqGt15 ι) :
    carrierEqOneDef (theoremSubCarrierEq hBA X) = X := by rw [carrierEq_theoremSub_eq_eqGt, inf_eq_left.2 hA, sup_eq_left.2 hB]
private theorem eqGt_le_carrierEq (S : (fn148 A B hBA).Sub ι) : B.eqGt15 ι ≤ carrierEqOneDef S :=
  carrierEq_bot_sub_eq.ge.trans (carrierEq_le_carrierEq_iff3.2 bot_le)
private theorem carrierEq_le_eqGt (S : (fn148 A B hBA).Sub ι) : carrierEqOneDef S ≤ A.eqGt15 ι :=
  (carrierEq_le_carrierEq_iff3.2 le_top).trans carrierEq_top_sub_eq.le
theorem theoremSub_le_theoremSub {X Y : M.Sub (ι × κ)} (h : X ≤ Y) : theoremSubCarrierEq hBA X ≤ theoremSubCarrierEq hBA Y :=
  carrierEq_le_carrierEq_iff3.1 (by rw [carrierEq_theoremSub_eq_eqGt, carrierEq_theoremSub_eq_eqGt]; exact sup_le_sup_right (inf_le_inf_right _ h) _)
private theorem Hom.app_eqGt_eq_app_eqGt {N : LatticeSystem.{u} R} (φ : M.Hom N) (A : M.Sub κ) :
    φ.app _ (A.eqGt15 ι) = (φ.app κ A).eqGt15 ι := by rw [Sub.eqGt15, φ.fintypeMatrix3, φ.app_piProd_eq_piProd_eq_gt_app, Sub.eqGt15]
theorem Hom.eq449 {N : LatticeSystem.{u} R} (φ : M.Hom N) (hBA : B ≤ A) {A' B' : N.Sub κ} (hA : φ.app κ A = A')
    (hB : φ.app κ B = B') (h' : B' ≤ A') : ∃ ψ : (fn148 A B hBA).Hom (fn148 A' B' h'),
      ∀ ι [Fintype ι] S, carrierEqOneDef (ψ.app ι S) = φ.app _ (carrierEqOneDef S) := by
  subst hA hB
  have trace : ∀ ι [Fintype ι] (S : (fn148 A B hBA).Sub ι), ∃ T : (fn148 _ _ h').Sub ι, carrierEqOneDef T = φ.app _ (carrierEqOneDef S) :=
    fun ι _ S => ⟨_, carrierEq_theoremSub_eq ((φ.app_eqGt_eq_app_eqGt B).ge.trans (φ.mono (eqGt_le_carrierEq S)))
      ((φ.mono (carrierEq_le_eqGt S)).trans (φ.app_eqGt_eq_app_eqGt A).le)⟩
  choose ψ lift using trace
  refine ⟨⟨fun ι _ => ⟨⟨⟨ψ ι, fun S T => injective_carrierEq_sub_imp ?_⟩,
    fun S T => injective_carrierEq_sub_imp ?_⟩, injective_carrierEq_sub_imp ?_, injective_carrierEq_sub_imp ?_⟩,
    fun t S => injective_carrierEq_sub_imp ?_, fun t S => injective_carrierEq_sub_imp ?_⟩, lift⟩
  · simp only [lift, carrierEq_eq_carrierEq4, appEqApp2]
  · simp only [lift, carrierEq_eq_carrierEq3, app_eq_app]
  · simp only [lift, carrierEq_top_sub_eq, app_eqGt_eq_app_eqGt]
  · simp only [lift, carrierEq_bot_sub_eq, app_eqGt_eq_app_eqGt]
  · refine (lift _ _).trans ?_
    rw [carrierEq_map_eq_carrierEq, carrierEq_map_eq_carrierEq, appEqApp2, φ.fintypeMatrix2, app_eqGt_eq_app_eqGt]
    exact congrArg (fun X => Sub.map _ X ⊔ _) (lift _ S).symm
  · refine (lift _ _).trans ?_
    rw [carrierEq_pullback_eq_carrierEq, carrierEq_pullback_eq_carrierEq, app_eq_app, φ.fintypeMatrix3, app_eqGt_eq_app_eqGt]
    exact congrArg (fun X => Sub.pullback _ X ⊓ _) (lift _ S).symm
theorem SysAction.eq449 {G : Type} [Group G] (a : SysAction G M) (hBA : B ≤ A) (hA : ∀ g, (a.hom g).app κ A = A)
    (hB : ∀ g, (a.hom g).app κ B = B) : ∃ b : SysAction G (fn148 A B hBA),
      ∀ g ι [Fintype ι] S, carrierEqOneDef ((b.hom g).app ι S) = (a.hom g).app _ (carrierEqOneDef S) := by
  choose ψ hψ using fun g => (a.hom g).eq449 hBA (hA g) (hB g) hBA
  refine ⟨⟨ψ, fun ι _ S => injective_carrierEq_sub_imp ?_, fun g h ι _ S => injective_carrierEq_sub_imp ?_⟩, hψ⟩
  · rw [hψ, a.one]
  · rw [hψ, hψ, hψ, a.mul]
end ImpImp2
theorem Hom.app_iInf_eq_iInf_eq_gt_app {I : Type} {N N' : I → LatticeSystem.{u} R} (φ : ∀ i, (N i).Hom (N' i)) :
    ∃ Φ : (piProd N).Hom (piProd N'), ∀ ι [Fintype ι] S, Φ.app ι (iInfOneComap S) = iInfOneComap fun i => (φ i).app ι (S i) := by
  choose π hπ using fun i => app_iInf_eq (N := N) i
  exact ⟨Hom.appEqIInf fun i => (φ i).comp (π i), fun ι _ S => by simp only [Hom.appEq_app_eq_iInf, Hom.comp_app_eq_app, hπ]⟩
end LatticeSystem

end CoreLib
