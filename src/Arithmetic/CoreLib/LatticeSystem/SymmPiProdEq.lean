module

public import Arithmetic.CoreLib.FinSystem.FintypeSubImp
public import Arithmetic.CoreLib.FinSystem.FintypeSubImpImports

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u
variable {R : Type} [CommRing R] {ι ι' : Type}

open Classical in
def eqOneZeroSectionModule (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if q.2 = p.2 then t p.1 q.1 else 0

section Module
variable {W : Type u} [AddCommGroup W] [Module R W] {κ : Type}

def orderIsoMapComapCurrySymm : Submodule R (ι → κ → W) ≃o Submodule R (ι × κ → W) :=
  (Submodule.orderIsoMapComap (LinearEquiv.curry R W ι κ)).symm

theorem mem_orderIso_iff_eq {A : Submodule R (ι → κ → W)} {x : ι × κ → W} :
    x ∈ orderIsoMapComapCurrySymm A ↔ (fun i k => x (i, k)) ∈ A := Iff.rfl

variable [Fintype ι] [Fintype κ]

theorem eq_gt_actOn_eqOne (t : Matrix ι' ι R) (x : ι × κ → W) :
    (fun j k => actOn W (eqOneZeroSectionModule κ t) x (j, k)) = actOn (κ → W) t fun i k => x (i, k) := by
  classical
  funext j k
  simp [actOn_eq_sum_smul, eqOneZeroSectionModule, Fintype.sum_prod_type, Finset.sum_apply]

theorem orderIso_comap_actOn_imp (t : Matrix ι' ι R) (B : Submodule R (ι' → κ → W)) :
    orderIsoMapComapCurrySymm (B.comap (actOn (κ → W) t)) = (orderIsoMapComapCurrySymm B).comap (actOn W (eqOneZeroSectionModule κ t)) := by
  ext x
  rw [mem_orderIso_iff_eq, Submodule.mem_comap, Submodule.mem_comap, mem_orderIso_iff_eq, eq_gt_actOn_eqOne]

theorem orderIso_map_actOn_imp (t : Matrix ι' ι R) (A : Submodule R (ι → κ → W)) :
    orderIsoMapComapCurrySymm (A.map (actOn (κ → W) t)) = (orderIsoMapComapCurrySymm A).map (actOn W (eqOneZeroSectionModule κ t)) := by
  ext y
  constructor
  · rintro ⟨x, hx, e⟩
    refine ⟨fun p => x p.1 p.2, hx, funext fun p => ?_⟩
    exact (congrFun₂ (eq_gt_actOn_eqOne t fun p => x p.1 p.2) p.1 p.2).trans (congrFun₂ e p.1 p.2)
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, (eq_gt_actOn_eqOne t x).symm⟩
end Module

namespace LatticeSystem
variable (M : LatticeSystem.{u} R) (κ : Type) [Fintype κ]

theorem botMem_imp_eq_gt : Bot_memFintypeBot R (κ → M.W) fun ι => {A | orderIsoMapComapCurrySymm A ∈ M.D (ι × κ)} where
  bot_mem ι _ := by
    rw [Set.mem_ofPred_eq, OrderIso.map_bot]; exact M.bot_mem _
  inf_mem hA hB := by
    rw [Set.mem_ofPred_eq, OrderIso.map_inf]; exact M.inf_mem hA hB
  sup_mem hA hB := by
    rw [Set.mem_ofPred_eq, OrderIso.map_sup]; exact M.sup_mem hA hB
  map_mem t _ hA := by
    rw [Set.mem_ofPred_eq, orderIso_map_actOn_imp]; exact M.map_mem _ hA
  fintypeMatrixMemImpComap t _ hB := by
    rw [Set.mem_ofPred_eq, orderIso_comap_actOn_imp]; exact M.fintypeMatrixMemImpComap _ hB

def power2 : LatticeSystem.{u} R := ofData (κ → M.W) (fun ι => {A | orderIsoMapComapCurrySymm A ∈ M.D (ι × κ)}) (botMem_imp_eq_gt M κ)

variable {M κ} [Fintype ι] [Fintype ι']

def flat : (M.power2 κ).Sub ι ≃o M.Sub (ι × κ) where
  toFun A := ⟨orderIsoMapComapCurrySymm (W := M.W) A.1, A.2⟩
  invFun B := ⟨(orderIsoMapComapCurrySymm (W := M.W)).symm B.1, (congrArg (· ∈ M.D _) (orderIsoMapComapCurrySymm.apply_symm_apply B.1)).mpr B.2⟩
  left_inv A := Subtype.ext ((orderIsoMapComapCurrySymm (W := M.W)).symm_apply_apply A.1)
  right_inv B := Subtype.ext ((orderIsoMapComapCurrySymm (W := M.W)).apply_symm_apply B.1)
  map_rel_iff' := (orderIsoMapComapCurrySymm (W := M.W)).le_iff_le

theorem mem_flat_one_iff_elim {A : (M.power2 κ).Sub ι} {x : ι × κ → M.W} : x ∈ (flat A).1 ↔ (fun i k => x (i, k)) ∈ A.1 :=
  Iff.rfl

theorem mem_symm_power2_sub {B : M.Sub (ι × κ)} {x : ι → κ → M.W} :
    x ∈ (flat.symm B : (M.power2 κ).Sub ι).1 ↔ (fun p : ι × κ => x p.1 p.2) ∈ B.1 := by
  rw [← flat.apply_symm_apply B, mem_flat_one_iff_elim, flat.symm_apply_apply]

theorem flat_map_eq_flat (t : Matrix ι' ι R) (A : (M.power2 κ).Sub ι) : flat (A.map t) = (flat A).map (eqOneZeroSectionModule κ t) :=
  Subtype.ext (orderIso_map_actOn_imp (W := M.W) t A.1)

theorem flat_pullback_eq_flat (t : Matrix ι' ι R) (B : (M.power2 κ).Sub ι') :
    flat (B.pullback t) = (flat B).pullback (eqOneZeroSectionModule κ t) := Subtype.ext (orderIso_comap_actOn_imp (W := M.W) t B.1)

def symmPiProdEq (κ : Type) [Fintype κ] (A : M.Sub ι) : (M.power2 κ).Sub ι := flat.symm (Sub.piProd fun _ : κ => A)

theorem flat_symmPi_eq_piProd_eq_gt (A : M.Sub ι) : flat (symmPiProdEq κ A) = Sub.piProd fun _ : κ => A := flat.apply_symm_apply _

theorem mem_symmPi_one_iff {A : M.Sub ι} {x : ι → κ → M.W} : x ∈ (symmPiProdEq κ A).1 ↔ ∀ k, (fun i => x i k) ∈ A.1 :=
  mem_symm_power2_sub.trans Sub.mem_piProd_one_iff_eq_gt

omit [Fintype κ] [Fintype ι'] in
theorem eq_gt_actOn_imp (t : Matrix ι' ι R) (x : ι → κ → M.W) (k : κ) :
    (fun j => actOn (κ → M.W) t x j k) = actOn M.W t fun i => x i k := by
  funext j
  simp [actOn_eq_sum_smul, Finset.sum_apply]

theorem symmPi_pullback_eq_symmPi (t : Matrix ι' ι R) (B : M.Sub ι') : symmPiProdEq κ (B.pullback t) = (symmPiProdEq κ B).pullback t :=
  Sub.ext fun x => mem_symmPi_one_iff.trans <| Iff.symm <| mem_symmPi_one_iff.trans <| forall_congr' fun k =>
    iff_of_eq (congrArg (· ∈ B.1) (eq_gt_actOn_imp t x k))

theorem symmPi_map_eq_symmPi (t : Matrix ι' ι R) (A : M.Sub ι) : symmPiProdEq κ (A.map t) = (symmPiProdEq κ A).map t := by
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx e using fun k => Sub.mem_map_one_iff_exists_mem_one.1 (mem_symmPi_one_iff.1 hy k)
    exact ⟨fun i k => x k i, mem_symmPi_one_iff.2 hx,
      funext fun j => funext fun k => congrFun ((eq_gt_actOn_imp t (fun i k => x k i) k).trans (e k)) j⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_symmPi_one_iff.2 fun k => ⟨_, mem_symmPi_one_iff.1 hx k, (eq_gt_actOn_imp t x k).symm⟩

def appEqMap_sup' (M : LatticeSystem.{u} R) (κ : Type) [Fintype κ] : M.Hom (M.power2 κ) where
  app _ _ :=
    { toFun := symmPiProdEq κ
      map_sup' A B := by rw [symmPiProdEq, Sub.piProd_eq_gt_eq, OrderIso.map_sup]; rfl
      map_inf' A B := by rw [symmPiProdEq, Sub.piProd_eq_gt_eq_piProd, OrderIso.map_inf]; rfl
      map_top' := by rw [symmPiProdEq, Sub.piProd_eq_gt_top, OrderIso.map_top]
      map_bot' := by rw [symmPiProdEq, Sub.piProd_eq_gt_bot, OrderIso.map_bot] }
  fintypeMatrix2 := symmPi_map_eq_symmPi
  fintypeMatrix3 := symmPi_pullback_eq_symmPi
end LatticeSystem

namespace FinSystem
variable (M : FinSystem.{u} R) (κ : Type) [Fintype κ]
open LatticeSystem

theorem fintypeSub_power2_eq_gt : FintypeSubLe (M.toLatticeSystem.power2 κ) fun A B => M.rel (flat A) (flat B) where
  rel2 h := M.rel2 (flat.monotone h)
  fintypeSubRelEqRel A B := by rw [OrderIso.map_inf, M.fintypeSubRelEqRel]
  rel_add h h' := M.rel_add (flat.monotone h) (flat.monotone h')
  rel_map t A B := by rw [OrderIso.map_sup, flat_map_eq_flat, flat_pullback_eq_flat, M.rel_map]

theorem strictFintype_ofData_power2_eq :
    StrictFintypeSub (LatticeSystemRelFintypeSubImp.ofData (M.toLatticeSystem.power2 κ) (fun A B => M.rel (flat A) (flat B)) (fintypeSub_power2_eq_gt M κ)) where
  strict h := flat.le_iff_le.1 (M.strict h)
  complete :=
    { up A mono fin := by
        obtain ⟨B, hB⟩ := M.complete.up (fun n => flat (A n)) (flat.monotone.comp mono) fin
        exact ⟨flat.symm B, by simpa only [OrderIso.apply_symm_apply] using hB⟩
      down A anti fin := by
        obtain ⟨B, hB⟩ := M.complete.down (fun n => flat (A n)) (flat.monotone.comp_antitone anti) fin
        exact ⟨flat.symm B, by simpa only [OrderIso.apply_symm_apply] using hB⟩ }
  fin := rel_ne6 _ _

def power2 : FinSystem.{u} R :=
  FinSystem.ofData (LatticeSystemRelFintypeSubImp.ofData (M.toLatticeSystem.power2 κ) (fun A B => M.rel (flat A) (flat B)) (fintypeSub_power2_eq_gt M κ)) (strictFintype_ofData_power2_eq M κ)

variable {M κ} [Fintype ι]

theorem dimOf_eq_power2_eq (A : (M.toLatticeSystem.power2 κ).Sub ι) : dimOf (M := M.power2 κ) A = dimOf (M := M) (flat A) := by
  change (M.rel (flat A) (flat ⊥)).toReal = _
  rw [OrderIso.map_bot, dimOf]
end FinSystem
end CoreLib
