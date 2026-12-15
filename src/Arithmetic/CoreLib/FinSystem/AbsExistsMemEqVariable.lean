module

public import Arithmetic.CoreLib.FinSystem.TotalOfEqTotalOf
public import Arithmetic.CoreLib.FinSystem.Closed2EqGtAbs

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u
open LatticeSystem LatticeSystem.Sub

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem LatticeSystem.Sub.mem_one_iff_eq2 {M : LatticeSystem.{u} R} {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.fn169 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr mem_piProd_one_iff_eq_gt (mem_pullback_one_iff_actOn_mem_one.trans ?_)
  rw [actOn_eq_gt Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact mem_piProd_one_iff_eq_gt

namespace LatticeSystem.Closed2
variable {M : LatticeSystem.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : LatticeSystem.Closed2 𝒲)
include c
theorem aux410 (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix ι ι R) _ (c.bot ι)
theorem pow_mem_pow2 {U : M.Sub Unit} (h : U ∈ 𝒲 Unit) : U.pow ι ∈ 𝒲 ι := by
  rw [pow_eq_eq]
  exact Finset.inf_induction (c.aux410 ι) c.inf fun _ _ => c.comap _ _ h
end LatticeSystem.Closed2

namespace FinSystem
variable {M : FinSystem.{u} R} {𝒲 h6 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

namespace Indep
variable (h : M.Indep 𝒲 h6) (c : LatticeSystem.Closed2 𝒲) (c' : LatticeSystem.Closed2 h6)
include h c c'
theorem pow_eq_pow {S S' : M.Sub ι} (hS : S ∈ 𝒲 ι) (hS' : S' ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h6 Unit) :
    (S ⊔ S') ⊓ U.pow ι = S ⊓ U.pow ι ⊔ S' ⊓ U.pow ι := by
  refine (eq282 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).symm
  have h₁ := dimOf_add_dimOf_eq_dimOf_add_dimOf (S ⊓ U.pow ι) (S' ⊓ U.pow ι)
  rw [← inf_inf_distrib_right, h.dimOf_eq_pow_eq_dimOf_mul_dimOf c c' hS hU, h.dimOf_eq_pow_eq_dimOf_mul_dimOf c c' hS' hU,
    h.dimOf_eq_pow_eq_dimOf_mul_dimOf c c' (c.inf _ hS _ hS') hU] at h₁
  rw [h.dimOf_eq_pow_eq_dimOf_mul_dimOf c c' (c.sup _ hS _ hS') hU, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (dimOf_add_dimOf_eq_dimOf_add_dimOf S S')]
  exact le_of_eq (by ring)
theorem map_pow_eq_pow (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h6 Unit) :
    S.map t ⊓ U.pow κ = (S ⊓ U.pow ι).map t := by
  refine (eq282 (le_inf (map_le_map2 t inf_le_left) ((map_le_map2 t inf_le_right).trans (pow_map_le_pow t U)))
    ?_).symm
  have h₁ := dimOf_eq_dimOf_map t (S ⊓ U.pow ι)
  rw [inf_right_comm, h.dimOf_eq_pow_eq_dimOf_mul_dimOf c c' hS hU,
    h.dimOf_eq_pow_eq_dimOf_mul_dimOf c c' (c.inf _ hS _ (c.comap t _ (c.bot κ))) hU, dimOf_eq_dimOf_map t S] at h₁
  rw [h.dimOf_eq_pow_eq_dimOf_mul_dimOf c c' (c.map t _ hS) hU]
  linarith
end Indep

theorem dimOf_eq_pullback_eq_dimOf_eq_top (t : Matrix κ ι R) (B : M.Sub κ) : dimOf (M := M) (B.pullback t) =
    dimOf (M := M) ((⊤ : M.Sub ι).map t ⊓ B) + (dimOf (⊤ : M.Sub ι) - dimOf (M := M) ((⊤ : M.Sub ι).map t)) := by
  rw [dimOf_eq_dimOf_map t (B.pullback t), pullback_map_eq, inf_eq_right.2 (aux293 t bot_le), dimOf_eq_dimOf_map t ⊤, top_inf_eq]
  ring

namespace FinAddOne
variable (C : M.FinAddOne)

def absExistsFinImpSub (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.eq53.Sub ι) :=
  {X | ∃ S : Fin C.n → M.Sub ι, (∀ j, S j ∈ 𝒲 ι) ∧ X = C.eq5 S}
def absExistsMemEqVariable (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.eq53.Sub ι) :=
  {X | ∃ S ∈ 𝒲 ι, X = C.defFinAddEq ι S}

variable {C}
theorem mem56 (c : LatticeSystem.Closed2 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) (j : Fin C.n) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) :
    C.fn237 j S ∈ 𝒲 ι := c.sup _ (c.inf _ hS _ (c.pow_mem_pow2 (hC _))) _ (c.pow_mem_pow2 (hC _))

theorem closed2_absExists (c : LatticeSystem.Closed2 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) : LatticeSystem.Closed2 (C.absExistsFinImpSub 𝒲) where
  bot ι _ := ⟨fun _ => ⊥, fun _ => c.bot ι, (C.eq_bot7 fun _ => bot_le).symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.inf _ (mem56 c hC j (hS j)) _ (mem56 c hC j (hS' j)), C.eq_gt12 S S'⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.sup _ (mem56 c hC j (hS j)) _ (mem56 c hC j (hS' j)), C.eq_gt11 S S'⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.map t _ (c.inf _ (hS j) _ (c.pow_mem_pow2 (hC _))), C.map_eq_gt_map t S⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.comap t _ (mem56 c hC j (hS j)), C.pullback_eq_gt_pullback t S⟩

theorem eq_low2 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.fn237 j S).fn169 (C.fn237 j T) = (C.fn237 j S).fn169 T ⊔ C.low (ι × κ) j := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨h₁, h₂⟩ := mem_one_iff_eq2.1 hx
    choose y hy z hz e using fun i => mem_one_iff_exists_mem_one_exists.1 (h₂ i)
    refine mem_one_iff_exists_mem_one_exists.2 ⟨fun p => y p.1 p.2, mem_one_iff_eq2.2 ⟨fun k => ?_, fun i => (hy i).1⟩, fun p => z p.1 p.2,
      mem_one_iff_eq_gt_mem.2 fun p => mem_one_iff_eq_gt_mem.1 (hz p.1) p.2, funext fun p => congrFun (e p.1) p.2⟩
    have : (fun i => y i k) = (fun i => x (i, k)) - fun i => z i k :=
      funext fun i => eq_sub_of_add_eq (congrFun (e i) k)
    rw [this]
    exact Submodule.sub_mem _ (h₁ k) (C.low_le2 j S (mem_one_iff_eq_gt_mem.2 fun i => mem_one_iff_eq_gt_mem.1 (hz i) k))
  · obtain ⟨h₁, h₂⟩ := mem_one_iff_eq2.1 hx
    exact mem_one_iff_eq2.2 ⟨h₁, fun i => (le_sup_left : _ ≤ C.fn237 j T)
      ⟨h₂ i, mem_one_iff_eq_gt_mem.2 fun k => mem_one_iff_eq_gt_mem.1 (C.le179 j S (h₁ k)) i⟩⟩
  · exact mem_one_iff_eq2.2 ⟨fun k => C.low_le2 j S (mem_one_iff_eq_gt_mem.2 fun i => mem_one_iff_eq_gt_mem.1 hx (i, k)),
      fun i => C.low_le2 j T (mem_one_iff_eq_gt_mem.2 fun k => mem_one_iff_eq_gt_mem.1 hx (i, k))⟩

theorem low_eq_low3 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.fn237 j S).fn169 T ⊓ C.low (ι × κ) j = (C.low ι j).fn169 T := eq213 fun x => by
  simp only [mem_one_iff_mem_one_and_mem, mem_one_iff_eq2]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun k => mem_one_iff_eq_gt_mem.2 fun i => mem_one_iff_eq_gt_mem.1 h₂ (i, k), h₁.2⟩, fun ⟨h₁, h₂⟩ =>
    ⟨⟨fun k => C.low_le2 j S (h₁ k), h₂⟩, mem_one_iff_eq_gt_mem.2 fun p => mem_one_iff_eq_gt_mem.1 (h₁ p.2) p.1⟩⟩

theorem defFin_eq_gt2 (S : Fin C.n → M.Sub ι) (T : M.Sub κ) :
    (C.eq5 S).fn169 (C.defFinAddEq κ T) = C.eq5 fun j => (C.fn237 j (S j)).fn169 T := C.eq393 fun x => by
  have e : ∀ j, C.fn237 j ((C.fn237 j (S j)).fn169 T) = (C.fn237 j (S j)).fn169 (C.fn237 j T) := fun j => by
    rw [eq_low2, fn237, inf_eq_left.2]
    exact fun y hy => mem_one_iff_eq_gt_mem.2 fun p => mem_one_iff_eq_gt_mem.1 (C.le179 j _ ((mem_one_iff_eq2.1 hy).1 p.2)) p.1
  rw [defFin_eq_gt, mem_one_iff_eq2, mem_iff2]
  simp only [e, mem_one_iff_eq2, forall_and]
  refine and_congr ?_ ?_ <;> rw [forall_comm]
  · exact forall_congr' fun k => C.mem_iff2 (x := fun i => x (i, k))
  · exact forall_congr' fun i => C.mem_iff2 (x := fun k => x (i, k))

variable (h : M.Indep 𝒲 h6) (c : LatticeSystem.Closed2 𝒲) (c' : LatticeSystem.Closed2 h6) (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include h c hC
theorem indep_absExists : C.eq53.Indep (C.absExistsFinImpSub 𝒲) (C.absExistsMemEqVariable h6) := by
  rintro ι κ _ _ _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
  rw [defFin_eq_gt2, dimOf_eq_sum_dimOf2, dimOf_eq_sum_dimOf2, dimOf_eq_defFin_eq_dimOf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dimOf_eq, low_eq_low3, inf_eq_left.2, h _ (mem56 c hC j (hS j)) _ hT, h _ (c.pow_mem_pow2 (hC _)) _ hT,
    sub_mul]
  exact fun y hy => mem_one_iff_eq_gt_mem.2 fun p => mem_one_iff_eq_gt_mem.1 (C.le179 j _ ((mem_one_iff_eq2.1 hy).1 p.2)) p.1

include c'
theorem defFin_eq_defFin3 {S S' : M.Sub ι} (hS : S ∈ h6 ι) (hS' : S' ∈ h6 ι) :
    C.defFinAddEq ι (S ⊔ S') = C.defFinAddEq ι S ⊔ C.defFinAddEq ι S' := by
  rw [defFin_eq_gt, defFin_eq_gt, defFin_eq_gt, eq_gt11, ← eq_gt_eq10]
  congr 1
  funext j
  rw [fn237, fn237, fn237, Indep.pow_eq_pow h.symm c' c hS hS' (hC _), sup_sup_distrib_right]
theorem defFin_eq_defFin2 {S S' : M.Sub ι} (hS : S ∈ h6 ι) (hS' : S' ∈ h6 ι) :
    C.defFinAddEq ι (S ⊓ S') = C.defFinAddEq ι S ⊓ C.defFinAddEq ι S' := by
  refine eq282 ((C.defFinAddEq ι).monotone.map_inf_le S S') ?_
  have h₁ := dimOf_add_dimOf_eq_dimOf_add_dimOf (C.defFinAddEq ι S) (C.defFinAddEq ι S')
  rw [← defFin_eq_defFin3 h c c' hC hS hS', dimOf_eq_defFin_eq_dimOf, dimOf_eq_defFin_eq_dimOf, dimOf_eq_defFin_eq_dimOf, ← dimOf_add_dimOf_eq_dimOf_add_dimOf S S'] at h₁
  rw [dimOf_eq_defFin_eq_dimOf]
  linarith
theorem defFin_map_eq_defFin (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ h6 ι) :
    C.defFinAddEq κ (S.map t) = (C.defFinAddEq ι S).map t := by
  rw [defFin_eq_gt, defFin_eq_gt, map_eq_gt_map]
  refine C.eq438 fun j => ?_
  rw [← Indep.map_pow_eq_pow h.symm c' c t hS (hC _), fn237, fn237, inf_assoc, inf_idem]
theorem defFin_pullback_eq_defFin (t : Matrix κ ι R) {S : M.Sub κ} (hS : S ∈ h6 κ) :
    C.defFinAddEq ι (S.pullback t) = (C.defFinAddEq κ S).pullback t := by
  refine eq282 (C.eqDefFinEq.le_comap t S) ?_
  rw [dimOf_eq_pullback_eq_dimOf_eq_top, dimOf_eq_defFin_eq_dimOf, dimOf_eq_pullback_eq_dimOf_eq_top, ← defFin_top_eq_top, ← defFin_map_eq_defFin h c c' hC t (c'.aux410 ι),
    ← defFin_eq_defFin2 h c c' hC (c'.map t _ (c'.aux410 ι)) hS, dimOf_eq_defFin_eq_dimOf, dimOf_eq_defFin_eq_dimOf, dimOf_eq_defFin_eq_dimOf]

theorem closed2_absExists2 : LatticeSystem.Closed2 (C.absExistsMemEqVariable h6) where
  bot ι _ := ⟨⊥, c'.bot ι, C.defFin_bot_eq_bot.symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.inf _ hS _ hS', (defFin_eq_defFin2 h c c' hC hS hS').symm⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.sup _ hS _ hS', (defFin_eq_defFin3 h c c' hC hS hS').symm⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.map t _ hS, (defFin_map_eq_defFin h c c' hC t hS).symm⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.comap t _ hS, (defFin_pullback_eq_defFin h c c' hC t hS).symm⟩

theorem le211 (j : Fin C.n) {U V : M.Sub Unit} (hU : U ∈ 𝒲 Unit) (hV : V ∈ h6 Unit) :
    C.fn237 j U ⊓ C.fn237 j V ≤ C.fn237 j (U ⊓ V) := by
  have h₁ : C.fn237 j U ⊓ C.fn237 j V ≤ C.fn237 j U ⊓ V ⊔ C.low Unit j := by
    refine (inf_le_inf_left _ (sup_le_sup_right inf_le_left _ : C.fn237 j V ≤ V ⊔ C.low Unit j)).trans ?_
    rw [inf_sup_assoc_of_le _ (C.low_le2 j U)]
  have h₂ := h.pow_eq_pow c c' (c.inf _ hU _ (c.pow_mem_pow2 (ι := Unit) (hC j.castSucc)))
    (c.pow_mem_pow2 (ι := Unit) (hC j.succ)) hV
  rw [pow_unit_eq2 V] at h₂
  refine h₁.trans (sup_le ?_ le_sup_right)
  rw [fn237, h₂]
  exact sup_le_sup (inf_right_comm _ _ _).le inf_le_left

end FinAddOne
end FinSystem
end CoreLib
