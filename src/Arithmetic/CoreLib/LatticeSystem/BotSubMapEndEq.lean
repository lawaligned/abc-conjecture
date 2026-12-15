module

public import Arithmetic.CoreLib.FinSystem.ActOnEqGtEq

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace CoreLib
universe u

namespace LatticeSystem
variable {R : Type} [CommRing R] {M : LatticeSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Sub
theorem mapEnd_le_iff_mem {f : M.carrierEqAbsExistsMemMul_mem'} {A B : M.Sub ι} :
    A.mapEnd f ≤ B ↔ ∀ x ∈ A.1, (fun i => f.1 (x i)) ∈ B.1 :=
  ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, e⟩ => e ▸ h x hx⟩

theorem mapEnd_eq_mapEnd (f : M.carrierEqAbsExistsMemMul_mem') (A B : M.Sub ι) : (A ⊔ B).mapEnd f = A.mapEnd f ⊔ B.mapEnd f :=
  (galoisConnection_mapEnd_eq_oneComap f).l_sup

theorem bot_sub_mapEnd_eq (f : M.carrierEqAbsExistsMemMul_mem') : (⊥ : M.Sub ι).mapEnd f = ⊥ := (galoisConnection_mapEnd_eq_oneComap f).l_bot

theorem mapEnd_smul_le_mapEnd (c : R) (f : M.carrierEqAbsExistsMemMul_mem') (A : M.Sub ι) : A.mapEnd (c • f) ≤ A.mapEnd f :=
  mapEnd_le_iff_mem.2 fun x hx => (A.mapEnd f).1.smul_mem c ⟨x, hx, rfl⟩

theorem mapEnd_sub_eq_mapEnd (f : M.carrierEqAbsExistsMemMul_mem') (A : M.Sub ι) : A.mapEnd (-f) = A.mapEnd f := by
  have le : ∀ g : M.carrierEqAbsExistsMemMul_mem', A.mapEnd (-g) ≤ A.mapEnd g := fun g => by simpa using mapEnd_smul_le_mapEnd (-1) g A
  exact le_antisymm (le f) (by simpa using le (-f))

theorem mapEnd_le4 (f g : M.carrierEqAbsExistsMemMul_mem') (A : M.Sub ι) : A.mapEnd (f - g) ≤ A.mapEnd f ⊔ A.mapEnd g := by
  rw [sub_eq_add_neg, ← mapEnd_sub_eq_mapEnd g]
  exact mapEnd_add_le_mapEnd f (-g) A

theorem mapEnd_sum_mem_le {J : Type*} {s : Finset J} {f : J → M.carrierEqAbsExistsMemMul_mem'} {A B : M.Sub ι}
    (h : ∀ j ∈ s, A.mapEnd (f j) ≤ B) : A.mapEnd (∑ j ∈ s, f j) ≤ B :=
  Finset.sum_induction f (fun g => A.mapEnd g ≤ B) (fun g g' hg hg' => (mapEnd_add_le_mapEnd g g' A).trans (sup_le hg hg'))
    ((mapEnd_zero_eq_bot A).trans_le bot_le) h

theorem top_sub_mapEnd_mul_le_top_sub (f g : M.carrierEqAbsExistsMemMul_mem') : (⊤ : M.Sub ι).mapEnd (f * g) ≤ (⊤ : M.Sub ι).mapEnd f := by
  rw [mapEnd_mul_eq_mapEnd]
  exact mapEnd_le_mapEnd f le_top

theorem top_sub_unit_mapEnd_eq_bot_iff {f : M.carrierEqAbsExistsMemMul_mem'} : (⊤ : M.Sub Unit).mapEnd f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ mapEnd_zero_eq_bot ⊤⟩
  exact congrFun (mem_bot_sub_one_iff_eq_zero.1 (mapEnd_le_iff_mem.1 h.le (fun _ => w) trivial)) ()

theorem mapEnd_one_mapEnd_inv (u : M.carrierEqAbsExistsMemMul_mem'ˣ) (A : M.Sub ι) : (A.mapEnd u.1).mapEnd u⁻¹.1 = A := by
  rw [← mapEnd_mul_eq_mapEnd, Units.inv_mul, mapEnd_one_eq]

theorem mapEnd_inv_one_mapEnd (u : M.carrierEqAbsExistsMemMul_mem'ˣ) (A : M.Sub ι) : (A.mapEnd u⁻¹.1).mapEnd u.1 = A := by
  rw [← mapEnd_mul_eq_mapEnd, Units.mul_inv, mapEnd_one_eq]

theorem mem_top_sub_mapEnd {e : M.carrierEqAbsExistsMemMul_mem'} (he : e * e = e) {x : ι → M.W} :
    x ∈ ((⊤ : M.Sub ι).mapEnd e).1 ↔ ∀ i, e.1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem top_sub_unit_mapEnd {e f : M.carrierEqAbsExistsMemMul_mem'} (he : e * e = e) :
    (⊤ : M.Sub Unit).mapEnd f ≤ (⊤ : M.Sub Unit).mapEnd e ↔ e * f = f := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ top_sub_mapEnd_mul_le_top_sub e f⟩
  exact (mem_top_sub_mapEnd he).1 (h ⟨fun _ => w, trivial, rfl⟩) ()

theorem top_sub_mapEnd_top {e e' : M.carrierEqAbsExistsMemMul_mem'} (he : e * e = e) (h6 : e' * e' = e') (h : e * e' = e' * e) :
    (⊤ : M.Sub ι).mapEnd e ⊓ (⊤ : M.Sub ι).mapEnd e' = (⊤ : M.Sub ι).mapEnd (e * e') := by
  refine le_antisymm (fun x hx => ⟨x, trivial, funext fun i => ?_⟩)
    (le_inf (top_sub_mapEnd_mul_le_top_sub e e') (h ▸ top_sub_mapEnd_mul_le_top_sub e' e))
  change e.1 (e'.1 (x i)) = x i
  rw [(mem_top_sub_mapEnd h6).1 hx.2, (mem_top_sub_mapEnd he).1 hx.1]

theorem isCompl_top_sub_mapEnd {e : M.carrierEqAbsExistsMemMul_mem'} (he : e * e = e) :
    IsCompl ((⊤ : M.Sub ι).mapEnd e) ((⊤ : M.Sub ι).mapEnd (1 - e)) := by
  have h6 : IsIdempotentElem e := he
  refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (top_le_iff.1 ?_)⟩
  · rw [top_sub_mapEnd_top he h6.one_sub (by noncomm_ring), h6.mul_one_sub_self, mapEnd_zero_eq_bot]
  · simpa only [add_sub_cancel, mapEnd_one_eq] using mapEnd_add_le_mapEnd e (1 - e) (⊤ : M.Sub ι)

end Sub
end LatticeSystem

namespace FinSystem
open LatticeSystem
variable {R : Type} [CommRing R] {M : FinSystem.{u} R} {ι : Type} [Fintype ι]

theorem dimOf_eq_mapEnd_le_dimOf (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (S : M.Sub ι) : dimOf (M := M) (S.mapEnd f) ≤ dimOf S := by
  linarith [dimOf_eq_dimOf_mapEnd_sub_add_dimOf f S, zero_le_dimOf (M := M) (S ⊓ Sub.oneComapCompLeft f ⊥)]

theorem dimOf_eq_mapEnd_sub (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') {S T : M.Sub ι} (h : T ≤ S) :
    dimOf (M := M) (S.mapEnd f) - dimOf (M := M) (T.mapEnd f) ≤ dimOf S - dimOf T := by
  linarith [dimOf_eq_dimOf_mapEnd_sub_add_dimOf f S, dimOf_eq_dimOf_mapEnd_sub_add_dimOf f T, dimOf_le_dimOf2 (M := M) (inf_le_inf_right (Sub.oneComapCompLeft f ⊥) h)]

theorem iSup_sub_mapEnd_eq {J : Sort*} (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).mapEnd f = ⨆ j, (A j).mapEnd f :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub ι) (Sub.galoisConnection_mapEnd_eq_oneComap f)

theorem dimOf_le_dimOf_add_dimOf (A B : M.Sub ι) : dimOf (A ⊔ B) ≤ dimOf A + dimOf B := by
  linarith [dimOf_add_dimOf_eq_dimOf_add_dimOf A B, zero_le_dimOf (A ⊓ B)]

theorem dimOf_add_dimOf_eq {A B : M.Sub Unit} (h : IsCompl A B) : dimOf A + dimOf B = M.totalOf := by
  rw [← dimOf_add_dimOf_eq_dimOf_add_dimOf, h.sup_eq_top, h.inf_eq_bot, dimOf_bot_sub_eq, add_zero, totalOf]

theorem le100 {α : Type*} {l : Filter α} [l.NeBot] {A B : M.Sub ι} {T : α → M.Sub ι}
    (hT : Tendsto (fun n => dimOf (T n)) l (𝓝 0)) (h : ∀ᶠ n in l, A ≤ B ⊔ T n) : A ≤ B := by
  refine sup_eq_right.1 (eq282 le_sup_right ?_).symm
  refine ge_of_tendsto (by simpa using hT.const_add (dimOf B)) (h.mono fun n hn => ?_)
  exact (dimOf_le_dimOf2 (sup_le hn le_sup_left)).trans (dimOf_le_dimOf_add_dimOf B (T n))
end FinSystem

end CoreLib
