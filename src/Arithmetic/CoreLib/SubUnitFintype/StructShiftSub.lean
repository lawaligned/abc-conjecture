module

public import Arithmetic.CoreLib.WeightEqIndWtEq.ShiftSubTheorem

@[expose] public section

open scoped ENNReal
noncomputable section
namespace CoreLib.SubUnitFintype.Eq2
open LatticeSystem LatticeSystem.Sub WeightEqIndWtEq
universe u
variable {R : Type} [CommRing R] {N N' : SubUnitFintype.{u} R} (e : N.Eq2 N') {ι κ : Type} [Fintype ι] [Fintype κ]

def Struct58 (A : N.toLatticeSystem.Sub ι) (A' : N'.toLatticeSystem.Sub ι) : Prop := ∃ h : A ∈ N.L ι, (e.e ι ⟨A, h⟩).1 = A'

theorem struct_shiftSub (φ : ℝ) : e.Struct58 (N.shiftSubOne φ ι) (N'.shiftSubOne φ ι) :=
  ⟨shiftSub_mem φ, congrArg Subtype.val ((e.shift (-φ) ι ⟨_, N.mem_unit ι⟩).trans (by rw [e.o]))⟩

theorem struct_pow : e.Struct58 (N.o.pow ι) (N'.o.pow ι) := ⟨N.mem_unit ι, congrArg Subtype.val (e.o ι)⟩

namespace Struct58
variable {e} {A B : N.toLatticeSystem.Sub ι} {A' B' : N'.toLatticeSystem.Sub ι} {C : N.toLatticeSystem.Sub κ} {C' : N'.toLatticeSystem.Sub κ}

theorem mem61 (h : e.Struct58 A A') : A' ∈ N'.L ι := h.2 ▸ (e.e ι ⟨A, h.1⟩).2

theorem eq301 (h : e.Struct58 A A') (h' : e.Struct58 A B') : A' = B' := h.2.symm.trans h'.2

theorem rel (hA : e.Struct58 A A') (hB : e.Struct58 B B') : N'.rel A' B' = N.rel A B := by
  rw [← hA.2, ← hB.2, e.rel]

theorem fn269 (hA : e.Struct58 A A') : N'.fn269 A' = N.fn269 A := by
  rw [SubUnitFintype.fn269, SubUnitFintype.fn269, hA.rel e.struct_pow, e.struct_pow.rel hA]

theorem mono (hA : e.Struct58 A A') (hB : e.Struct58 B B') (h : A ≤ B) : A' ≤ B' :=
  N'.strict ((hA.rel hB).trans (N.rel2 h))

theorem aux20 (hA : e.Struct58 A A') (hB : e.Struct58 B B') : e.Struct58 (A ⊔ B) (A' ⊔ B') :=
  ⟨(N.L ι).supClosed hA.1 hB.1, by
    rw [← hA.2, ← hB.2]
    exact congrArg Subtype.val ((e.e ι).map_sup ⟨A, hA.1⟩ ⟨B, hB.1⟩)⟩

theorem field52 (t : Matrix κ ι R) (hA : e.Struct58 A A') (hC : e.Struct58 C C') :
    e.Struct58 (A ⊓ C.pullback t) (A' ⊓ C'.pullback t) :=
  ⟨N.field135 t _ hA.1 _ hC.1, by rw [← hA.2, ← hC.2]; exact e.field52 t ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩

theorem oplus (hA : e.Struct58 A A') (hC : e.Struct58 C C') : e.Struct58 (A.oplus C) (A'.oplus C') :=
  ⟨N.field127 _ hA.1 _ hC.1, by rw [← hA.2, ← hC.2]; exact e.oplus ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩

theorem map {t : Matrix κ ι R} (ht : ExistsEq t) (hA : e.Struct58 A A') : e.Struct58 (A.map t) (A'.map t) := by
  classical
  obtain ⟨s, hs⟩ := existsEq_iff_exists_matrix2.1 ht
  have h := (N.map_mem' t s hs).1 A hA.1
  exact ⟨h, by rw [← hA.2]; exact e.map t ⟨A, hA.1⟩ h ht⟩

theorem map3 (t : Matrix κ ι R) (hA : e.Struct58 A A') (hC : e.Struct58 C C') :
    e.Struct58 (A.map t ⊔ C) (A'.map t ⊔ C') := by
  classical
  simpa only [oplus_map_fromCols_eq, Sub.map_one_matrix_eq] using (hA.oplus hC).map (existsEq_fromCols_one_matrix2 t)

theorem aux247 (v : Matrix ι κ R) {U : κ → N.toLatticeSystem.Sub Unit} {U' : κ → N'.toLatticeSystem.Sub Unit}
    (hU : ∀ i, e.Struct58 (U i) (U' i)) (hA : e.Struct58 A A') : e.Struct58 (fn46 v U ⊔ A) (fn46 v U' ⊔ A') := by
  classical
  unfold fn46
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty, bot_sup_eq] using hA
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_assoc, sup_assoc]
    exact (hU i).map3 _ ih

theorem shift (s : ℝ) (hA : e.Struct58 A A') :
    e.Struct58 (N.shift s ι ⟨A, hA.1⟩).1 (N'.shift s ι ⟨A', hA.mem61⟩).1 := by
  obtain ⟨h, rfl⟩ := hA
  exact ⟨(N.shift s ι _).2, congrArg Subtype.val (e.shift s ι _)⟩

theorem eval {T : Type} {U : T → N.toLatticeSystem.Sub Unit} {U' : T → N'.toLatticeSystem.Sub Unit} (hU : ∀ a, e.Struct58 (U a) (U' a))
    (x : AbsGenUnit R T ι) : e.Struct58 (x.eval U) (x.eval U') := by
  induction x with
  | gen a => exact hU a
  | oplus _ _ h h' => exact h.oplus h'
  | map _ ht _ h => exact h.map ht
  | fn60 t _ _ h h' => exact h.field52 t h'
end Struct58

theorem gen {T : Type} {U : T → N.toLatticeSystem.Sub Unit} {U' : T → N'.toLatticeSystem.Sub Unit} (hU : ∀ a, e.Struct58 (U a) (U' a))
    (h : N.GeneralPosition U) : N'.GeneralPosition U' := by
  refine ⟨fun a => (hU a).mem61, fun ι _ S' hS' ε hε => ?_⟩
  let S := (e.e ι).symm ⟨S', hS'⟩
  have hS : e.Struct58 S.1 S' := ⟨S.2, congrArg Subtype.val ((e.e ι).apply_symm_apply ⟨S', hS'⟩)⟩
  obtain ⟨x, hx⟩ := h.2 ι S.1 S.2 ε hε
  exact ⟨x, by rwa [hS.rel (Struct58.eval hU x), (Struct58.eval hU x).rel hS]⟩

end CoreLib.SubUnitFintype.Eq2
