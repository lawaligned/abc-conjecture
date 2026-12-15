module

public import Arithmetic.CoreLib.JetTheory.CarrierEqAbs
public import Arithmetic.CoreLib.LatticeSystem.BotSubMapEndEq

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.TransferProp.NSAbcNull
open FinSystem LatticeSystem

variable {K : Type} [Field K] {M : FinSystem.{0} K} {ι : Type} (G : Eq6 M ι)

theorem prOf_empty_eq_zero : G.prOf ∅ = 0 := by simp [Eq6.prOf]

theorem prOf_mul_eq {s : Set ι} {i : ι} (h : i ∈ s) : G.prOf s * G.π i = G.π i := by
  rw [← G.prOf_eq, G.prOf_mul_prOf_eq_prOf_inter, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]

theorem prOf_mul_eq_zero {s : Set ι} {i : ι} (h : i ∉ s) : G.prOf s * G.π i = 0 := by
  rw [← G.prOf_eq, G.prOf_mul_prOf_eq_prOf_inter, Set.inter_singleton_eq_empty.2 h, prOf_empty_eq_zero G]

theorem mul_prOf_eq_mul {f g : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {s : Set ι} (h : ∀ i ∈ s, f * G.π i = g * G.π i) :
    f * G.prOf s = g * G.prOf s := by
  simp only [Eq6.prOf, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · rw [mul_zero, mul_zero]

theorem eq_zero66 {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (h : ∀ i, f * G.π i = 0) : f = 0 := by
  rw [← mul_one f, ← G.prOf_univ_eq_one, mul_prOf_eq_mul G (g := 0) fun i _ => by rw [h, zero_mul], zero_mul]

section shift
variable {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) {s s' : Set ι}
include h

theorem mul_eq_mul14 (i : ι) : f * G.π i = G.π (φ i) * f * G.π i := by
  rw [← h, mul_assoc, G.idem]

theorem prOf_mul_prOf_eq_mul_prOf (hs : ∀ i ∈ s, φ i ∈ s') : G.prOf s' * f * G.prOf s = f * G.prOf s :=
  mul_prOf_eq_mul G fun i hi => by rw [mul_assoc, h, ← mul_assoc, prOf_mul_eq G (hs i hi)]

theorem prOf_mul_prOf_eq (hs : ∀ i ∈ s, φ i ∉ s') : G.prOf s' * f * G.prOf s = 0 := by
  rw [mul_prOf_eq_mul G (g := 0) fun i hi => by
    rw [mul_assoc, h, ← mul_assoc, prOf_mul_eq_zero G (hs i hi), zero_mul, zero_mul], zero_mul]

theorem aux_mapEnd_le_aux (hs : ∀ i ∈ s, φ i ∈ s') : (G.aux36 s).mapEnd f ≤ G.aux36 s' :=
  (G.aux_mapEnd_le_aux4 (mul_eq_mul14 G h) s).trans (G.aux_le_aux fun _ ⟨i, hi, e⟩ _ => e ▸ hs i hi)

end shift

def carrierEqAbsMapEndLe (A B : M.Sub Unit) : Submodule K M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' where
  carrier := {f | A.mapEnd f ≤ B}
  add_mem' {f g} hf hg := (Sub.mapEnd_add_le_mapEnd f g A).trans (sup_le hf hg)
  zero_mem' := (Sub.mapEnd_zero_eq_bot A).trans_le bot_le
  smul_mem' c f hf := (Sub.mapEnd_smul_le_mapEnd c f A).trans hf

def abcNull (e' e : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') : Submodule K M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' where
  carrier := {f | e' * f * e = 0}
  add_mem' {f g} (hf : _ = _) (hg : _ = _) := show _ = _ by rw [mul_add, add_mul, hf, hg, add_zero]
  zero_mem' := show _ = _ by rw [mul_zero, zero_mul]
  smul_mem' c f (hf : _ = _) := show _ = _ by rw [mul_smul_comm, smul_mul_assoc, hf, smul_zero]

theorem mem_abcNull_iff_mul {e' e f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} : f ∈ abcNull e' e ↔ e' * f * e = 0 := .rfl

end CoreLib.JetTheory.TransferProp.NSAbcNull
