module

public import Arithmetic.CoreLib.JetTheory.CarrierEqAbs

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp.NSFinSystemZero
open FinSystem LatticeSystem

variable {K : Type} [Field K] {M : FinSystem.{0} K} {ι : Type} (G : Eq6 M ι)

theorem prOf_one_prOf_one_eq_prOf_inter (s s' : Set ι) (v : M.toLatticeSystem.W) : (G.prOf s).1 ((G.prOf s').1 v) = (G.prOf (s ∩ s')).1 v :=
  LinearMap.congr_fun (congrArg Subtype.val (G.prOf_mul_prOf_eq_prOf_inter s s')) v

theorem mem_aux_one_iff {s : Set ι} {v : M.toLatticeSystem.W} : (fun _ : Unit => v) ∈ (G.aux36 s).1 ↔ (G.prOf s).1 v = v := by
  refine ⟨fun ⟨u, _, e⟩ => ?_, fun h => ⟨fun _ => v, trivial, funext fun _ => h⟩⟩
  have e : (G.prOf s).1 (u ()) = v := congrFun e ()
  rw [← e, prOf_one_prOf_one_eq_prOf_inter, Set.inter_self]

theorem unit_eq_gt_prOf (s : Set ι) (v : M.toLatticeSystem.W) : (fun _ : Unit => (G.prOf s).1 v) ∈ (G.aux36 s).1 :=
  ⟨fun _ => v, trivial, rfl⟩

theorem prOf_empty_eq_zero : G.prOf ∅ = 0 := by simp [Eq6.prOf]

theorem unit_eq_gt_mem_aux_one {s : Set ι} {v : M.toLatticeSystem.W} (h : ∀ i, i ∉ s → (G.π i).1 v = 0) :
    (fun _ : Unit => v) ∈ (G.aux36 s).1 := by
  have split : G.prOf s + G.prOf sᶜ = 1 := by rw [← G.prOf_union_eq_prOf disjoint_compl_right, Set.union_compl_self, G.prOf_univ_eq_one]
  have off : (G.prOf sᶜ).1 v = 0 := by
    rw [Eq6.prOf, Finsupp.sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    exacts [h i hi, rfl]
  have sum : (G.prOf s).1 v + (G.prOf sᶜ).1 v = v := LinearMap.congr_fun (congrArg Subtype.val split) v
  rwa [off, add_zero, ← mem_aux_one_iff] at sum

theorem unit_eq_gt_one {s s' : Set ι} {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (hf : ∀ i ∈ s, ∀ i', i' ∉ s' → G.π i' * f * G.π i = 0)
    {v : M.toLatticeSystem.W} (fn94 : (fun _ : Unit => v) ∈ (G.aux36 s).1) : (fun _ : Unit => f.1 v) ∈ (G.aux36 s').1 := by
  refine G.mapEnd_le4 (f := f) (fun i hi => ?_) ⟨_, fn94, rfl⟩
  rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩
  refine unit_eq_gt_mem_aux_one G (v := f.1 ((G.prOf {i}).1 (u ()))) fun i' hi' => ?_
  rw [G.prOf_eq]
  exact LinearMap.congr_fun (congrArg Subtype.val (hf i hi i' hi')) (u ())

theorem sum_mem_prOf_abs {δ : Type} (φ : ι → δ) {D : Finset δ} (hD : ∀ i ∈ G.π.support, φ i ∈ D) :
    ∑ d ∈ D, G.prOf {i | φ i = d} = 1 := by
  classical
  rw [← G.total]
  simp only [Eq6.prOf, Finsupp.sum, Set.mem_ofPred_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single (φ i) (fun d _ hd => ite_eq_right hd.symm) fun h => absurd (hD i hi) h, ite_eq_left rfl]

theorem prOf_eq_zero3 {s : Set ι} (h : ∀ i ∈ G.π.support, i ∉ s) : G.prOf s = 0 :=
  Finset.sum_eq_zero fun i hi => ite_eq_right (h i hi)

end CoreLib.JetTheory.TransferProp.NSFinSystemZero
