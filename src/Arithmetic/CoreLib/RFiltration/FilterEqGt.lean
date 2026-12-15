module

public import Arithmetic.CoreLib.RFiltration.IntegralIoiZeroAdd

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.RFiltration.NSFilterEqGt
variable {ι : Type*} [DecidableEq ι]

def FilterEqGt (g : Finset ι → ℝ) (f : ι → ℝ) (P : Finset ι) (m : ι → ℝ) : Prop :=
  ∀ c, g (P.filter fun i => c ≤ f i) = ∑ i ∈ P.filter fun i => c ≤ f i, m i

omit [DecidableEq ι] in
theorem FilterEqGt.fn20 {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ} (h : FilterEqGt g f P m) :
    g P = ∑ i ∈ P, m i := by
  obtain ⟨c, hc⟩ := (P.finite_toSet.image f).bddBelow
  have e : (P.filter fun i => c ≤ f i) = P := Finset.filter_true_of_mem fun i hi => hc (mem_image_of_mem f hi)
  simpa only [e] using h c

theorem FilterEqGt.insert2 {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ} (h : FilterEqGt g f P m) {a : ι}
    (ha : a ∉ P) (least : ∀ i ∈ P, f a ≤ f i) :
    FilterEqGt g f (insert a P) (Function.update m a (g (insert a P) - g P)) := fun c => by
  have eq23 : ∀ D ⊆ P, ∑ i ∈ D, Function.update m a (g (Insert.insert a P) - g P) i = ∑ i ∈ D, m i :=
    fun D hD => Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem (hD hi) ha) _ _
  rw [Finset.filter_insert]
  split_ifs with hc
  · rw [Finset.filter_true_of_mem fun i hi => hc.trans (least i hi), Finset.sum_insert ha, eq23 P subset_rfl,
      Function.update_self, ← h.fn20, sub_add_cancel]
  · rw [eq23 _ (Finset.filter_subset _ _), h c]

theorem filterEq {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) (P : Finset ι) : ∃ m, FilterEqGt g f P m := by
  induction P using Finset.induction_on_min_value f with
  | empty => exact ⟨0, fun c => by simpa using h0⟩
  | insert a P ha least ih => exact ih.elim fun m hm => ⟨_, hm.insert2 ha least⟩

theorem le_sum_mem [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) → g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f : ι → ℝ} (hf : StrictMono f) (P : Finset ι) (hP : IsUpperSet (P : Set ι)) :
    ∃ m, FilterEqGt g f P m ∧ ∀ D ⊆ P, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i := by
  induction P using Finset.induction_on_min_value f with
  | empty => exact ⟨0, fun c => by simpa using h0, fun D hD _ => by simp [Finset.subset_empty.1 hD, h0]⟩
  | insert a P ha least ih =>
    have up : IsUpperSet (P : Set ι) := fun i j hij hi => by
      refine (Finset.mem_insert.1 (hP hij (Finset.mem_insert_of_mem hi))).resolve_left fun e => ?_
      subst e
      exact (hf (hij.lt_of_ne fun e => ha (e ▸ hi))).not_ge (least i hi)
    obtain ⟨m, hm, le⟩ := ih up
    refine ⟨_, hm.insert2 ha least, fun D hD hD' => ?_⟩
    have eq23 : ∑ i ∈ D ∩ P, Function.update m a (g (insert a P) - g P) i = ∑ i ∈ D ∩ P, m i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem (Finset.mem_inter.1 hi).2 ha) _ _
    have low := le (D ∩ P) Finset.inter_subset_right (Finset.coe_inter D P ▸ hD'.inter up)
    by_cases h6 : a ∈ D
    · have union : D ∪ P = insert a P := (Finset.union_subset hD (Finset.subset_insert a P)).antisymm
        (Finset.insert_subset (Finset.mem_union_left P h6) Finset.subset_union_right)
      have inter : insert a (D ∩ P) = D := by rw [← Finset.inter_insert_of_mem h6, Finset.inter_eq_left.2 hD]
      have step := sup D P hD' up
      have sum := Finset.sum_insert (s := D ∩ P) (a := a) (f := Function.update m a (g (insert a P) - g P))
        (by simp [ha])
      rw [union] at step
      rw [inter, eq23, Function.update_self] at sum
      linarith
    · have inter : D ∩ P = D := Finset.inter_eq_left.2 ((Finset.subset_insert_iff_of_notMem h6).1 hD)
      rwa [← eq23, inter] at low

variable [Fintype ι]

def filterEqGt (g : Finset ι → ℝ) (f : ι → ℝ) (a : ℝ) : ℝ :=
  g (Finset.univ.filter fun i => a ≤ f i) - if a ≤ 0 then g Finset.univ else 0

omit [DecidableEq ι] in
theorem filterEq_eq_gt_sum (m f : ι → ℝ) : filterEqGt (fun D => ∑ i ∈ D, m i) f = fun a => ∑ i, m i * zero3 (f i) a := by
  funext a
  simp only [filterEqGt, zero3, mul_sub, Finset.sum_sub_distrib, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  split_ifs <;> simp

omit [DecidableEq ι] in
theorem integrable_filterEq_eq_gt (m f : ι → ℝ) : Integrable (filterEqGt (fun D => ∑ i ∈ D, m i) f) := by
  rw [filterEq_eq_gt_sum]
  exact integrable_finsetSum _ fun i _ => (integrable_eq_gt_zero _).const_mul _

omit [DecidableEq ι] in
theorem integral_filterEq_eq_gt (m f : ι → ℝ) : ∫ a, filterEqGt (fun D => ∑ i ∈ D, m i) f a = ∑ i, m i * f i := by
  rw [filterEq_eq_gt_sum, integral_finsetSum _ fun i _ => (integrable_eq_gt_zero _).const_mul _]
  simp only [integral_const_mul, integral_zero_eq]

omit [DecidableEq ι] in
theorem FilterEqGt.filterEq_eq_filterEq_eq {g : Finset ι → ℝ} {f m : ι → ℝ} (h : FilterEqGt g f Finset.univ m) :
    filterEqGt g f = filterEqGt (fun D => ∑ i ∈ D, m i) f := by
  funext a
  rw [filterEqGt, filterEqGt, h a, h.fn20]

theorem integrable_filterEq {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) : Integrable (filterEqGt g f) := by
  obtain ⟨m, hm⟩ := filterEq h0 f Finset.univ
  rw [hm.filterEq_eq_filterEq_eq]
  exact integrable_filterEq_eq_gt m f

theorem integral_filterEq_add_integral [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) → g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f f' : ι → ℝ} (hf : Monotone f) (hf' : Monotone f') (strict : StrictMono fun i => f i + f' i) :
    (∫ a, filterEqGt g f a) + ∫ a, filterEqGt g f' a ≤ ∫ a, filterEqGt g (fun i => f i + f' i) a := by
  obtain ⟨m, hm, le⟩ := le_sum_mem h0 sup strict Finset.univ (by simpa using isUpperSet_univ)
  have bound : ∀ u : ι → ℝ, Monotone u → ∫ a, filterEqGt g u a ≤ ∑ i, m i * u i := fun u hu => by
    rw [← integral_filterEq_eq_gt]
    refine integral_mono (integrable_filterEq h0 u) (integrable_filterEq_eq_gt m u) fun a => ?_
    rw [filterEqGt, filterEqGt, hm.fn20]
    refine sub_le_sub_right (le _ (Finset.subset_univ _) fun i j hij hi => ?_) _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hi ⊢
    exact hi.trans (hu hij)
  rw [hm.filterEq_eq_filterEq_eq, integral_filterEq_eq_gt]
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (bound f hf) (bound f' hf')

end CoreLib.RFiltration.NSFilterEqGt
