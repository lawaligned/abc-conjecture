module

public import Arithmetic.CoreLib.ConvexityImports
import Arithmetic.CoreLib.JetTheory.IsFrame
import Arithmetic.CoreLib.JetTheory.EqZeroIffMapEnd

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp
open FinSystem LatticeSystem

variable {K : Type} [Field K] {M : FinSystem.{0} K}

structure Eq6 (M : FinSystem.{0} K) (ι : Type) where
  π : ι →₀ M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'
  idem : ∀ i, π i * π i = π i
  neImpImp : ∀ i i', i ≠ i' → π i * π i' = 0
  total : π.sum (fun _ f => f) = 1

namespace Eq6
variable {ι : Type} (G : Eq6 M ι)
open Classical in
def prOf (s : Set ι) : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' := G.π.sum fun i f => if i ∈ s then f else 0
def aux36 (s : Set ι) : M.Sub Unit := Sub.mapEnd (G.prOf s) ⊤
def Pred3 (S : M.Sub Unit) : Prop := ∀ i, S.mapEnd (G.π i) ≤ S

open Classical in
private theorem eq218 (s : Set ι) : G.prOf s = ∑ i ∈ G.π.support, if i ∈ s then G.π i else 0 := rfl
open Classical in
private theorem prOf_mul_eq_mem_zero (s : Set ι) (i : ι) : G.prOf s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [eq218, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [ite_mul, G.idem, zero_mul]
  · intro j _ hj
    rw [ite_mul, G.neImpImp j i hj, zero_mul, ite_self]
  · intro hi
    simp [Finsupp.notMem_support_iff.1 hi]
theorem prOf_eq (i : ι) : G.prOf {i} = G.π i := by
  rw [eq218, Finset.sum_eq_single i]
  · simp
  · exact fun j _ hj => by simp [hj]
  · exact fun hi => by simp [Finsupp.notMem_support_iff.1 hi]
theorem prOf_mul_prOf_eq_prOf_inter (s s' : Set ι) : G.prOf s * G.prOf s' = G.prOf (s ∩ s') := by
  rw [G.eq218 s', eq218 G (s ∩ s'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ s <;> by_cases h' : i ∈ s' <;> simp [h, h', prOf_mul_eq_mem_zero]
theorem prOf_univ_eq_one : G.prOf Set.univ = 1 := by
  simpa [prOf] using G.total
theorem prOf_union_eq_prOf {s s' : Set ι} (h : Disjoint s s') : G.prOf (s ∪ s') = G.prOf s + G.prOf s' := by
  rw [eq218, eq218, eq218, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · simp [hi, Set.disjoint_left.1 h hi]
  · by_cases hi' : i ∈ s' <;> simp [hi, hi']
private theorem prOf_one_prOf_one (s s' : Set ι) (w : M.toLatticeSystem.W) : (G.prOf s).1 ((G.prOf s').1 w) = (G.prOf (s ∩ s')).1 w :=
  LinearMap.congr_fun (congrArg Subtype.val (G.prOf_mul_prOf_eq_prOf_inter s s')) w
private theorem mem_aux_one_iff {s : Set ι} {x : Unit → M.toLatticeSystem.W} : x ∈ (G.aux36 s).1 ↔ (G.prOf s).1 (x ()) = x () := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun _ => h⟩⟩
  rintro ⟨y, -, rfl⟩
  exact (G.prOf_one_prOf_one s s _).trans (by rw [Set.inter_self]; rfl)
private theorem mapEnd_prOf_le {s : Set ι} {A S : M.Sub Unit} (h : ∀ i ∈ s, A.mapEnd (G.π i) ≤ S) :
    A.mapEnd (G.prOf s) ≤ S := by
  classical
  rw [eq218]
  refine Finset.sum_induction _ (fun f => A.mapEnd f ≤ S)
    (fun f g hf hg => (Sub.mapEnd_add_le_mapEnd f g A).trans (sup_le hf hg)) ((Sub.mapEnd_zero_eq_bot A).trans_le bot_le)
    fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · exact (Sub.mapEnd_zero_eq_bot A).trans_le bot_le
private theorem aux_eq_mapEnd_top (i : ι) : G.aux36 {i} = Sub.mapEnd (G.π i) ⊤ := by rw [aux36, prOf_eq]
private theorem mapEnd_prOf_mul_le (s : Set ι) (f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (A : M.Sub Unit) :
    A.mapEnd (G.prOf s * f) ≤ G.aux36 s := (Sub.mapEnd_mul_eq_mapEnd _ _ A).trans_le ((Sub.galoisConnection_mapEnd_eq_oneComap _).monotone_l le_top)
theorem aux_le_aux {s s' : Set ι} (h : ∀ i ∈ s, G.π i ≠ 0 → i ∈ s') : G.aux36 s ≤ G.aux36 s' := by
  refine G.mapEnd_prOf_le fun i hi => ?_
  by_cases h₀ : G.π i = 0
  · rw [h₀, Sub.mapEnd_zero_eq_bot]
    exact bot_le
  · have := G.mapEnd_prOf_mul_le s' (G.π i) ⊤
    rwa [prOf_mul_eq_mem_zero, ite_eq_left (h i hi h₀)] at this
theorem aux_univ_eq_top : G.aux36 Set.univ = ⊤ := by rw [aux36, prOf_univ_eq_one, Sub.mapEnd_one_eq]
theorem aux_empty_eq_bot : G.aux36 ∅ = ⊥ := bot_unique (G.mapEnd_prOf_le fun _ hi => hi.elim)
theorem aux_inter_eq_aux (s s' : Set ι) : G.aux36 (s ∩ s') = G.aux36 s ⊓ G.aux36 s' := by
  refine le_antisymm (le_inf (G.aux_le_aux fun _ hi _ => hi.1) (G.aux_le_aux fun _ hi _ => hi.2)) fun x hx => ?_
  rw [mem_aux_one_iff, ← prOf_one_prOf_one, G.mem_aux_one_iff.1 hx.2, G.mem_aux_one_iff.1 hx.1]
theorem le245 {s : Set ι} {S : M.Sub Unit} (h : ∀ i ∈ s, G.aux36 {i} ≤ S) : G.aux36 s ≤ S :=
  G.mapEnd_prOf_le fun i hi => G.aux_eq_mapEnd_top i ▸ h i hi
theorem mapEnd_le4 {s : Set ι} {S : M.Sub Unit} {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} (h : ∀ i ∈ s, (G.aux36 {i}).mapEnd f ≤ S) :
    (G.aux36 s).mapEnd f ≤ S :=
  (Sub.galoisConnection_mapEnd_eq_oneComap f _ _).2 (G.le245 fun i hi => (Sub.galoisConnection_mapEnd_eq_oneComap f _ _).1 (h i hi))
theorem aux_mapEnd_le_aux4 {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f * G.π i)
    (s : Set ι) : (G.aux36 s).mapEnd f ≤ G.aux36 (φ '' s) := by
  refine G.mapEnd_le4 fun i hi => ?_
  rw [aux_eq_mapEnd_top, ← Sub.mapEnd_mul_eq_mapEnd, h i, mul_assoc, ← G.prOf_eq (φ i)]
  exact (G.mapEnd_prOf_mul_le _ _ ⊤).trans (G.aux_le_aux fun _ e _ => ⟨i, hi, e.symm⟩)
theorem pred63 {f : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem'} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) :
    G.Pred3 (Sub.oneComapCompLeft f ⊥) := fun i => by
  rw [← Sub.galoisConnection_mapEnd_eq_oneComap f, ← Sub.mapEnd_mul_eq_mapEnd, h i, Sub.mapEnd_mul_eq_mapEnd]
  exact ((Sub.galoisConnection_mapEnd_eq_oneComap _).monotone_l ((Sub.galoisConnection_mapEnd_eq_oneComap f).l_u_le ⊥)).trans (Sub.galoisConnection_mapEnd_eq_oneComap _).l_bot.le
private theorem Pred3.aux_union_eq_aux {G : Eq6 M ι} {S : M.Sub Unit} (h : G.Pred3 S) {s s' : Set ι}
    (hs : Disjoint s s') : S ⊓ G.aux36 (s ∪ s') = S ⊓ G.aux36 s ⊔ S ⊓ G.aux36 s' := by
  refine le_antisymm (fun x hx => ?_) (sup_le (inf_le_inf_left _ (G.aux_le_aux fun _ hi _ => .inl hi))
    (inf_le_inf_left _ (G.aux_le_aux fun _ hi _ => .inr hi)))
  have part : ∀ u, (fun k => (G.prOf u).1 (x k)) ∈ (S ⊓ G.aux36 u).1 := fun u =>
    ⟨G.mapEnd_prOf_le (fun i _ => h i) ⟨x, hx.1, rfl⟩, x, trivial, rfl⟩
  have e := G.mem_aux_one_iff.1 hx.2
  rw [G.prOf_union_eq_prOf hs] at e
  exact Submodule.mem_sup.2 ⟨_, part s, _, part s', funext fun _ => e⟩
private theorem Pred3.dimOf_aux_union_eq {G : Eq6 M ι} {S : M.Sub Unit} (h : G.Pred3 S) {s s' : Set ι}
    (hs : Disjoint s s') : dimOf (S ⊓ G.aux36 (s ∪ s')) = dimOf (S ⊓ G.aux36 s) + dimOf (S ⊓ G.aux36 s') := by
  rw [← dimOf_add_dimOf_eq_dimOf_add_dimOf, ← h.aux_union_eq_aux hs, ← inf_inf_distrib_left, ← aux_inter_eq_aux, hs.inter_eq, aux_empty_eq_bot, inf_bot_eq,
    dimOf_bot_sub_eq, add_zero]
theorem Pred3.dimOf_aux_mem_eq {G : Eq6 M ι} {S : M.Sub Unit} (h : G.Pred3 S) {κ : Type} (t : Finset κ) (s : κ → Set ι)
    (hs : (t : Set κ).PairwiseDisjoint s) : dimOf (S ⊓ G.aux36 (⋃ k ∈ t, s k)) = ∑ k ∈ t, dimOf (S ⊓ G.aux36 (s k)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [aux_empty_eq_bot, dimOf_bot_sub_eq]
  | insert k t hk ih =>
    have field101 : Disjoint (s k) (⋃ j ∈ t, s j) := Set.disjoint_iUnion₂_right.2 fun j hj =>
      hs (by simp) (by simp [hj]) (ne_of_mem_of_not_mem hj hk).symm
    rw [Finset.set_biUnion_insert, h.dimOf_aux_union_eq field101, Finset.sum_insert hk, ih (hs.subset (by simp))]
end Eq6

section Sec32
variable {ι : Type} [Fintype ι]
theorem eq357 (b : Submodule K (ι → K)) (U : M.Sub Unit) : ∃ S : M.Sub ι,
    S.1 = Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toLatticeSystem.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w} :=
  let ⟨_, _, h⟩ := NSIsFrame.isFrame b
  ⟨_, h.pow_fin_map_one U⟩
def fn169 (b : Submodule K (ι → K)) (U : M.Sub Unit) : M.Sub ι := (eq357 b U).choose
private theorem one_eq_spanAbs (b : Submodule K (ι → K)) (U : M.Sub Unit) : (fn169 b U).1 = NSIsFrame.spanAbsExists2 b U :=
  (eq357 b U).choose_spec
theorem le_iff_mem_along {b : Submodule K (ι → K)} {U : M.Sub Unit} {S : M.Sub ι} :
    fn169 b U ≤ S ↔ ∀ v ∈ b, U.along v ≤ S := by
  rw [Sub.le_iff_le7, one_eq_spanAbs, Submodule.span_le]
  exact ⟨fun h v fn94 x hx => h ⟨v, fn94, Sub.mem_along_one_iff_exists_eq.1 hx⟩, fun h x ⟨v, fn94, hx⟩ => h v fn94 (Sub.mem_along_one_iff_exists_eq.2 hx)⟩
theorem eq513 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : fn169 (b ⊔ b') U = fn169 b U ⊔ fn169 b' U := by
  refine le_antisymm (le_iff_mem_along.2 fun v fn94 x hx => ?_) (sup_le
    (le_iff_mem_along.2 fun v fn94 => le_iff_mem_along.1 le_rfl v (Submodule.mem_sup_left fn94))
    (le_iff_mem_along.2 fun v fn94 => le_iff_mem_along.1 le_rfl v (Submodule.mem_sup_right fn94)))
  obtain ⟨c, hc, c', hc', rfl⟩ := Submodule.mem_sup.1 fn94
  obtain ⟨w, hw, rfl⟩ := Sub.mem_along_one_iff_exists_eq.1 hx
  exact Submodule.mem_sup.2 ⟨_, le_iff_mem_along.1 le_rfl c hc (Sub.mem_along_one_iff_exists_eq.2 ⟨w, hw, rfl⟩),
    _, le_iff_mem_along.1 le_rfl c' hc' (Sub.mem_along_one_iff_exists_eq.2 ⟨w, hw, rfl⟩), funext fun i => (add_smul _ _ _).symm⟩
theorem eq409 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : fn169 (b ⊓ b') U = fn169 b U ⊓ fn169 b' U :=
  Sub.ext fun x => by
    simp only [Sub.one_eq_one3, Submodule.mem_inf, one_eq_spanAbs, NSIsFrame.mem_spanAbs_iff_mem, forall_and]
    exact and_and_left
theorem dimOf_eq_mul_dimOf2 (b : Submodule K (ι → K)) (U : M.Sub Unit) : dimOf (fn169 b U) = Module.finrank K b * dimOf U := by
  obtain ⟨t, s, h⟩ := NSIsFrame.isFrame b
  rw [← h.dimOf_pow_fin_map U]
  exact congrArg dimOf (Subtype.ext ((one_eq_spanAbs b U).trans (h.pow_fin_map_one U).symm))
end Sec32

section ImpImp2
variable {κ : Type} [Fintype κ] {A B : M.Sub κ}
theorem one_eq_eqGt_one (hBA : B ≤ A) (t : Matrix κ κ M.toLatticeSystem.carrierEqAbsExistsMemMul_mem') (hA : A.oneMapEqGt t ≤ A) (hB : B.oneMapEqGt t ≤ B) :
    ∃ g : (M.toLatticeSystemStrictFintypeSubRel.fn148 A B hBA (rel_ne6 _ _)).toLatticeSystem.carrierEqAbsExistsMemMul_mem', ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨eqGtSumOneComp t x.1, hA ⟨x.1, x.2, rfl⟩⟩ :=
  NSIsFrame.one_eq_eqGt_one hBA t hA hB
def carrierEqAbs6 (b a : M.Sub Unit) : Subalgebra K M.toLatticeSystem.carrierEqAbsExistsMemMul_mem' where
  carrier := {f | a.mapEnd f ≤ a ∧ b.mapEnd f ≤ b}
  mul_mem' {f g} hf hg := ⟨(Sub.mapEnd_mul_eq_mapEnd f g a).trans_le (((Sub.galoisConnection_mapEnd_eq_oneComap f).monotone_l hg.1).trans hf.1),
    (Sub.mapEnd_mul_eq_mapEnd f g b).trans_le (((Sub.galoisConnection_mapEnd_eq_oneComap f).monotone_l hg.2).trans hf.2)⟩
  add_mem' {f g} hf hg := ⟨(Sub.mapEnd_add_le_mapEnd f g a).trans (sup_le hf.1 hg.1),
    (Sub.mapEnd_add_le_mapEnd f g b).trans (sup_le hf.2 hg.2)⟩
  algebraMap_mem' r := by
    constructor <;> rintro _ ⟨x, hx, rfl⟩ <;> exact Submodule.smul_mem _ r hx
theorem theoremFintype_carrierEq_sub_unit {b a : M.Sub Unit} (h : b ≤ a) : ∃ ψ : carrierEqAbs6 b a →ₐ[K] (M.theoremFintypeImp b a h).toLatticeSystem.carrierEqAbsExistsMemMul_mem',
    (∀ f (S : M.Sub Unit), S ≤ a → (eqPullbackSelMat h Unit S).mapEnd (ψ f) = eqPullbackSelMat h Unit (S.mapEnd f.1)) ∧
    ∀ f, ψ f = 0 ↔ a.mapEnd f.1 ≤ b := by
  choose g hg using fun f : carrierEqAbs6 b a => NSIsFrame.oneEq2 h f.1 f.2.1 f.2.2
  have scalar : ∀ r, g (algebraMap K _ r) = algebraMap K _ r := fun r =>
    (hg _).eq301 (NSIsFrame.oneEq_algebraMap h r) (algebraMap K (carrierEqAbs6 b a) r).2.1
  exact ⟨{ toFun := g
           map_one' := by simpa using scalar 1
           map_zero' := by simpa using scalar 0
           map_mul' f f' := (hg _).eq301 ((hg f).mul (hg f') f'.2.1) (f * f').2.1
           map_add' f f' := (hg _).eq301 ((hg f).add (hg f') f.2.1 f'.2.1) (f + f').2.1
           commutes' := scalar },
    fun f _ hS => (hg f).eqPullback_unit_mapEnd_eq f.2.1 hS, fun f => (hg f).eq_zero_iff_mapEnd f.2.1⟩
end ImpImp2

end CoreLib.JetTheory.TransferProp
