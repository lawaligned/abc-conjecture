module

public import Arithmetic.CoreLib.NSExistsIsRenaming.ExistsIsRenamingAnd

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.NSExistsIsRenaming
set_option warn.classDefReducibility false

section Sum
variable {A A' : Type} (s : Finset A) (y : A → VarPath CoordIdx)

theorem aux_eq_gt_rescaleBy_eq_aux_rescaleBy {ξ : ℝ} (hξ : 0 < ξ) : (VarPath.aux16 s y).rescaleBy ξ = VarPath.aux16 s fun a => (y a).rescaleBy ξ := by
  funext t
  simp only [VarPath.rescaleBy, VarPath.aux16, div_le_iff₀ hξ, zero_mul]

theorem aux_move_eq_aux_eq_gt_move (g : Equiv.Perm (Sample CoordIdx)) : (VarPath.aux16 s y).move g = VarPath.aux16 s fun a => (y a).move g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [VarPath.aux_empty_eq_trivObj, VarPath.aux_empty_eq_trivObj, VarPath.move_eq]
  | insert a s _ ih => rw [VarPath.aux_insert_eq_add, VarPath.aux_insert_eq_add, VarPath.move_add, ih]

theorem aux_eq_aux {s : Finset A} {y y' : A → VarPath CoordIdx} (h : ∀ a ∈ s, y a = y' a) :
    VarPath.aux16 s y = VarPath.aux16 s y' := by
  funext t
  rw [VarPath.aux16, VarPath.aux16, sup_congr rfl fun a ha => congrFun (h a ha) t,
    inf_congr rfl fun a ha => congrFun (h a ha) t]

theorem aux_union_eq_aux_add_aux [DecidableEq A] (s' : Finset A) :
    VarPath.aux16 (s ∪ s') y = (VarPath.aux16 s y).add (VarPath.aux16 s' y) := by
  funext t
  by_cases ht : t ≤ 0 <;> simp only [VarPath.aux16, VarPath.add, ht, ite_true, ite_false, sup_union, inf_union]

theorem aux_image_eq_aux [DecidableEq A'] (e : A → A') (y : A' → VarPath CoordIdx) :
    VarPath.aux16 (s.image e) y = VarPath.aux16 s fun a => y (e a) := by
  funext t
  simp only [VarPath.aux16, sup_image, inf_image, Function.comp_def]

theorem aux_sigma_eq_aux {T : A → Type} (t : ∀ a, Finset (T a)) (y : Sigma T → VarPath CoordIdx) :
    VarPath.aux16 (s.sigma t) y = VarPath.aux16 s fun a => VarPath.aux16 (t a) fun b => y ⟨a, b⟩ := by
  funext r
  by_cases hr : r ≤ 0 <;> simp only [VarPath.aux16, hr, ite_true, ite_false, sup_sigma, inf_sigma]

theorem aux_eq_aux_eq_gt_aux_eq (t : Finset A') (y : A × A' → VarPath CoordIdx) :
    VarPath.aux16 (s ×ˢ t) y = VarPath.aux16 s fun a => VarPath.aux16 t fun b => y (a, b) := by
  funext r
  by_cases hr : r ≤ 0 <;> simp only [VarPath.aux16, hr, ite_true, ite_false, sup_product_left, inf_product_left]

variable {s y} {B : A → Finset CoordIdx}

private theorem aux71 [DecidableEq A] (h : ∀ a ∈ s, (y a).Tame (B a)) (hd : (s : Set A).PairwiseDisjoint B)
    {p : Finset A → Prop} (empty : p ∅) (step : ∀ a s I I', a ∉ s → (y a).Tame I → (VarPath.aux16 s y).Tame I' →
      Disjoint I I' → p s → p (insert a s)) : p s := by
  induction s using Finset.induction_on with
  | empty => exact empty
  | insert a s ha ih =>
    have h' := fun b hb => h b (mem_insert_of_mem hb)
    have hd' : (s : Set A).PairwiseDisjoint B := hd.subset (by simp)
    exact step a s _ _ ha (h a (mem_insert_self _ _)) (VarPath.aux_tame_biUnion s y B h' hd')
      ((disjoint_biUnion_right _ _ _).2 fun b hb => hd (by simp) (by simp [hb]) fun e => ha (e ▸ hb)) (ih h' hd')

theorem aux_norm_pow_eq_sum_mem_norm (h : ∀ a ∈ s, (y a).Tame (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    (VarPath.aux16 s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2 := by
  classical
  refine aux71 h hd (p := fun s => (VarPath.aux16 s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2) ?_ ?_
  · rw [VarPath.aux_empty_eq_trivObj, (VarPath.IsTame.norm_eq_zero_iff_eq_trivObj ⟨∅, VarPath.trivObj_varPath_tame⟩).2 rfl]
    simp
  · intro a s I I' ha on field137 hd ih
    rw [VarPath.aux_insert_eq_add, VarPath.add_norm_pow_eq on field137 hd, ih, sum_insert ha]

theorem eqEq_aux_eq_aux (W : FinsetImpPos) (h : ∀ a ∈ s, (y a).Tame (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    W.eqEq17 (VarPath.aux16 s y) = VarPath.aux16 s fun a => W.eqEq17 (y a) := by
  classical
  refine aux71 h hd (p := fun s => W.eqEq17 (VarPath.aux16 s y) = VarPath.aux16 s fun a => W.eqEq17 (y a)) ?_ ?_
  · rw [VarPath.aux_empty_eq_trivObj, VarPath.aux_empty_eq_trivObj, W.eqEq_trivObj_eq_trivObj]
  · intro a s I I' _ on field137 hd ih
    rw [VarPath.aux_insert_eq_add, VarPath.aux_insert_eq_add, W.eqEq_add_eq_eqEq on field137 hd, ih]
end Sum

variable {m : ℕ}

structure FinsetImpFin (I : Fin m → Finset CoordIdx) (A : Type) where
  s : Finset A
  j : A → Fin m
  w : A → ℝ
  φ : A → VarPath CoordIdx → VarPath CoordIdx
  B : A → Finset CoordIdx
  pos : ∀ a ∈ s, 0 < w a
  copy : ∀ a ∈ s, ExistsIsRenamingAnd (φ a) (I (j a)) (B a)
  field101 : (s : Set A).PairwiseDisjoint B

namespace FinsetImpFin
variable {I : Fin m → Finset CoordIdx} {A A' : Type} (𝓕 : FinsetImpFin I A) {t : Finset A} {x : Fin m → VarPath CoordIdx}

def eqEq17 (t : Finset A) (x : Fin m → VarPath CoordIdx) : VarPath CoordIdx :=
  VarPath.aux16 t fun a => (𝓕.φ a (x (𝓕.j a))).rescaleBy (𝓕.w a)

private theorem rescaleBy_tame (hx : ∀ j, (x j).Tame (I j)) {a : A} (ha : a ∈ 𝓕.s) :
    ((𝓕.φ a (x (𝓕.j a))).rescaleBy (𝓕.w a)).Tame (𝓕.B a) := ((𝓕.copy a ha).tame3 (hx _)).rescaleBy (𝓕.pos a ha)

theorem eqEq_tame (hx : ∀ j, (x j).Tame (I j)) (ht : t ⊆ 𝓕.s) : (𝓕.eqEq17 t x).Tame (t.biUnion 𝓕.B) :=
  VarPath.aux_tame_biUnion t _ _ (fun _ ha => 𝓕.rescaleBy_tame hx (ht ha)) (𝓕.field101.subset ht)

theorem eqEq_norm_pow_eq (hx : ∀ j, (x j).Tame (I j)) (ht : t ⊆ 𝓕.s) :
    (𝓕.eqEq17 t x).norm ^ 2 = ∑ a ∈ t, 𝓕.w a ^ 2 * (x (𝓕.j a)).norm ^ 2 := by
  rw [eqEq17, aux_norm_pow_eq_sum_mem_norm (fun _ ha => 𝓕.rescaleBy_tame hx (ht ha)) (𝓕.field101.subset ht)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [VarPath.IsTame.rescaleBy_norm_eq_mul ⟨_, (𝓕.copy a (ht ha)).tame3 (hx _)⟩ (𝓕.pos a (ht ha)), (𝓕.copy a (ht ha)).norm (hx _),
    mul_pow]

theorem eqEq_eq_eqEq_add_eqEq [DecidableEq A] (ht : t ⊆ 𝓕.s) (x : Fin m → VarPath CoordIdx) :
    𝓕.eqEq17 𝓕.s x = (𝓕.eqEq17 t x).add (𝓕.eqEq17 (𝓕.s \ t) x) := by
  rw [eqEq17, eqEq17, eqEq17, ← aux_union_eq_aux_add_aux, union_sdiff_of_subset ht]

theorem disjoint_biUnion [DecidableEq A] (ht : t ⊆ 𝓕.s) : Disjoint (t.biUnion 𝓕.B) ((𝓕.s \ t).biUnion 𝓕.B) :=
  (disjoint_biUnion_left _ _ _).2 fun _ ha => (disjoint_biUnion_right _ _ _).2 fun _ hb =>
    𝓕.field101 (ht ha) (mem_sdiff.1 hb).1 fun e => (mem_sdiff.1 hb).2 (e ▸ ha)

theorem eq428 [DecidableEq A'] (𝓖 : FinsetImpFin I A') (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a) :
    ∃ g, IsRenaming g ∧ ∀ x : Fin m → VarPath CoordIdx, (∀ j, (x j).Tame (I j)) →
      (𝓕.eqEq17 t x).move g = 𝓖.eqEq17 (t.image e) x := by
  have mem' : ∀ a ∈ t, e a ∈ 𝓖.s := fun a ha => mem (mem_image_of_mem e ha)
  obtain ⟨g, eq_gt_eq_gt2, hg⟩ := move_eq_of_exists_isRenaming (I := fun a => I (𝓕.j a)) (φ' := fun a => 𝓖.φ (e a))
    (B' := fun a => 𝓖.B (e a)) (fun a ha => 𝓕.copy a (ht ha)) (fun a ha => hj a ha ▸ 𝓖.copy _ (mem' a ha))
    (𝓕.field101.subset ht) fun a ha b hb ne => 𝓖.field101 (mem' a ha) (mem' b hb) (inj.ne ne)
  refine ⟨g, eq_gt_eq_gt2, fun x hx => ?_⟩
  rw [eqEq17, eqEq17, aux_move_eq_aux_eq_gt_move, aux_image_eq_aux]
  exact aux_eq_aux fun a ha => by rw [VarPath.rescaleBy_move_eq_move, hg a ha _ (hx _), hj a ha, hw a ha]
end FinsetImpFin

private theorem disjoint_image_eqEq_image {I I' : Finset CoordIdx} {c c' : ℕ} (h : Disjoint I I' ∨ c ≠ c') :
    Disjoint (I.image (CoordIdx.eqEq c)) (I'.image (CoordIdx.eqEq c')) := by
  simp only [disjoint_left, mem_image]
  rintro _ ⟨n, hn, rfl⟩ ⟨n', hn', e⟩
  obtain ⟨rfl, rfl⟩ := CoordIdx.eq_and_eq6 e
  exact h.elim (fun h => disjoint_left.1 h hn hn') fun h => h rfl

variable (W : FinsetImpPos) (c : FinImpFinset m) {x : Fin m → VarPath CoordIdx}

theorem univ_finset_fin_set : ((univ ×ˢ W.s : Finset (Fin m × ℕ)) : Set (Fin m × ℕ)).PairwiseDisjoint
    fun a => (c.I a.1).image (CoordIdx.eqEq a.2) := by
  rintro ⟨j, n⟩ - ⟨j', n'⟩ - ne
  exact disjoint_image_eqEq_image (or_iff_not_imp_right.2 fun e => c.field101 fun e' => ne (Prod.ext e' (not_not.1 e)))

def eqEq8 : FinsetImpFin c.I (Fin m × ℕ) where
  s := univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2
  φ a := VarPath.fn175 a.2
  B a := (c.I a.1).image (CoordIdx.eqEq a.2)
  pos _ ha := W.pos _ (mem_product.1 ha).2
  copy _ _ := existsIs_image_eqEq _ _
  field101 := univ_finset_fin_set W c

theorem eqEq_foldrAdd_ofFn_eq (hx : ∀ j, (x j).Tame (c.I j)) :
    W.eqEq17 (VarPath.foldrAddTrivObj (List.ofFn x)) = (eqEq8 W c).eqEq17 (eqEq8 W c).s x := by
  rw [VarPath.foldrAdd_ofFn_eq_aux, eqEq_aux_eq_aux W (fun j _ => hx j) fun _ _ _ _ ne => c.field101 ne]
  exact (aux_eq_aux_eq_gt_aux_eq univ W.s fun a => ((x a.1).fn175 a.2).rescaleBy (W.w a.2)).symm

theorem pairwiseDisjoint_eq_gt_one (s : Set (Σ j, Fin (c.q j) × ℕ)) :
    s.PairwiseDisjoint fun a => (c.I' a.1 a.2.1).image (CoordIdx.eqEq a.2.2) := by
  rintro ⟨j, k, n⟩ - ⟨j', k', n'⟩ - ne
  refine disjoint_image_eqEq_image (or_iff_not_imp_right.2 fun e => c.pairwiseFinEq (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e' => ne ?_)
  cases e'
  cases not_not.1 e
  rfl

theorem zero_lt_one_div (j : Fin m) : 0 < 1 / √(c.q j) := one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))

def power2 : FinsetImpFin c.I (Σ j, Fin (c.q j) × ℕ) where
  s := univ.sigma fun _ => univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2.2 * (1 / √(c.q a.1))
  φ a x := (x.move (c.g a.1 a.2.1).1).fn175 a.2.2
  B a := (c.I' a.1 a.2.1).image (CoordIdx.eqEq a.2.2)
  pos _ ha := mul_pos (W.pos _ (mem_product.1 (mem_sigma.1 ha).2).2) (zero_lt_one_div c _)
  copy _ _ := (existsIs_image_eqEq _ _).comp (existsIs_move_one c _ _)
  field101 := pairwiseDisjoint_eq_gt_one c _

theorem eqEq_pow_eq_power2 (hx : ∀ j, (x j).Tame (c.I j)) : W.eqEq17 (c.pow x) = (power2 W c).eqEq17 (power2 W c).s x := by
  have on : ∀ j k, ((x j).move (c.g j k).1).Tame (c.I' j k) := fun j k => (existsIs_move_one c j k).tame3 (hx j)
  have field101 : ∀ j, ((univ : Finset (Fin (c.q j))) : Set (Fin (c.q j))).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => c.pairwiseFinEq (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by cases e; rfl)
  have pairwiseFinEq : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fun j => univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (disjoint_biUnion_left _ _ _).2 fun k _ => (disjoint_biUnion_right _ _ _).2 fun k' _ =>
      c.pairwiseFinEq (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
  simp only [FinImpFinset.pow, VarPath.foldrAdd_ofFn_eq_aux]
  rw [eqEq_aux_eq_aux W (fun j _ => (VarPath.aux_tame_biUnion _ _ _ (fun k _ => on j k) (field101 j)).rescaleBy (zero_lt_one_div c j)) pairwiseFinEq]
  refine Eq.trans (aux_eq_aux fun j _ => ?_) (aux_sigma_eq_aux _ _ _).symm
  rw [W.eqEq_rescaleBy_eq_eqEq (zero_lt_one_div c j), eqEq_aux_eq_aux W (fun k _ => on j k) (field101 j), aux_eq_gt_rescaleBy_eq_aux_rescaleBy _ _ (zero_lt_one_div c j),
    aux_eq_aux_eq_gt_aux_eq]
  refine aux_eq_aux fun k _ => ?_
  rw [FinsetImpPos.eqEq17, aux_eq_gt_rescaleBy_eq_aux_rescaleBy _ _ (zero_lt_one_div c j)]
  exact aux_eq_aux fun n _ => by rw [VarPath.rescaleBy_eq_rescaleBy_mul, mul_comm]; rfl

end CoreLib.NSExistsIsRenaming
