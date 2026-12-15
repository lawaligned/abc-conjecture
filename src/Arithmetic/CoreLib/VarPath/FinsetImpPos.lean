module

public import Arithmetic.CoreLib.ConvexityImports
public import Arithmetic.CoreLib.CarrierEqAbsRenamingMulMem
import Arithmetic.CoreLib.NSEq.PrOfEqGtOne
import Arithmetic.CoreLib.NSEq.LiftEqLeZeroEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {N : Type} [Alphabet N] [DecidableEq N]

theorem fin_size_eq_gt_of_entropy_eq (I : Finset N) (Y : VarT N) :
    entropy I Y = ImpAbbrevAbbrevAux.H fun a : (n : I) → Fin (Alphabet.size (n : N)) => Quotient.mk Y (extend2 I a) :=
  NSEq6.fin_size_eq_gt_of_entropy_eq I Y
theorem zero_le_entropy (I : Finset N) (Y : VarT N) : 0 ≤ entropy I Y :=
  (fin_size_eq_gt_of_entropy_eq I Y).symm ▸ ImpAbbrevAbbrevAux.zero_le24 _
theorem entropy_top_varT_eq_zero (I : Finset N) : entropy I (⊤ : VarT N) = 0 :=
  NSEq6.entropy_top_varT_eq_zero I
theorem entropy_le_entropy (I : Finset N) {Y Y' : VarT N} (h : Y ≤ Y') : entropy I Y' ≤ entropy I Y :=
  NSEq6.entropy_le_entropy I h
theorem eq271 {I : Finset N} {Y Y' : VarT N} (hY : Y.Supported I) (h : Y ≤ Y') (e : entropy I Y ≤ entropy I Y') :
    Y = Y' :=
  NSEq6.eq271 hY h e
theorem entropy_eq_entropy {I I' : Finset N} (h : I ⊆ I') {Y : VarT N} (hY : Y.Supported I) : entropy I' Y = entropy I Y :=
  NSEq6.entropy_eq_entropy h hY
theorem entropy_union_eq_entropy_add_entropy {I I' : Finset N} (h : Disjoint I I') {Y Y' : VarT N} (hY : Y.Supported I)
    (hY' : Y'.Supported I') : entropy (I ∪ I') (Y ⊓ Y') = entropy I Y + entropy I' Y' :=
  NSEq6.entropy_union_eq_entropy_add_entropy h hY hY'

namespace VarPath
variable {I I' : Finset N} {x x' y : VarPath N}
theorem Tame.tame2 (h : x.Tame I) (le : I ⊆ I') : x.Tame I' :=
  NeZeroImp.tame h le
theorem Tame.inter2 (h : x.Tame I) (h' : x.Tame I') : x.Tame (I ∩ I') :=
  NSEq6.tame_inter h h'
theorem and10 {κ : Type} [Finite κ] (x : κ → VarPath N) (h : ∀ i, (x i).IsTame) : ∃ I, ∀ i, (x i).Tame I := by
  have := Fintype.ofFinite κ
  choose A hA using h
  exact ⟨Finset.univ.biUnion A, fun i => (hA i).tame2 (Finset.subset_biUnion_of_mem A (Finset.mem_univ i))⟩
theorem tame4 {Y : VarT N} (h : Y.Supported I) : (F Y).Tame I :=
  NSEq6.eq533 Y I ▸ (NSEq6.struct_eq_gt_le h 0 1 zero_le_one).tame3
theorem leSub_tame {Y : VarT N} (h : Y.Supported I) : (leSubOne Y I).Tame I :=
  NSEq6.leSub_eq_leZero_eq Y I ▸ (NSEq6.struct_eq_gt_le h (-1) 0 neg_one_lt_zero.le).tame3
theorem trivObj_varPath_tame : (trivObj : VarPath N).Tame I :=
  tame4 le_top
theorem posPath {Y : VarT N} (h : Y.Supported I) : (F Y).PosPath :=
  ⟨⟨I, tame4 h⟩, fun _ ht => ite_eq_left ht⟩
theorem Tame.rescaleBy (h : x.Tame I) {ξ : ℝ} (hξ : 0 < ξ) : (x.rescaleBy ξ).Tame I := by
  rw [← NSEq6.leZero_eq h, NSEq6.leZero_rescaleBy_eq_leZero hξ]
  exact ((NSEq6.struct31 h).comp (continuous_id.div_const ξ) (fun _ _ st => div_le_div_of_nonneg_right st hξ.le)
    fun t => ⟨t * ξ, mul_div_cancel_right₀ t hξ.ne'⟩).tame3
theorem Tame.add (h : x.Tame I) (h' : x'.Tame I') (hd : Disjoint I I') : (x.add x').Tame (I ∪ I') :=
  NSEq6.add_eq_leZero_union h h' hd ▸ ((NSEq6.struct31 h).aux41 (NSEq6.struct31 h')).tame3
theorem Tame.move (h : x.Tame I) {g : Equiv.Perm (Sample N)} (h₁ : (ofCoords I).move g = ofCoords I')
    (h₂ : (offPart I).move g = offPart I') : (x.move g).Tame I' := by
  rw [← NSEq6.leZero_eq h, NSEq6.leZero_move_eq_leZero h₂]
  exact ((NSEq6.struct31 h).move h₁).tame3
theorem IsTame.move (h : x.IsTame) {g : Equiv.Perm (Sample N)} (hg : IsRenaming g) : (x.move g).IsTame :=
  NeZeroImp.move_isTame h hg (hg.imp fun _ => Renaming.inv2)
theorem Tame.move_eq3 (h : x.Tame I') {g : Equiv.Perm (Sample N)} (hg : Renaming g I)
    (hd : Disjoint I I') : x.move g = x := by
  rw [← NSEq6.leZero_eq h, NSEq6.leZero_move_eq_leZero (NSEq6.offPart_move_eq_offPart hg hd)]
  congr 1
  exact funext fun t => hg.move_eq3 hd (NSEq6.supported4 x I' t)
theorem Tame.lift (h : x.Tame I) {ϱ : ℝ} (h6 : 0 ≤ ϱ) : (x.lift ϱ I).Tame I :=
  ((NSEq6.struct31 h).comp (continuous_sub_right ϱ) (fun _ _ st => sub_le_sub_right st ϱ)
    fun t => ⟨t + ϱ, add_sub_cancel_right t ϱ⟩).tame3
theorem Tame.lift_posPath (h : x.Tame I) : ∀ᶠ ϱ : ℝ in atTop, (x.lift ϱ I).PosPath := by
  obtain ⟨t₀, ht₀⟩ := (NSEq6.struct31 h).low
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (-t₀)] with ϱ h₀ h₁
  refine ⟨⟨I, h.lift h₀⟩, fun t ht => (ite_eq_left ht).trans (NSEq6.offPart_eq_bot ?_)⟩
  exact ((NSEq6.struct31 h).mono (by linarith)).trans ht₀
theorem add_comm' (x x' : VarPath N) : x.add x' = x'.add x :=
  funext fun t => by rw [add, add, sup_comm, inf_comm]
theorem add_trivObj_eq (x : VarPath N) : x.add trivObj = x := by
  funext t
  simp only [add, NeZeroImp.trivObj_varPath_eq_le_zero_bot_top]
  split_ifs
  exacts [sup_bot_eq _, inf_top_eq _]
theorem rescaleBy_one_eq (x : VarPath N) : x.rescaleBy 1 = x :=
  funext fun t => congrArg x (div_one t)
theorem rescaleBy_eq_rescaleBy_mul (ξ field47 : ℝ) (x : VarPath N) : (x.rescaleBy field47).rescaleBy ξ = x.rescaleBy (ξ * field47) :=
  funext fun t => congrArg x (div_div t ξ field47)
theorem trivObj_varPath_rescaleBy_eq {ξ : ℝ} (hξ : 0 < ξ) : (trivObj : VarPath N).rescaleBy ξ = trivObj := by
  funext t
  simp only [rescaleBy, NeZeroImp.trivObj_varPath_eq_le_zero_bot_top, NSEq6.div_le_zero_iff hξ]
theorem add_eq {ξ : ℝ} (hξ : 0 < ξ) (x x' : VarPath N) : (x.add x').rescaleBy ξ = (x.rescaleBy ξ).add (x'.rescaleBy ξ) := by
  funext t
  simp only [rescaleBy, add, NSEq6.div_le_zero_iff hξ]
theorem rescaleBy_move_eq_move (g : Equiv.Perm (Sample N)) (ξ : ℝ) (x : VarPath N) :
    (x.rescaleBy ξ).move g = (x.move g).rescaleBy ξ := rfl
theorem move_add (g : Equiv.Perm (Sample N)) (x x' : VarPath N) :
    (x.add x').move g = (x.move g).add (x'.move g) := by
  funext t
  simp only [move, add]
  split_ifs
  exacts [VarT.move_eq_move3 g _ _, VarT.move_eq_move2 g _ _]
theorem move_eq (g : Equiv.Perm (Sample N)) : (trivObj : VarPath N).move g = trivObj := by
  funext t
  simp only [move, NeZeroImp.trivObj_varPath_eq_le_zero_bot_top]
  split_ifs
  exacts [NSEq6.bot_varT_move_eq g, NSEq6.top_varT_move_eq g]
theorem move_eq2 (g : Equiv.Perm (Sample N)) (Y : VarT N) : (F Y).move g = F (Y.move g) := by
  funext t
  simp only [move, F]
  split_ifs
  exacts [NSEq6.bot_varT_move_eq g, rfl, NSEq6.top_varT_move_eq g]
theorem Tame.lift_zero_eq (h : x.Tame I) : x.lift 0 I = x := by
  simp only [NSEq6.lift_eq_leZero_eq, sub_zero]
  exact NSEq6.leZero_eq h
theorem Tame.lift_eq_lift_add (h : x.Tame I) (ϱ arg38 : ℝ) : (x.lift ϱ I).lift arg38 I = x.lift (ϱ + arg38) I := by
  rw [NSEq6.lift_eq_leZero_eq arg38, NSEq6.lift_eq_leZero_eq ϱ, NSEq6.lift_eq_leZero_eq, NSEq6.leZero_eq2 fun _ => NSEq6.supported4 x I _]
  simp only [sub_sub, add_comm arg38 ϱ]
theorem leSub_top_lift_one : (leSubOne ⊤ I).lift 1 I = (trivObj : VarPath N) := by
  rw [trivObj, NSEq6.eq533 ⊤ I, NSEq6.leSub_eq_leZero_eq, NSEq6.lift_eq_leZero_eq,
    NSEq6.leZero_eq2 (NSEq6.struct_eq_gt_le le_top (-1) 0 neg_one_lt_zero.le).on]
  simp only [ite_self, sub_le_iff_le_add, neg_add_cancel]
theorem add_lift_union_eq (h : x.Tame I) (h' : x'.Tame I') (hd : Disjoint I I') {ϱ : ℝ} (h6 : 0 ≤ ϱ) :
    (x.add x').lift ϱ (I ∪ I') = (x.lift ϱ I).add (x'.lift ϱ I') := by
  rw [NSEq6.add_eq_leZero_union h h' hd, NSEq6.lift_eq_leZero_eq, NSEq6.lift_eq_leZero_eq, NSEq6.lift_eq_leZero_eq,
    NSEq6.leZero_eq2 ((NSEq6.struct31 h).aux41 (NSEq6.struct31 h')).on,
    NSEq6.leZero_add_leZero_eq (fun _ => NSEq6.supported4 x I _) (fun _ => NSEq6.supported4 x' I' _) hd]
theorem lift_rescaleBy_eq_rescaleBy {ξ : ℝ} (hξ : 0 < ξ) (ϱ : ℝ) (x : VarPath N) :
    (x.lift ϱ I).rescaleBy ξ = (x.rescaleBy ξ).lift (ξ * ϱ) I := by
  rw [NSEq6.lift_eq_leZero_eq, NSEq6.lift_eq_leZero_eq, NSEq6.leZero_rescaleBy_eq_leZero hξ]
  simp only [fn70, rescaleBy, sub_div, mul_div_cancel_left₀ ϱ hξ.ne']
theorem lift_move_eq_move {g : Equiv.Perm (Sample N)} (hg : Renaming g I) (ϱ : ℝ) (x : VarPath N) :
    (x.lift ϱ I).move g = (x.move g).lift ϱ I := by
  rw [NSEq6.lift_eq_leZero_eq, NSEq6.lift_eq_leZero_eq, NSEq6.leZero_move_eq_leZero hg.ofCoords_move_eq_ofCoords_move.2]
  simp only [fn70, move, VarT.move_eq_move3, hg.ofCoords_move_eq_ofCoords_move.1]

def aux16 {J : Type} (s : Finset J) (x : J → VarPath N) : VarPath N :=
  fun t => if t ≤ 0 then s.sup fun j => x j t else s.inf fun j => x j t
theorem aux_empty_eq_trivObj {J : Type} (x : J → VarPath N) : aux16 ∅ x = trivObj :=
  funext fun t => by rw [aux16, NeZeroImp.trivObj_varPath_eq_le_zero_bot_top, Finset.sup_empty, Finset.inf_empty]
theorem aux_insert_eq_add {J : Type} [DecidableEq J] (s : Finset J) (j : J) (x : J → VarPath N) :
    aux16 (insert j s) x = (x j).add (aux16 s x) := by
  funext t
  simp only [aux16, add, Finset.sup_insert, Finset.inf_insert]
  split_ifs <;> rfl
private theorem disjoint_biUnion2 {J : Type} [DecidableEq J] {s : Finset J} {j : J} {A : J → Finset N}
    (hj : j ∉ s) (hd : ((insert j s : Finset J) : Set J).PairwiseDisjoint A) : Disjoint (A j) (s.biUnion A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hi =>
    hd (Finset.mem_insert_self j s) (Finset.mem_insert_of_mem hi) fun e => hj (e ▸ hi)
theorem aux_tame_biUnion {J : Type} (s : Finset J) (x : J → VarPath N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).Tame (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (aux16 s x).Tame (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact aux_empty_eq_trivObj x ▸ trivObj_varPath_tame
  | insert j s hj ih =>
    rw [aux_insert_eq_add, Finset.biUnion_insert]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) (hd.subset (Finset.subset_insert j s)))
      (disjoint_biUnion2 hj hd)
private theorem aux_eq_aux {J : Type} {s : Finset J} {x y : J → VarPath N} (h : ∀ j ∈ s, x j = y j) :
    aux16 s x = aux16 s y := by
  funext t
  rw [aux16, aux16, Finset.sup_congr rfl fun j hj => congrFun (h j hj) t,
    Finset.inf_congr rfl fun j hj => congrFun (h j hj) t]
private theorem eq104 {J : Type} (s : Finset J) : aux16 s (fun _ => (trivObj : VarPath N)) = trivObj := by
  funext t
  simp only [aux16, NeZeroImp.trivObj_varPath_eq_le_zero_bot_top]
  split_ifs
  exacts [Finset.sup_bot s, Finset.inf_top s]
private theorem aux_eq_gt_rescaleBy_eq_aux_rescaleBy {J : Type} (s : Finset J) (x : J → VarPath N) {ξ : ℝ} (hξ : 0 < ξ) :
    aux16 s (fun j => (x j).rescaleBy ξ) = (aux16 s x).rescaleBy ξ := by
  funext t
  simp only [aux16, rescaleBy, NSEq6.div_le_zero_iff hξ]
private theorem aux_eq_gt_add {J : Type} (s : Finset J) (x y : J → VarPath N) :
    aux16 s (fun j => (x j).add (y j)) = (aux16 s x).add (aux16 s y) := by
  funext t
  simp only [aux16, add]
  split_ifs
  exacts [Finset.sup_sup, Finset.inf_inf]
private theorem rescaleBy_field_rescaleBy_eq (ξ field47 : ℝ) (x : VarPath N) : (x.rescaleBy field47).rescaleBy ξ = (x.rescaleBy ξ).rescaleBy field47 := by
  rw [rescaleBy_eq_rescaleBy_mul, rescaleBy_eq_rescaleBy_mul, mul_comm]
private theorem aux_eq_gt_move {J : Type} (s : Finset J) (A : J → Finset N)
    (hd : (s : Set J).PairwiseDisjoint A) (g : J → Equiv.Perm (Sample N)) (hg : ∀ j ∈ s, Renaming (g j) (A j)) :
    ∃ g', Renaming g' (s.biUnion A) ∧ ∀ x : J → VarPath N, (∀ j ∈ s, (x j).Tame (A j)) →
      aux16 s (fun j => (x j).move (g j)) = (aux16 s x).move g' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.one_one _, fun x _ => by rw [aux_empty_eq_trivObj, aux_empty_eq_trivObj, move_one_eq]⟩
  | insert j s hj ih =>
    have hds := hd.subset (Finset.subset_insert j s)
    have hdj := disjoint_biUnion2 hj hd
    have x2 := hg j (Finset.mem_insert_self j s)
    obtain ⟨g', hg', hx⟩ := ih hds fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.biUnion_insert]
    refine ⟨g j * g', (x2.mono Finset.subset_union_left).mul (hg'.mono Finset.subset_union_right), fun x h => ?_⟩
    have hs : ∀ i ∈ s, (x i).Tame (A i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have x3 := (aux_tame_biUnion s x A hs hds).move hg'.ofCoords_move_eq_ofCoords_move.1 hg'.ofCoords_move_eq_ofCoords_move.2
    rw [aux_insert_eq_add, aux_insert_eq_add, hx x hs, move_mul, move_add, move_add,
      (h j (Finset.mem_insert_self j s)).move_eq3 hg' hdj.symm, x3.move_eq3 x2 hdj]

end VarPath

structure PlusImpIsTame (Q : VarPath N → Prop) : Prop where
  plus : ∀ {x}, Q x → x.IsTame
  zero : Q VarPath.trivObj
  scale : ∀ {x} {ξ : ℝ}, Q x → 0 < ξ → Q (x.rescaleBy ξ)
  add : ∀ {x x' I I'}, Q x → Q x' → x.Tame I → x'.Tame I' → Disjoint I I' → Q (x.add x')
  move : ∀ {x g}, Q x → IsRenaming g → Q (x.move g)
theorem plusImp_posPath_varPath_imp : PlusImpIsTame (VarPath.PosPath : VarPath N → Prop) := by
  refine ⟨And.left, VarPath.posPath (I := ∅) le_top, fun h hξ => ⟨h.1.imp fun _ h => h.rescaleBy hξ, fun t ht => ?_⟩,
    fun hx hx' h h' hd => ⟨⟨_, h.add h' hd⟩, fun t ht => ?_⟩, fun h hg => ⟨h.1.move hg, fun t ht => ?_⟩⟩
  · exact h.2 _ ((NSEq6.div_le_zero_iff hξ).2 ht)
  · rw [VarPath.add, ite_eq_left ht, hx.2 t ht, hx'.2 t ht, sup_idem]
  · rw [VarPath.move, h.2 t ht, NSEq6.bot_varT_move_eq]
theorem plusImp_isTame_varPath_imp : PlusImpIsTame (VarPath.IsTame : VarPath N → Prop) :=
  ⟨id, ⟨∅, VarPath.trivObj_varPath_tame⟩, fun h hξ => h.imp fun _ h => h.rescaleBy hξ, fun _ _ h h' hd => ⟨_, h.add h' hd⟩,
    fun h hg => h.move hg⟩

namespace VarPath
variable {I : Finset CoordIdx} {x x' : VarPath CoordIdx}
def foldrAddTrivObj (l : List (VarPath CoordIdx)) : VarPath CoordIdx := l.foldr VarPath.add VarPath.trivObj
theorem foldrAdd_ofFn_eq_aux {n : ℕ} (x : Fin n → VarPath CoordIdx) : foldrAddTrivObj (List.ofFn x) = aux16 Finset.univ x := by
  induction n with
  | zero => exact (aux_empty_eq_trivObj x).symm
  | succ n ih =>
    rw [List.ofFn_succ, foldrAddTrivObj, List.foldr_cons, ← foldrAddTrivObj, ih, Fin.univ_succ]
    funext t
    simp only [aux16, add, Finset.sup_cons, Finset.inf_cons, Finset.sup_map, Finset.inf_map]
    split_ifs <;> rfl
theorem Tame.fn175 (h : x.Tame I) (c : ℕ) : (x.fn175 c).Tame (I.image (CoordIdx.eqEq c)) := by
  obtain ⟨g, h₁, h₂, hg⟩ := eq_move_one c I
  exact hg x h ▸ h.move h₁ h₂
theorem trivObj_varPath_coordIdx_eq (c : ℕ) : (trivObj : VarPath CoordIdx).fn175 c = trivObj := by
  obtain ⟨g, -, -, hg⟩ := eq_move_one c ∅
  rw [hg _ trivObj_varPath_tame, move_eq]
theorem rescaleBy_eq_rescaleBy (c : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (x : VarPath CoordIdx) : (x.rescaleBy ξ).fn175 c = (x.fn175 c).rescaleBy ξ := by
  funext t
  simp only [fn175, rescaleBy, NSEq6.div_le_zero_iff hξ]
theorem add_eq_add7 (c : ℕ) {I' : Finset CoordIdx} (h : x.Tame I) (h' : x'.Tame I') (hd : Disjoint I I') :
    (x.add x').fn175 c = (x.fn175 c).add (x'.fn175 c) := by
  obtain ⟨g, -, -, hg⟩ := eq_move_one c (I ∪ I')
  rw [hg _ (h.add h' hd), hg _ (h.tame2 Finset.subset_union_left),
    hg _ (h'.tame2 Finset.subset_union_right), move_add]
end VarPath

structure FinImpFinset (m : ℕ) where
  I : Fin m → Finset CoordIdx
  field101 : Pairwise fun j j' => Disjoint (I j) (I j')
  q : Fin m → ℕ
  pos : ∀ j, 0 < q j
  g : ∀ j, Fin (q j) → RenamingGroup CoordIdx
  I' : ∀ j, Fin (q j) → Finset CoordIdx
  eq71 : ∀ j k, VarT.move (g j k).1 (ofCoords (I j)) = ofCoords (I' j k)
  offPartMoveEqOffPart : ∀ j k, VarT.move (g j k).1 (offPart (I j)) = offPart (I' j k)
  pairwiseFinEq : Pairwise fun a b : Σ j, Fin (q j) => Disjoint (I' a.1 a.2) (I' b.1 b.2)

def FinImpFinset.pow {m : ℕ} (c : FinImpFinset m) (x : Fin m → VarPath CoordIdx) : VarPath CoordIdx :=
  VarPath.foldrAddTrivObj (List.ofFn fun j =>
    (VarPath.foldrAddTrivObj (List.ofFn fun k => (x j).move (c.g j k).1)).rescaleBy (1 / √(c.q j)))

namespace FinImpFinset
variable {m : ℕ} (c : FinImpFinset m) {x : Fin m → VarPath CoordIdx}
private theorem zero_lt16 (j : Fin m) : 0 < 1 / √(c.q j : ℝ) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
theorem pow_isTame_and_foldrAdd (h : ∀ j, (x j).Tame (c.I j)) : (c.pow x).IsTame ∧ (VarPath.foldrAddTrivObj (List.ofFn x)).IsTame := by
  simp only [pow, VarPath.foldrAdd_ofFn_eq_aux]
  refine ⟨⟨_, VarPath.aux_tame_biUnion _ _ (fun j => Finset.univ.biUnion (c.I' j)) (fun j _ => ?_) fun j _ j' _ ne => ?_⟩,
    ⟨_, VarPath.aux_tame_biUnion _ _ c.I (fun j _ => h j) fun _ _ _ _ ne => c.field101 ne⟩⟩
  · refine (VarPath.aux_tame_biUnion _ _ _ (fun k _ => (h j).move (c.eq71 j k) (c.offPartMoveEqOffPart j k)) fun k _ k' _ ne => ?_).rescaleBy
      (c.zero_lt16 j)
    exact c.pairwiseFinEq (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by simpa using e)
  · refine (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2 fun k' _ => ?_
    exact c.pairwiseFinEq (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
theorem pow_eq_gt_rescaleBy {ξ : ℝ} (hξ : 0 < ξ) (x : Fin m → VarPath CoordIdx) :
    c.pow (fun j => (x j).rescaleBy ξ) = (c.pow x).rescaleBy ξ ∧
      VarPath.foldrAddTrivObj (List.ofFn fun j => (x j).rescaleBy ξ) = (VarPath.foldrAddTrivObj (List.ofFn x)).rescaleBy ξ := by
  simp only [pow, VarPath.foldrAdd_ofFn_eq_aux, VarPath.rescaleBy_move_eq_move, VarPath.aux_eq_gt_rescaleBy_eq_aux_rescaleBy _ _ hξ, VarPath.rescaleBy_field_rescaleBy_eq _ ξ, and_self]
theorem pow_eq_gt_trivObj : c.pow (fun _ => VarPath.trivObj) = VarPath.trivObj ∧
    VarPath.foldrAddTrivObj (List.ofFn fun _ : Fin m => VarPath.trivObj) = VarPath.trivObj := by
  simp only [pow, VarPath.foldrAdd_ofFn_eq_aux, VarPath.move_eq, VarPath.eq104, VarPath.trivObj_varPath_rescaleBy_eq (c.zero_lt16 _),
    and_self]
end FinImpFinset

structure FinsetImpPos where
  s : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ c ∈ s, 0 < w c
  sq : ∑ c ∈ s, w c ^ 2 = 1

namespace FinsetImpPos
variable (W : FinsetImpPos) {I I' : Finset CoordIdx} {x x' : VarPath CoordIdx}
def eqEq17 (x : VarPath CoordIdx) : VarPath CoordIdx := VarPath.aux16 W.s fun c => (x.fn175 c).rescaleBy (W.w c)
def oneEq (I : Finset CoordIdx) : Finset CoordIdx := W.s.biUnion fun c => I.image (CoordIdx.eqEq c)
private theorem set_pairwiseDisjoint_eq_gt (I : Finset CoordIdx) :
    (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (CoordIdx.eqEq c) := fun c _ c' _ ne => by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
  exact ne (CoordIdx.eq_and_eq6 e).1.symm
theorem eqEq_tame (h : x.Tame I) : (W.eqEq17 x).Tame (W.oneEq I) :=
  VarPath.aux_tame_biUnion _ _ _ (fun c hc => (h.fn175 c).rescaleBy (W.pos c hc)) (W.set_pairwiseDisjoint_eq_gt I)
theorem disjoint_oneEq2 (h : Disjoint I I') : Disjoint (W.oneEq I) (W.oneEq I') := by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  simp only [oneEq, Finset.mem_biUnion, Finset.mem_image] at hn hn'
  obtain ⟨c, -, a, ha, rfl⟩ := hn
  obtain ⟨c', -, b, hb, e⟩ := hn'
  exact Finset.disjoint_left.1 h ha ((CoordIdx.eq_and_eq6 e).2 ▸ hb)
theorem eqEq_trivObj_eq_trivObj : W.eqEq17 VarPath.trivObj = VarPath.trivObj :=
  (VarPath.aux_eq_aux fun c hc => by rw [VarPath.trivObj_varPath_coordIdx_eq, VarPath.trivObj_varPath_rescaleBy_eq (W.pos c hc)]).trans
    (VarPath.eq104 W.s)
theorem eqEq_rescaleBy_eq_eqEq {ξ : ℝ} (hξ : 0 < ξ) (x : VarPath CoordIdx) : W.eqEq17 (x.rescaleBy ξ) = (W.eqEq17 x).rescaleBy ξ :=
  (VarPath.aux_eq_aux fun c _ => by rw [VarPath.rescaleBy_eq_rescaleBy c hξ, VarPath.rescaleBy_field_rescaleBy_eq]).trans (VarPath.aux_eq_gt_rescaleBy_eq_aux_rescaleBy W.s _ hξ)
theorem eqEq_add_eq_eqEq (h : x.Tame I) (h' : x'.Tame I') (hd : Disjoint I I') :
    W.eqEq17 (x.add x') = (W.eqEq17 x).add (W.eqEq17 x') :=
  (VarPath.aux_eq_aux fun c hc => by rw [VarPath.add_eq_add7 c h h' hd, VarPath.add_eq (W.pos c hc)]).trans
    (VarPath.aux_eq_gt_add W.s _ _)
theorem eq421 {g : Equiv.Perm (Sample CoordIdx)} (hg : Renaming g I) :
    ∃ g', IsRenaming g' ∧ ∀ x : VarPath CoordIdx, x.Tame I → W.eqEq17 (x.move g) = (W.eqEq17 x).move g' := by
  choose r h₁ h₂ hr using fun c => eq_move_one c I
  obtain ⟨g', hg', hsum⟩ := VarPath.aux_eq_gt_move W.s _ (W.set_pairwiseDisjoint_eq_gt I)
    (fun c => (r c).1 * g * (r c).1⁻¹) fun c _ => NSEq6.renaming_inv_mul hg (h₁ c) (h₂ c)
  refine ⟨g', ⟨_, hg'⟩, fun x hx => ?_⟩
  rw [eqEq17, eqEq17, ← hsum _ fun c hc => (hx.fn175 c).rescaleBy (W.pos c hc)]
  refine VarPath.aux_eq_aux fun c _ => ?_
  rw [VarPath.rescaleBy_move_eq_move, hr c _ (hx.move hg.ofCoords_move_eq_ofCoords_move.1 hg.ofCoords_move_eq_ofCoords_move.2), hr c x hx, ← VarPath.move_mul,
    ← VarPath.move_mul, inv_mul_cancel_right]
end FinsetImpPos

end CoreLib
