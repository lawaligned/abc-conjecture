module

public import Arithmetic.CoreLib.VarPath.FinsetImpPos
import Arithmetic.CoreLib.NSAntiAntitoneLeft.InnerOnTrivObjEqZero
import Arithmetic.CoreLib.Sample

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
variable {N : Type} [Alphabet N] [DecidableEq N]

namespace VarPath
open NSAntiAntitoneLeft
variable {I I' : Finset N} {x x' y : VarPath N}
theorem TameAndTame.symm (h : TameAndTame I x x') : TameAndTame I x' x := tameAnd3 h
theorem Tame.tameAnd_rescaleBy_field (h : x.Tame I) {ξ field47 : ℝ} (hξ : 0 < ξ) (h6 : 0 < field47) :
    TameAndTame I (x.rescaleBy ξ) (x.rescaleBy field47) :=
  ⟨h.rescaleBy hξ, h.rescaleBy h6, fun _ _ => (tameAnd h).2.2 _ _⟩
theorem Tame.tameAnd_trivObj (h : x.Tame I) : TameAndTame I x trivObj :=
  ⟨h, trivObj_varPath_tame, fun s t => trivObj_varPath_eq_le (I := I) t ▸ le_ofCoords_top_or (supported4 x I s) _⟩
theorem TameAndTame.lift' (h : TameAndTame I x x') {ϱ arg38 : ℝ} (h8 : 0 ≤ ϱ) (h9 : 0 ≤ arg38) :
    TameAndTame I (x.lift ϱ I) (x'.lift arg38 I) :=
  ⟨h.1.lift h8, h.2.1.lift h9, fun s t => by rw [lift_eq_sub, lift_eq_sub]; exact h.2.2 _ _⟩
theorem Tame.tameAnd_lift_and_tameAnd (h : x.Tame I) {ϱ arg38 : ℝ} (h8 : 0 ≤ ϱ) (h9 : 0 ≤ arg38) :
    TameAndTame I (x.lift ϱ I) (x.lift arg38 I) ∧ TameAndTame I (x.lift ϱ I) (F (ofCoords I)) ∧
      TameAndTame I x (leSubOne ⊤ I) :=
  ⟨(tameAnd h).lift' h8 h9,
    ⟨h.lift h8, tame4 le_rfl, fun s t => ofCoords_eq_le_one (I := I) t ▸ le_ofCoords_top_or (supported4 _ I s) _⟩,
    ⟨h, leSub_tame le_top, fun s t => leSub_top_eq_le (I := I) t ▸ le_ofCoords_top_or (supported4 x I s) _⟩⟩
theorem TameAndTame.lift (h : TameAndTame I x x') {ϱ : ℝ} (h8 : 0 ≤ ϱ) :
    TameAndTame I (x.lift ϱ I) (x'.lift ϱ I) ∧ distOn I (x.lift ϱ I) (x'.lift ϱ I) = distOn I x x' := by
  refine ⟨h.lift' h8 h8, congrArg Real.sqrt (NSAntiAntitoneLeft.integral_zero_entropy_ofCoords fun r hr => ?_)⟩
  rw [lift_heightFn_eq_add h.1 ϱ hr, lift_heightFn_eq_add h.2.1 ϱ hr, add_sub_add_left_eq_sub]
theorem innerOn_rescaleBy_field_eq (x x' : VarPath N) {ξ field47 : ℝ} (hξ : 0 < ξ) (h6 : 0 < field47) :
    innerOn I (x.rescaleBy ξ) (x'.rescaleBy field47) = ξ * field47 * innerOn I x x' := by
  simp only [innerOn, rescaleBy_heightFn_eq_mul_heightFn _ hξ, rescaleBy_heightFn_eq_mul_heightFn _ h6, mul_mul_mul_comm ξ _ field47,
    intervalIntegral.integral_const_mul]
theorem TameAndTame.rescaleBy (h : TameAndTame I x x') {ξ field47 : ℝ} (hξ : 0 < ξ) (h6 : 0 < field47) :
    TameAndTame I (x.rescaleBy ξ) (x'.rescaleBy field47) ∧ innerOn I (x.rescaleBy ξ) (x'.rescaleBy field47) = ξ * field47 * innerOn I x x' :=
  ⟨⟨h.1.rescaleBy hξ, h.2.1.rescaleBy h6, fun _ _ => h.2.2 _ _⟩, innerOn_rescaleBy_field_eq x x' hξ h6⟩
theorem tameAnd_and_innerOn_eq {Y Y' : VarT N} (h : Y.Supported I) (le : Y ≤ Y') :
    TameAndTame I (F Y) (F Y') ∧ innerOn I (F Y) (F Y') = entropy I Y' := by
  have h' : Y'.Supported I := h.trans le
  refine ⟨⟨tame4 h, tame4 h', fun s t => ?_⟩, innerOn_eq_entropy h le⟩
  rw [eq_le_zero_ofCoords h, eq_le_zero_ofCoords h']
  split_ifs
  exacts [.inl le_rfl, .inl h', .inl le_top, .inr h, .inl le, .inl le_top, .inr le_top, .inr le_top, .inl le_rfl]
theorem innerOn_eq_innerOn2 (h : TameAndTame I x x') (h' : TameAndTame I' x x') : innerOn I x x' = innerOn I' x x' :=
  (innerOn_eq_innerOn (h.1.inter2 h'.1) (h.2.1.inter2 h'.2.1) Finset.inter_subset_left h).trans
    (innerOn_eq_innerOn (h.1.inter2 h'.1) (h.2.1.inter2 h'.2.1) Finset.inter_subset_right h').symm
theorem innerOn_eq_innerOn3 (I : Finset N) (x x' : VarPath N) : innerOn I x x' = innerOn I x' x := by
  simp only [innerOn, mul_comm]
theorem distOn_pow_eq_innerOn (h : x.Tame I) (h' : x'.Tame I) :
    distOn I x x' ^ 2 = innerOn I x x + innerOn I x' x' - 2 * innerOn I x x' := by
  have := (fn131 h).integral_sub_pow (fn131 h') 1
  simp only [one_mul, one_pow, mul_one] at this
  rw [distOn, Real.sq_sqrt (intervalIntegral.integral_nonneg (zero_le_entropy _ _) fun _ _ => sq_nonneg _)]
  exact this
theorem innerOn_pow_le_innerOn (h : x.Tame I) (h' : x'.Tame I) :
    innerOn I x x' ^ 2 ≤ innerOn I x x * innerOn I x' x' := (fn131 h).integral_zero_sSup_mul (fn131 h')
set_option linter.unusedVariables false in
theorem innerOn_lift_eq_mul (h : x.Tame I) (h' : x'.Tame I) {ϱ : ℝ} (h8 : 0 ≤ ϱ) :
    innerOn I (x.lift ϱ I) x' = ϱ * innerOn I (F (ofCoords I)) x' + innerOn I x x' := by
  have top := ((fn131 (tame4 (I := I) le_rfl)).intervalIntegrable_eq_gt_sSup (fn131 h')).const_mul ϱ
  have pair := (fn131 h).intervalIntegrable_eq_gt_sSup (fn131 h')
  simp only [← heightFn_eq_sSup_field] at top pair
  rw [innerOn, innerOn, innerOn, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add top pair]
  refine NSAntiAntitoneLeft.integral_zero_entropy_ofCoords fun r hr => ?_
  rw [lift_heightFn_eq_add h ϱ hr, heightFn_eq ofCoords_eq_le_one hr, one_mul, add_mul]
set_option linter.unusedVariables false in
theorem innerOn_leSub_top_eq (h : x.Tame I) : innerOn I (leSubOne ⊤ I) x = -innerOn I (F (ofCoords I)) x := by
  rw [innerOn, innerOn, ← intervalIntegral.integral_neg]
  refine NSAntiAntitoneLeft.integral_zero_entropy_ofCoords fun r hr => ?_
  rw [heightFn_eq leSub_top_eq_le hr, heightFn_eq ofCoords_eq_le_one hr, neg_mul]

open Classical in
def norm (x : VarPath N) : ℝ := if h : x.IsTame then √(innerOn h.choose x x) else 0
theorem zero_le_norm (x : VarPath N) : 0 ≤ x.norm := by
  rw [norm]
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]
theorem Tame.norm_pow_eq_innerOn (h : x.Tame I) : x.norm ^ 2 = innerOn I x x := by
  have plus : x.IsTame := ⟨I, h⟩
  rw [norm, dite_eq_left plus, innerOn_eq_innerOn2 (tameAnd plus.choose_spec) (tameAnd h), Real.sq_sqrt]
  exact intervalIntegral.integral_nonneg (zero_le_entropy _ _) fun _ _ => mul_self_nonneg _
theorem trivObj_varPath_norm_eq : (trivObj : VarPath N).norm = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 ((trivObj_varPath_tame (I := ∅)).norm_pow_eq_innerOn.trans (innerOn_trivObj_eq_zero _))
theorem IsTame.norm_eq_zero_iff_eq_trivObj (h : x.IsTame) : x.norm = 0 ↔ x = trivObj := by
  obtain ⟨I, h⟩ := h
  exact ⟨fun h₀ => eq_trivObj2 h (by rw [← h.norm_pow_eq_innerOn, h₀, zero_pow two_ne_zero]),
    fun h₀ => h₀ ▸ trivObj_varPath_norm_eq⟩
theorem IsTame.rescaleBy_norm_eq_mul (h : x.IsTame) {ξ : ℝ} (hξ : 0 < ξ) : (x.rescaleBy ξ).norm = ξ * x.norm := by
  obtain ⟨I, h⟩ := h
  rw [← pow_left_inj₀ (zero_le_norm _) (mul_nonneg hξ.le (zero_le_norm _)) two_ne_zero, (h.rescaleBy hξ).norm_pow_eq_innerOn,
    innerOn_rescaleBy_field_eq x x hξ hξ, mul_pow, h.norm_pow_eq_innerOn, sq]
theorem IsTame.move_norm_eq_norm (h : x.IsTame) {g : Equiv.Perm (Sample N)} (hg : IsRenaming g) : (x.move g).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  obtain ⟨J, hg⟩ := hg
  have on : x.Tame (I ∪ J) := h.tame2 Finset.subset_union_left
  have eq_gt_eq_gt2 : Renaming g (I ∪ J) := hg.mono Finset.subset_union_right
  rw [← pow_left_inj₀ (zero_le_norm _) (zero_le_norm _) two_ne_zero, on.norm_pow_eq_innerOn,
    (on.move eq_gt_eq_gt2.ofCoords_move_eq_ofCoords_move.1 eq_gt_eq_gt2.ofCoords_move_eq_ofCoords_move.2).norm_pow_eq_innerOn, innerOn, innerOn, move_heightFn_eq_heightFn eq_gt_eq_gt2]
theorem add_norm_pow_eq (h : x.Tame I) (h' : x'.Tame I') (hd : Disjoint I I') :
    (x.add x').norm ^ 2 = x.norm ^ 2 + x'.norm ^ 2 := by
  rw [(h.add h' hd).norm_pow_eq_innerOn, h.norm_pow_eq_innerOn, h'.norm_pow_eq_innerOn, innerOn_union_add_eq h h' hd]
theorem Tame.distOn_rescaleBy_field_eq (h : x.Tame I) {ξ field47 : ℝ} (hξ : 0 < ξ) (h6 : 0 < field47) :
    distOn I (x.rescaleBy ξ) (x.rescaleBy field47) = |ξ - field47| * x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ distOn I _ _ from Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) (zero_le_norm _))
    two_ne_zero, distOn_pow_eq_innerOn (h.rescaleBy hξ) (h.rescaleBy h6), innerOn_rescaleBy_field_eq x x hξ hξ, innerOn_rescaleBy_field_eq x x h6 h6,
    innerOn_rescaleBy_field_eq x x hξ h6, mul_pow, sq_abs, h.norm_pow_eq_innerOn]
  ring
theorem Tame.distOn_trivObj_eq_norm (h : x.Tame I) : distOn I x trivObj = x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ distOn I _ _ from Real.sqrt_nonneg _) (zero_le_norm _) two_ne_zero,
    distOn_pow_eq_innerOn h trivObj_varPath_tame, innerOn_trivObj_eq_zero, innerOn_trivObj_eq_zero, h.norm_pow_eq_innerOn]
  ring

theorem aux_norm_pow_eq_sum_mem_norm {J : Type} (s : Finset J) (x : J → VarPath N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).Tame (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (aux16 s x).norm ^ 2 = ∑ j ∈ s, (x j).norm ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [aux_empty_eq_trivObj, trivObj_varPath_norm_eq, Finset.sum_empty, zero_pow two_ne_zero]
  | insert j s hj ih =>
    have sub : (s : Set J) ⊆ (insert j s : Finset J) := Finset.coe_subset.2 (Finset.subset_insert j s)
    have on : ∀ k ∈ s, (x k).Tame (A k) := fun k hk => h k (sub hk)
    have field101 : Disjoint (A j) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2 fun k hk =>
      hd (Finset.mem_insert_self j s) (sub hk) fun e => hj (e ▸ hk)
    rw [aux_insert_eq_add, add_norm_pow_eq (h j (Finset.mem_insert_self j s)) (aux_tame_biUnion s x A on (hd.subset sub)) field101,
      ih on (hd.subset sub), Finset.sum_insert hj]
end VarPath

open VarPath in
theorem FinImpFinset.pow_norm_eq_foldrAdd {m : ℕ} (c : FinImpFinset m) {x : Fin m → VarPath CoordIdx}
    (h : ∀ j, (x j).Tame (c.I j)) :
    (c.pow x).norm = (VarPath.foldrAddTrivObj (List.ofFn x)).norm := by
  have field16 : ∀ {j j'} (k : Fin (c.q j)) (k' : Fin (c.q j')), (⟨j, k⟩ : Σ j, Fin (c.q j)) ≠ ⟨j', k'⟩ →
      Disjoint (c.I' j k) (c.I' j' k') := fun _ _ ne => c.pairwiseFinEq ne
  have inner : ∀ j, ((Finset.univ : Finset (Fin (c.q j))) : Set _).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => field16 k k' fun e => ne (by simpa using e)
  have copy : ∀ j k, ((x j).move (c.g j k).1).Tame (c.I' j k) := fun j k => (h j).move (c.eq71 j k) (c.offPartMoveEqOffPart j k)
  have block : ∀ j, (aux16 Finset.univ fun k => (x j).move (c.g j k).1).Tame (Finset.univ.biUnion (c.I' j)) :=
    fun j => aux_tame_biUnion _ _ _ (fun k _ => copy j k) (inner j)
  have q_pos : ∀ j, (0 : ℝ) < c.q j := fun j => Nat.cast_pos.2 (c.pos j)
  have zeroLt : ∀ j, 0 < 1 / √(c.q j) := fun j => one_div_pos.2 (Real.sqrt_pos.2 (q_pos j))
  have hyperfilterDefTheoremImp : ((Finset.univ : Finset (Fin m)) : Set _).PairwiseDisjoint fun j => Finset.univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2
      fun k' _ => field16 k k' fun e => ne (congrArg Sigma.fst e)
  simp only [FinImpFinset.pow, foldrAdd_ofFn_eq_aux]
  rw [← pow_left_inj₀ (VarPath.zero_le_norm _) (VarPath.zero_le_norm _) two_ne_zero,
    aux_norm_pow_eq_sum_mem_norm _ _ _ (fun j _ => (block j).rescaleBy (zeroLt j)) hyperfilterDefTheoremImp,
    aux_norm_pow_eq_sum_mem_norm _ _ c.I (fun j _ => h j) fun j _ j' _ ne => c.field101 ne]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IsTame.rescaleBy_norm_eq_mul ⟨_, block j⟩ (zeroLt j), mul_pow, aux_norm_pow_eq_sum_mem_norm _ _ _ (fun k _ => copy j k) (inner j)]
  simp only [fun k => IsTame.move_norm_eq_norm ⟨_, h j⟩ (c.g j k).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt (q_pos j).le,
    one_pow, ← mul_assoc, one_div_mul_cancel (q_pos j).ne', one_mul]

open VarPath in
theorem FinsetImpPos.eqEq_norm_eq_norm (W : FinsetImpPos) {x : VarPath CoordIdx} (h : x.IsTame) : (W.eqEq17 x).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  have copy : ∀ c, (x.fn175 c).norm = x.norm := fun c => by
    obtain ⟨g, -, -, hg⟩ := eq_move_one c I
    rw [hg x h, IsTame.move_norm_eq_norm ⟨I, h⟩ g.2]
  have field16 : (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (CoordIdx.eqEq c) := fun c _ c' _ ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
      exact ne (CoordIdx.eq_and_eq6 e).1.symm
  rw [← pow_left_inj₀ (VarPath.zero_le_norm _) (VarPath.zero_le_norm _) two_ne_zero, FinsetImpPos.eqEq17,
    aux_norm_pow_eq_sum_mem_norm _ _ _ (fun c hc => (h.fn175 c).rescaleBy (W.pos c hc)) field16,
    Finset.sum_congr rfl fun c hc => by rw [IsTame.rescaleBy_norm_eq_mul ⟨_, h.fn175 c⟩ (W.pos c hc), copy, mul_pow],
    ← Finset.sum_mul, W.sq, one_mul]

end CoreLib
