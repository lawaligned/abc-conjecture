module

public import Arithmetic.CoreLib.Closed2VarPathImp.IntegrableEqGtEqGtOfIntegrableEqImports
public import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal Pointwise
noncomputable section
namespace CoreLib.NSPred3
open MetricCone VarPath
set_option warn.classDefReducibility false

variable {N : Type} [Alphabet N] [DecidableEq N] {I : Finset N} {x y w : VarPath N}

omit [DecidableEq N] in
theorem eq440 (h : x.Tame I) {t : ℝ} (ht : 0 < t) : x.fn70 I t = x t := sup_eq_left.2 (h.pos t ht)

omit [DecidableEq N] in
theorem eq_ofCoords2 (hx : x.PosPath) {t : ℝ} (ht : t ≤ 0) : x.fn70 I t = ofCoords I := by
  rw [VarPath.fn70, hx.2 t ht, bot_sup_eq]

theorem ofCoords_offPart_eq_bot (I : Finset N) : ofCoords I ⊓ offPart I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n =>
    if hn : n ∈ I then NeZeroImp.ofCoords_iff_mem_eq.1 e.1 n hn else NeZeroImp.offPart_iff_not_mem_eq.1 e.2 n hn

def zero3 (φ : ℝ → VarT N) : VarPath N := fun t => if t ≤ 0 then ⊥ else φ t

omit [DecidableEq N] in
theorem zero_eq3 (φ : ℝ → VarT N) {t : ℝ} (ht : 0 < t) : zero3 φ t = φ t := ite_eq_right ht.not_ge

theorem zero_posPath_and_zero {φ : ℝ → VarT N} (mono : Monotone φ) (fin : (Set.range φ).Finite)
    (left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, φ s = φ t) (high : ∃ t, φ t = ⊤)
    (pos : ∀ t, 0 < t → (φ t).Supported I) : (zero3 φ).PosPath ∧ (zero3 φ).Tame I := by
  have neg : ∀ t ≤ 0, zero3 φ t = ⊥ := fun t ht => ite_eq_left ht
  suffices h : (zero3 φ).Tame I from ⟨⟨⟨I, h⟩, neg⟩, h⟩
  refine ⟨fun s t hst => ?_, (fin.insert ⊥).subset ?_, fun t => ?_, ⟨0, neg 0 le_rfl⟩, ?_,
    fun t ht => by rw [zero_eq3 φ ht]; exact pos t ht, fun t ht => ?_⟩
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]; exact bot_le
    · rw [zero_eq3 φ hs, zero_eq3 φ (hs.trans_le hst)]; exact mono hst
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact Or.inl (neg t ht)
    · exact Or.inr ⟨t, (zero_eq3 φ ht).symm⟩
  · rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [neg t ht, neg s (hs.2.trans ht)]⟩
    · obtain ⟨ε, hε, h⟩ := left t
      refine ⟨min ε t, lt_min hε ht, fun s hs => ?_⟩
      have h₁ := min_le_left ε t
      have h₂ := min_le_right ε t
      rw [zero_eq3 φ ht, zero_eq3 φ (by linarith [hs.1]), h s ⟨by linarith [hs.1], hs.2⟩]
  · obtain ⟨t, ht⟩ := high
    refine ⟨max t 1, ?_⟩
    rw [zero_eq3 φ (lt_max_of_lt_right one_pos)]
    exact top_le_iff.1 (ht.ge.trans (mono (le_max_left _ _)))
  · rw [VarPath.fn70, neg t ht, bot_sup_eq, ofCoords_offPart_eq_bot]

def fn216 (I : Finset N) (x : VarPath N) (r : ℝ) : Set ℝ := {t | 0 < t ∧ r ≤ entropy I (x t)}

theorem le102 (h : Monotone x) {T : ℝ} (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ fn216 I x r) : t ≤ T := by
  by_contra hlt
  have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h (not_le.1 hlt).le))
  have h₂ := ht.2
  rw [this, entropy_top_varT_eq_zero] at h₂
  exact absurd hr h₂.not_gt

theorem bddAbove2 (h : x.Tame I) {r : ℝ} (hr : 0 < r) : BddAbove (fn216 I x r) :=
  let ⟨T, hT⟩ := h.high
  ⟨T, fun _ ht => le102 h.mono hT hr ht⟩

theorem zero_le_sSup (r : ℝ) : 0 ≤ sSup (fn216 I x r) := Real.sSup_nonneg fun _ ht => ht.1.le

theorem aux198 (hx : x.PosPath) (h : x.Tame I) {r : ℝ} (hr : 0 < r) : x.heightFn I r = sSup (fn216 I x r) := by
  rw [VarPath.heightFn]
  rcases le_or_gt r (entropy I (ofCoords I)) with hle | hgt
  · have h6 : {t | r ≤ entropy I (x.fn70 I t)} = Set.Iic 0 ∪ fn216 I x r := by
      ext t
      rcases le_or_gt t 0 with ht | ht
      · simp [eq_ofCoords2 hx ht, hle, ht]
      · simp [eq440 h ht, fn216, ht]
    rw [h6]
    rcases (fn216 I x r).eq_empty_or_nonempty with he | x2
    · simp [he]
    · rw [csSup_union bddAbove_Iic Set.nonempty_Iic (bddAbove2 h hr) x2, csSup_Iic]
      exact max_eq_right (zero_le_sSup r)
  · congr 1
    ext t
    have h₁ : entropy I (x.fn70 I t) < r := (entropy_le_entropy I le_sup_right).trans_lt hgt
    refine iff_of_false h₁.not_ge fun ht => ?_
    rw [eq440 h ht.1] at h₁
    exact h₁.not_ge ht.2

theorem rescaleBy_heightFn_eq_mul_heightFn (x : VarPath N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    (x.rescaleBy ξ).heightFn I r = ξ * x.heightFn I r := by
  rw [VarPath.heightFn, VarPath.heightFn, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem eq444 (m : FinSystemZeroMass N) (hw : w.PosPath) (hx : x.PosPath) (hy : y.PosPath) (t3 : TameAndTame I w x)
    (oneEqAnd : TameAndTame I w y) (filterEqAdd : TameAndTame I x y)
    (h : ∀ r, 0 < r → w.heightFn I r = x.heightFn I r + y.heightFn I r) : m.F w = m.F x ⊞₂ m.F y := by
  obtain ⟨-, one, two⟩ := FinsetVarPathImp.inner__eq_innerOn_and m.mass plusImp_posPath_varPath_imp m.normal
  have key : ∀ {x y : VarPath N}, x.PosPath → y.PosPath → TameAndTame I w x → TameAndTame I x y →
      (∀ r, 0 < r → w.heightFn I r = x.heightFn I r + y.heightFn I r) →
      dist (m.F w) ((2 : ℝ≥0) • m.F x) = dist (m.F x) (m.F y) := by
    intro x y hx hy t3 filterEqAdd h
    have two_pos : (0 : ℝ) < (2 : ℝ≥0) := by norm_num
    have mul_le_add5 := (t3.rescaleBy one_pos two_pos).1
    rw [VarPath.rescaleBy_one_eq] at mul_le_add5
    rw [← (one x hx).2.2.2 2 two_ne_zero, (two I _ _ hw (plusImp_posPath_varPath_imp.scale hx two_pos) mul_le_add5).2.1,
      (two I _ _ hx hy filterEqAdd).2.1, distOn, distOn]
    congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le (zero_le_entropy _ _)] at hr
    rw [rescaleBy_heightFn_eq_mul_heightFn x two_pos, h r hr.1]
    push_cast
    ring
  refine MetricCone.eq267 (key hx hy t3 filterEqAdd h) ?_
  rw [key hy hx oneEqAnd filterEqAdd.symm fun r hr => by rw [h r hr, add_comm], dist_comm]

omit [DecidableEq N] in
theorem tameAnd2 (hw : Monotone w) (hx : x.PosPath) (hy : y.PosPath) (t3 : x.Tame I) (t4 : y.Tame I)
    (powAddMul : ∀ t, 0 < t → ∃ s, x t = w s) (h6 : ∀ t, 0 < t → ∃ s, y t = w s) : TameAndTame I x y := by
  refine ⟨t3, t4, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [eq_ofCoords2 hx hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [eq_ofCoords2 hy ht]; exact Or.inr le_sup_right
  obtain ⟨s', hs'⟩ := powAddMul s hs
  obtain ⟨t', ht'⟩ := h6 t ht
  rw [eq440 t3 hs, eq440 t4 ht, hs', ht']
  exact (le_total s' t').imp (fun h => hw h) fun h => hw h

def Pred41 (a : ℝ) (x : VarPath N) : VarPath N := zero3 fun t => x (t + a)

theorem pred_posPath_and_pred (h : x.Tame I) {a : ℝ} (ha : 0 ≤ a) : (Pred41 a x).PosPath ∧ (Pred41 a x).Tame I := by
  refine zero_posPath_and_zero (fun s t hst => h.mono (by linarith)) (h.finite.subset ?_) (fun t => ?_) ?_
    fun t ht => h.pos _ (by linarith)
  · rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
  · obtain ⟨ε, hε, e⟩ := h.left (t + a)
    exact ⟨ε, hε, fun s hs => e _ ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨t - a, by simpa using ht⟩

omit [DecidableEq N] in
theorem rescaleBy_eq_le_top (Y : VarT N) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (VarPath.F Y).rescaleBy a t = if t ≤ a then Y else ⊤ := by
  simp only [VarPath.rescaleBy, VarPath.F, (div_pos ht ha).not_ge, ite_false, div_le_one ha]

theorem sSup_eq_sSup_rescaleBy (h : x.Tame I) {a : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → x t = x a)
    {r : ℝ} (hr : 0 < r) :
    sSup (fn216 I x r) = sSup (fn216 I ((VarPath.F (x a)).rescaleBy a) r) + sSup (fn216 I (Pred41 a x) r) := by
  have h6 : ∀ t, t ∈ fn216 I (Pred41 a x) r ↔ 0 < t ∧ r ≤ entropy I (x (t + a)) := fun t =>
    and_congr_right fun ht => by rw [Pred41, zero_eq3 _ ht]
  have h8 : ∀ t, t ∈ fn216 I ((VarPath.F (x a)).rescaleBy a) r ↔ (0 < t ∧ t ≤ a) ∧ r ≤ entropy I (x a) := by
    intro t
    rw [and_assoc]
    refine and_congr_right fun ht => ?_
    rw [rescaleBy_eq_le_top _ ha ht]
    split_ifs with h9
    · simp [h9]
    · simp [h9, entropy_top_varT_eq_zero, hr]
  rcases le_or_gt r (entropy I (x a)) with hle | hgt
  · have head : fn216 I ((VarPath.F (x a)).rescaleBy a) r = Set.Ioc 0 a := by
      ext t; simp [h8, hle]
    have ha' : a ∈ fn216 I x r := ⟨ha, hle⟩
    rw [head, csSup_Ioc ha]
    refine le_antisymm (csSup_le ⟨a, ha'⟩ fun t ht => ?_) ?_
    · rcases le_or_gt t a with h9 | h9
      · linarith [zero_le_sSup (I := I) (x := Pred41 a x) r]
      · have : t - a ∈ fn216 I (Pred41 a x) r := (h6 _).2 ⟨by linarith, by simpa using ht.2⟩
        linarith [le_csSup (bddAbove2 (pred_posPath_and_pred h ha.le).2 hr) this]
    · have bdd := bddAbove2 h hr
      refine add_le_of_le_sub_left (Real.sSup_le (fun t ht => ?_) (sub_nonneg.2 (le_csSup bdd ha')))
      rw [h6] at ht
      exact le_sub_iff_add_le.2 (le_csSup bdd ⟨by linarith [ht.1], ht.2⟩)
  · have small : ∀ t, 0 < t → entropy I (x t) < r := fun t ht => by
      rcases le_or_gt t a with h9 | h9
      · rwa [first t ht h9]
      · exact (entropy_le_entropy I (h.mono h9.le)).trans_lt hgt
    have e₁ : fn216 I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => (small t ht.1).not_ge ht.2
    have e₂ : fn216 I ((VarPath.F (x a)).rescaleBy a) r = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => hgt.not_ge ((h8 t).1 ht).2
    have e₃ : fn216 I (Pred41 a x) r = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
      (small (t + a) (by linarith [ht.1])).not_ge ((h6 t).1 ht).2
    simp [e₁, e₂, e₃]

theorem eq_smul_pred (m : FinSystemZeroMass N) (hx : x.PosPath) (h : x.Tame I) {a : ℝ≥0} (ha : 0 < a)
    (first : ∀ t : ℝ, 0 < t → t ≤ a → x t = x a) :
    m.F x = (a • m.F (VarPath.F (x a))) ⊞₂ m.F (Pred41 a x) := by
  have ha' : (0 : ℝ) < a := ha
  have hY := h.pos a ha'
  have head : ((VarPath.F (x a)).rescaleBy a).PosPath := plusImp_posPath_varPath_imp.scale (posPath hY) ha'
  have x2 := (tame4 hY).rescaleBy ha'
  obtain ⟨tail, x3⟩ := pred_posPath_and_pred h ha'.le
  have v₀ : ∀ t, 0 < t → ∃ s, x t = x s := fun t _ => ⟨t, rfl⟩
  have v₁ : ∀ t, 0 < t → ∃ s, (VarPath.F (x a)).rescaleBy a t = x s := fun t ht => by
    rw [rescaleBy_eq_le_top _ ha' ht]
    split_ifs
    exacts [⟨a, rfl⟩, h.high.imp fun _ e => e.symm]
  have v₂ : ∀ t, 0 < t → ∃ s, Pred41 a x t = x s := fun t ht => ⟨t + a, zero_eq3 _ ht⟩
  rw [← ((FinsetVarPathImp.inner__eq_innerOn_and m.mass plusImp_posPath_varPath_imp m.normal).2.1 _ (posPath hY)).2.2.2 a ha.ne']
  refine eq444 m hx head tail (tameAnd2 h.mono hx head h x2 v₀ v₁)
    (tameAnd2 h.mono hx tail h x3 v₀ v₂)
    (tameAnd2 h.mono head tail x2 x3 v₁ v₂) fun r hr => ?_
  rw [aux198 hx h hr, aux198 head x2 hr, aux198 tail x3 hr, sSup_eq_sSup_rescaleBy h ha' first hr]

end CoreLib.NSPred3
