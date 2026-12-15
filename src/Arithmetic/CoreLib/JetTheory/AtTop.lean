module
public import Arithmetic.CoreLib.JetTheory.ActSysActionStruct
import Arithmetic.CoreLib.JetTheory.EqBoxEqGt

@[expose] public section
open Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace CoreLib.JetTheory
open ModP
variable {p m : ℕ}

def low (p m d : ℕ) : Struct50 p m := Finsupp.supported _ _ (Set.Iio d)

def ExistsAbsEqZero (a : VecPow p m) : Prop := ∃ g : fn85 p m, ModP.absEqGt g 0 = a

variable [Fact p.Prime] {A A' N N' C C' : Struct50 p m} {g g' : fn85 p m} {d : ℕ} {j : Fin d → ℕ}

theorem iff_finite : N.FG ↔ Finite N := by
  rw [← Module.Finite.iff_fg]
  exact ⟨fun _ => Module.finite_of_finite (ZMod (p ^ (m + 1))), fun _ => Module.Finite.of_finite⟩

theorem iff_exists_le_low : N.FG ↔ ∃ d, N ≤ low p m d := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨d, le⟩ => ?_⟩
  · refine ⟨s.sup (fun a => a.support.sup id) + 1, hs ▸ Submodule.span_le.2 fun a ha l hl => ?_⟩
    exact Nat.lt_succ_of_le ((Finset.le_sup (f := id) hl).trans (Finset.le_sup (f := fun a => a.support.sup id) ha))
  · have : Finite (low p m d) := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp (Set.Iio d)).symm.toEquiv
    exact iff_finite.2 (Finite.of_injective _ (Submodule.inclusion_injective le))

theorem AtTopBasisVecMem.not2 (h : AtTopBasisVecMem N) : ¬ N.FG := fun fg => by
  obtain ⟨d, le⟩ := iff_exists_le_low.1 fg
  obtain ⟨l, mem, le24⟩ := (Eventually.and h (eventually_ge_atTop d)).exists
  have : l ∈ (basisVec l : VecPow p m).support := by simpa using NSAddOrderOf.one_ne_zero'
  exact absurd (le mem this) (not_lt.2 le24)

theorem AtTopBasisVecMem.mono (h : AtTopBasisVecMem N) (le : N ≤ N') : AtTopBasisVecMem N' := Eventually.mono h fun _ hl => le hl
theorem AtTopBasisVecMem.aux41 (h : AtTopBasisVecMem N) (h' : AtTopBasisVecMem N') : AtTopBasisVecMem (N ⊓ N') := h.and h'
theorem atTop_top_struct : AtTopBasisVecMem (⊤ : Struct50 p m) := .of_forall fun _ => trivial
theorem atTop_field (g : fn85 p m) (d : ℕ) : AtTopBasisVecMem (field35 g d) := by
  filter_upwards [g.2, eventually_ge_atTop d] with l fixed le24
  exact Submodule.subset_span ⟨l, le24, fixed⟩

theorem atTop4 (g : fn85 p m) (l : ℕ) : AtTopBasisVecMem (hyp g l) := by
  filter_upwards [g.2, eventually_ne_atTop l] with k fixed ne
  exact Submodule.subset_span ⟨k, ne, fixed⟩

theorem addMul4 (a : VecPow p m) (i : ℕ) : (addMul a i).FG := Submodule.fg_span_singleton _
theorem aux318 (g : fn85 p m) (j : Fin d → ℕ) : (fn264 g j).FG := Submodule.fg_iSup _ fun _ => addMul4 _ _
theorem low2 (d : ℕ) : (low p m d).FG := iff_exists_le_low.2 ⟨d, le_rfl⟩
theorem aux372 (h : N'.FG) (le : N ≤ N') : N.FG := by
  obtain ⟨d, le'⟩ := iff_exists_le_low.1 h
  exact iff_exists_le_low.2 ⟨d, le.trans le'⟩

theorem OrAtTopDef.aux20 (h : OrAtTopDef N) (h' : OrAtTopDef N') : OrAtTopDef (N ⊔ N') := by
  rcases h with h | h
  · exact h'.imp h.sup fun h' => h'.mono le_sup_right
  · exact .inr (h.mono le_sup_left)

theorem OrAtTopDef.aux41 (h : OrAtTopDef N) (h' : OrAtTopDef N') : OrAtTopDef (N ⊓ N') := by
  rcases h with h | h
  · exact .inl (aux372 h inf_le_left)
  · exact h'.imp (fun h' => aux372 h' inf_le_right) h.aux41

theorem Struct42.orAt (h : Struct42 g N) : OrAtTopDef N := by
  obtain ⟨d, j, -, rfl | rfl⟩ := h
  · exact .inl (aux318 g j)
  · exact .inr ((atTop_field g d).mono le_sup_right)

theorem AndLeOr.orAt {l : ℕ} (h : AndLeOr g l N) : OrAtTopDef N := h.imp And.left And.left
private theorem low_eq_one_fin_eq_gt_add (d : ℕ) : low p m d = fn264 1 fun _ : Fin d => m + 1 := by
  rw [NSAddOrderOf.fin_eq_gt_add_one_eq_span, low, Finsupp.supported_eq_span_single]
  rfl

private theorem isCompl_fin_eq_gt (g : fn85 p m) (d : ℕ) : IsCompl (fn264 g fun _ : Fin d => m + 1) (field35 g d) := by
  simpa only [NSAddOrderOf.fin_eq_gt_add_one_eq_span, field35, Set.compl_Iio] using NSAddOrderOf.isCompl_span_absEq_struct g (Set.Iio d)

private theorem isCompl_low_field_one (d : ℕ) : IsCompl (low p m d) (field35 1 d) := low_eq_one_fin_eq_gt_add (p := p) (m := m) d ▸ isCompl_fin_eq_gt 1 d

theorem eq_low_field_one (h : ∀ l, d ≤ l → basisVec l ∈ C) : C = C ⊓ low p m d ⊔ field35 1 d := by
  have le : field35 1 d ≤ C := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)
  rw [inf_sup_assoc_of_le _ le, (isCompl_low_field_one d).sup_eq_top, inf_top_eq]

theorem isCompl_low_field_one2 (d : ℕ) : IsCompl (low p m d) (field35 1 d) :=
  isCompl_low_field_one d

theorem isCompl_span_absEq (g : fn85 p m) (l : ℕ) : IsCompl (.span _ {ModP.absEqGt g l}) (hyp g l) := by
  simpa only [hyp, Set.image_singleton] using NSAddOrderOf.isCompl_span_absEq_struct g {l}

theorem isCompl_fin_eq_gt_add_one_field (g : fn85 p m) (d : ℕ) : IsCompl (fn264 g fun _ : Fin d => m + 1) (field35 g d) :=
  isCompl_fin_eq_gt g d

theorem eqEq_one_eq (N : Struct50 p m) : eqEq9 1 N = N :=
  Submodule.map_id N

theorem eqEq_mul_eq_eqEq (g g' : fn85 p m) (N : Struct50 p m) : eqEq9 (g * g') N = eqEq9 g (eqEq9 g' N) :=
  Submodule.map_comp _ _ N

theorem eqEq_eq_eqEq4 : eqEq9 g (N ⊔ N') = eqEq9 g N ⊔ eqEq9 g N' := Submodule.map_sup _ _ _
theorem eqEq_eq_eqEq3 : eqEq9 g (N ⊓ N') = eqEq9 g N ⊓ eqEq9 g N' := Submodule.map_inf _ g.1.injective
theorem eqEq_bot_struct_eq : eqEq9 g (⊥ : Struct50 p m) = ⊥ := Submodule.map_bot _

theorem eqEq_span_eq_span (s : Set (VecPow p m)) : eqEq9 g (.span _ s) = .span _ (g.1 '' s) :=
  Submodule.map_span _ s

theorem eqEq_addMul_eq_addMul (a : VecPow p m) (i : ℕ) : eqEq9 g (addMul a i) = addMul (g.1 a) i := by
  rw [addMul, eqEq_span_eq_span, Set.image_singleton, map_smul, addMul]

theorem eqEq_eq_mul2 : eqEq9 g (fn264 g' j) = fn264 (g * g') j := by
  rw [fn264, eqEq9, Submodule.map_iSup]
  exact iSup_congr fun l => eqEq_addMul_eq_addMul _ _

theorem eqEq_eq_mul (l : ℕ) : eqEq9 g (hyp g' l) = hyp (g * g') l := by
  rw [hyp, eqEq_span_eq_span, ← Set.image_comp]
  rfl

theorem eqEq_iff : (eqEq9 g N).FG ↔ N.FG := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  rw [← eqEq_one_eq N, ← inv_mul_cancel g, eqEq_mul_eq_eqEq]
  exact h.map _

theorem atTop_eqEq_iff_atTop : AtTopBasisVecMem (eqEq9 g N) ↔ AtTopBasisVecMem N := by
  refine eventually_congr (Eventually.mono g.2 fun l fixed => ⟨?_, fun h => ⟨_, h, fixed⟩⟩)
  rintro ⟨a, ha, e⟩
  obtain rfl : a = basisVec l := g.1.injective (e.trans fixed.symm)
  exact ha

theorem OrAtTopDef.eqEq9 (h : OrAtTopDef N) (g : fn85 p m) : OrAtTopDef (eqEq9 g N) := h.imp eqEq_iff.2 atTop_eqEq_iff_atTop.2

theorem AndLeOr.eqEq9 {l : ℕ} (h : AndLeOr g' l N) (g : fn85 p m) : AndLeOr (g * g') l (eqEq9 g N) := by
  refine h.imp (fun h => ⟨eqEq_iff.2 h.1, ?_⟩) fun h => ⟨atTop_eqEq_iff_atTop.2 h.1, _, h.2, rfl⟩
  rw [← eqEq_eq_mul]
  exact Submodule.map_mono h.2

private theorem eqEq_low_le_low (h : carrierEqAbsAtTopSingle.Within g d) : eqEq9 g (low p m d) ≤ low p m d := by
  conv_lhs => rw [low, Finsupp.supported_eq_span_single, eqEq_span_eq_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩ k hk
  exact Finset.mem_range.1 (h.2 l hl hk)

theorem eqEq_low_eq_low (g : fn85 p m) : ∀ᶠ d in atTop,
    eqEq9 g (low p m d) = low p m d ∧ field35 g d = field35 1 d ∧ (fn264 g fun _ : Fin d => m + 1) = low p m d := by
  filter_upwards [carrierEqAbsAtTopSingle.within g, carrierEqAbsAtTopSingle.within g⁻¹] with d h h'
  have pred5 : eqEq9 g (low p m d) = low p m d := by
    refine le_antisymm (eqEq_low_le_low h) ?_
    conv_lhs => rw [← eqEq_one_eq (low p m d), ← mul_inv_cancel g, eqEq_mul_eq_eqEq]
    exact Submodule.map_mono (eqEq_low_le_low h')
  refine ⟨pred5, congrArg (Submodule.span _) (Set.image_congr h.1), ?_⟩
  rw [← pred5, low_eq_one_fin_eq_gt_add, eqEq_eq_mul2, mul_one]

theorem addMul_add_one_eq (a : VecPow p m) : addMul a (m + 1) = .span _ {a} := by simp [addMul]
theorem addMul_zero_eq_bot (a : VecPow p m) : addMul a 0 = ⊥ := by
  rw [addMul, NSAddOrderOf.pow_eq_zero (Nat.sub_zero _).ge, zero_smul, Submodule.span_zero_singleton]

theorem addMul_le_addMul (a : VecPow p m) {i i' : ℕ} (h : i ≤ i') : addMul a i ≤ addMul a i' := by
  obtain ⟨c, hc⟩ := pow_dvd_pow (p : ZMod (p ^ (m + 1))) (Nat.sub_le_sub_left h (m + 1))
  rw [addMul, Submodule.span_singleton_le_iff_mem, hc, mul_comm, mul_smul]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

private theorem mapRange_absEq_ne_zero2 (g : fn85 p m) (l : ℕ) : mapRangePDigitZero (ModP.absEqGt g l) ≠ 0 := fun zero => by
  have abcNull : (p : ZMod (p ^ (m + 1))) ^ m • ModP.absEqGt g l = 0 := Finsupp.ext fun k => by
    obtain ⟨c, hc⟩ := NSAddOrderOf.pDigit_zero_eq_zero.1 (DFunLike.congr_fun zero k)
    rw [Finsupp.smul_apply, hc, smul_eq_mul, ← mul_assoc, ← pow_succ, NSAddOrderOf.pow_eq_zero le_rfl, zero_mul]
    rfl
  rw [← map_smul, map_eq_zero_iff _ g.1.injective, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero] at abcNull
  exact NSAddOrderOf.zMod_pow_add_one le_rfl abcNull

theorem existsAbs_iff_mapRange_ne {a : VecPow p m} : ExistsAbsEqZero a ↔ mapRangePDigitZero a ≠ 0 := by
  refine ⟨fun ⟨g, e⟩ => e ▸ mapRange_absEq_ne_zero2 g 0, fun h => ?_⟩
  obtain ⟨g, hg⟩ := eq339 (fun _ : Fin 1 => a) (linearIndependent_unique_iff.2 h) Fin.valEmbedding
  exact ⟨g, hg 0⟩

theorem existsAbs_absEq (g : fn85 p m) (l : ℕ) : ExistsAbsEqZero (ModP.absEqGt g l) :=
  existsAbs_iff_mapRange_ne.2 (mapRange_absEq_ne_zero2 g l)

set_option linter.unusedVariables false in
theorem one_symm_eq_zero (hj : ∀ l, j l ≤ m + 1) {a : VecPow p m} : a ∈ fn264 g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) ∣ g.1.symm a l) ∧ ∀ l, d ≤ l → g.1.symm a l = 0 := by
  rw [NSAddOrderOf.eq_box_eq_gt, NSAddOrderOf.mem_box_iff]
  refine ⟨fun h => ⟨fun l => ?_, fun l hl => ?_⟩, fun h l => ?_⟩
  · simpa only [dite_eq_left l.2] using h l
  · simpa only [dite_eq_right (not_lt.2 hl), NSAddOrderOf.zMod_pow_add_one3] using h l
  · by_cases hl : l < d
    · simpa only [dite_eq_left hl] using h.1 ⟨l, hl⟩
    · simpa only [dite_eq_right hl, NSAddOrderOf.zMod_pow_add_one3] using h.2 l (not_lt.1 hl)

theorem zMod_pow_add_one_of_addMul_le (hj : ∀ l, j l ≤ m + 1) {a : VecPow p m} {i : ℕ} (hi : i ≤ m + 1) : addMul a i ≤ fn264 g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (i - j l) ∣ g.1.symm a l) ∧
      ∀ l, d ≤ l → (p : ZMod (p ^ (m + 1))) ^ i ∣ g.1.symm a l := by
  rw [addMul, Submodule.span_singleton_le_iff_mem, one_symm_eq_zero hj]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun l => ?_) (forall₂_congr fun l _ => ?_)
  · have := hj l
    rw [NSAddOrderOf.zMod_pow_add_one_pow_dvd_zMod (Nat.sub_le _ _), show m + 1 - j l - (m + 1 - i) = i - j l by omega]
  · rw [← NSAddOrderOf.zMod_pow_add_one3, NSAddOrderOf.zMod_pow_add_one_pow_dvd_zMod le_rfl, Nat.sub_sub_self hi]

theorem eq_fin_eq_gt_lt_zero {d' : ℕ} (h : d ≤ d') :
    fn264 g j = fn264 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  rw [NSAddOrderOf.eq_box_eq_gt, NSAddOrderOf.eq_box_eq_gt]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d
  · simp [hl, hl.trans_le h]
  · simp [hl]

theorem field_eq_fin_eq {d' : ℕ} (h : d ≤ d') : fn264 g j ⊔ field35 g d =
    (fn264 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else m + 1) ⊔ field35 g d' := by
  rw [NSAddOrderOf.eq_box_eq_gt, NSAddOrderOf.eq_box_eq_gt, NSAddOrderOf.field_eq_box_eq, NSAddOrderOf.field_eq_box_eq, NSAddOrderOf.box_eq_box_eq_gt_min, NSAddOrderOf.box_eq_box_eq_gt_min]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d
  · simp [hl, hl.trans_le h]
  · by_cases hl' : l < d' <;> simp [hl, hl']

theorem field_fin_eq_gt (hj : ∀ l, j l ≤ m + 1) :
    (fn264 g j ⊔ field35 g d) ⊓ (fn264 g fun _ : Fin d => m + 1) = fn264 g j := by
  have le : fn264 g j ≤ fn264 g fun _ : Fin d => m + 1 := iSup_mono fun l => addMul_le_addMul _ (hj l)
  rw [sup_inf_assoc_of_le _ le, (isCompl_fin_eq_gt g d).symm.inf_eq_bot, sup_bot_eq]

private theorem eq_fin_eq_gt (j : Fin (d + 1) → ℕ) :
    fn264 g j = (fn264 g fun l : Fin d => j l.castSucc) ⊔ addMul (ModP.absEqGt g d) (j (Fin.last d)) := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (iSup_le fun l => ?_) ?_)
  · induction l using Fin.lastCases with
    | last => exact le_sup_right
    | cast l => exact le_sup_of_le_left (le_iSup (fun l : Fin d => addMul (ModP.absEqGt g l) (j l.castSucc)) l)
  · exact le_iSup (fun l : Fin (d + 1) => addMul (ModP.absEqGt g l) (j l)) l.castSucc
  · exact le_iSup (fun l : Fin (d + 1) => addMul (ModP.absEqGt g l) (j l)) (Fin.last d)

private theorem eq_addMul_absEq_zero (i i' : ℕ) : fn264 g ![i, i'] = addMul (ModP.absEqGt g 0) i ⊔ addMul (ModP.absEqGt g 1) i' := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl))
  induction l using Fin.cases with
  | zero => exact le_sup_left
  | succ l => exact Subsingleton.elim 0 l ▸ le_sup_right

theorem absEq_zero_eq_absEq (g : fn85 p m) (s) : ∃ g' : fn85 p m, ModP.absEqGt g' 0 = ModP.absEqGt g 0 + s • ModP.absEqGt g 1 ∧
    (∀ l, l ≠ 0 → ModP.absEqGt g' l = ModP.absEqGt g l) ∧ spanAbsEqZero g s = fn264 g' ![m + 1, m] := by
  obtain ⟨t, zero, off⟩ := NSAddOrderOf.eq421 (p := p) (m := m) s
  have zero' : ModP.absEqGt (g * t) 0 = ModP.absEqGt g 0 + s • ModP.absEqGt g 1 := by
    rw [← map_smul, ← map_add, ← zero]
    rfl
  have h6 : ∀ l, l ≠ 0 → ModP.absEqGt (g * t) l = ModP.absEqGt g l := fun l hl => congrArg g.1 (off l hl)
  refine ⟨g * t, zero', h6, ?_⟩
  rw [eq_addMul_absEq_zero, addMul_add_one_eq, zero', h6 1 one_ne_zero, addMul, Nat.add_sub_cancel_left, pow_one, spanAbsEqZero, Submodule.span_insert]

theorem span_absEq_zero_absEq (g : fn85 p m) : (.span _ {ModP.absEqGt g 0, ModP.absEqGt g 1} : Struct50 p m) = fn264 g ![m + 1, m + 1] := by
  rw [eq_addMul_absEq_zero, addMul_add_one_eq, addMul_add_one_eq, Submodule.span_insert]

theorem relIndex_toAddSubgroup_ne_zero (h : A.FG ∨ AtTopBasisVecMem N) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  have fin : ∀ A : Struct50 p m, A.FG → N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := fun A hA =>
    have : Finite A.toAddSubgroup := iff_finite.1 hA
    AddSubgroup.index_ne_zero_of_finite
  rcases h with h | h
  · exact fin A h
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    have le : field35 1 d ≤ N := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hd l hl)
    have top : low p m d ⊔ N = ⊤ := top_unique ((isCompl_low_field_one d).sup_eq_top.ge.trans (sup_le_sup_left le _))
    refine fun zero => fin _ (low2 d) ?_
    rw [← AddSubgroup.relIndex_sup_right, ← Submodule.sup_toAddSubgroup, top]
    exact AddSubgroup.relIndex_eq_zero_of_le_right le_top zero

theorem logbRel_eq_zero (h : A ≤ N) : logbRelIndexToAddSubgroup A N = 0 := by
  rw [logbRelIndexToAddSubgroup, AddSubgroup.relIndex_eq_one.2 h, Nat.cast_one, Real.logb_one]

theorem logbRel_eq_logbRel2 (A N : Struct50 p m) : logbRelIndexToAddSubgroup A (A ⊓ N) = logbRelIndexToAddSubgroup A N := by
  rw [logbRelIndexToAddSubgroup, logbRelIndexToAddSubgroup, ← AddSubgroup.inf_relIndex_left A.toAddSubgroup N.toAddSubgroup]
  rfl

theorem logbRel_eq_logbRel (A N : Struct50 p m) : logbRelIndexToAddSubgroup (A ⊔ N) N = logbRelIndexToAddSubgroup A N := by
  rw [logbRelIndexToAddSubgroup, logbRelIndexToAddSubgroup, Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_right]

theorem logbRel_eq_logbRel_add {N'' : Struct50 p m} (h₁ : N'' ≤ N') (h₂ : N' ≤ N) (h : N.FG ∨ AtTopBasisVecMem N'') :
    logbRelIndexToAddSubgroup N N'' = logbRelIndexToAddSubgroup N N' + logbRelIndexToAddSubgroup N' N'' := by
  have mul := AddSubgroup.relIndex_mul_relIndex N''.toAddSubgroup N'.toAddSubgroup N.toAddSubgroup h₁ h₂
  have ne := relIndex_toAddSubgroup_ne_zero h
  rw [← mul, mul_ne_zero_iff] at ne
  rw [logbRelIndexToAddSubgroup, ← mul, Nat.cast_mul, Real.logb_mul (Nat.cast_ne_zero.2 ne.1) (Nat.cast_ne_zero.2 ne.2), add_comm]
  rfl

theorem logbRel_bot_add_logbRel (h : N.FG) (h' : N'.FG) : logbRelIndexToAddSubgroup (N ⊔ N') ⊥ + logbRelIndexToAddSubgroup (N ⊓ N') ⊥ = logbRelIndexToAddSubgroup N ⊥ + logbRelIndexToAddSubgroup N' ⊥ := by
  rw [logbRel_eq_logbRel_add bot_le le_sup_right (.inl (h.sup h')), logbRel_eq_logbRel_add (N := N) bot_le inf_le_left (.inl h), logbRel_eq_logbRel,
    logbRel_eq_logbRel2]
  ring

private theorem logbRel_addMul_absEq_bot (g : fn85 p m) (l : ℕ) {i : ℕ} (hi : i ≤ m + 1) : logbRelIndexToAddSubgroup (addMul (ModP.absEqGt g l) i) ⊥ = i := by
  have h6 : ∀ x : VecPow p m, (Submodule.span (ZMod (p ^ (m + 1))) {x}).toAddSubgroup = .zmultiples x := fun x => by
    refine le_antisymm (fun y hy => ?_) (AddSubgroup.zmultiples_le_of_mem (Submodule.mem_span_singleton_self x))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [Nat.cast_smul_eq_nsmul]
    exact AddSubgroup.nsmul_mem_zmultiples x k
  have inj : Function.Injective (LinearMap.toSpanSingleton (ZMod (p ^ (m + 1))) _ (ModP.absEqGt g l)) := fun c c' e => by
    have : g.1 (c • basisVec l) = g.1 (c' • basisVec l) := by simpa only [map_smul, LinearMap.toSpanSingleton_apply] using e
    simpa using DFunLike.congr_fun (g.1.injective this) l
  have order := addOrderOf_injective (LinearMap.toSpanSingleton _ _ (ModP.absEqGt g l)).toAddMonoidHom inj
    ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i))
  rw [NSAddOrderOf.addOrderOf_zMod_pow_add hi] at order
  have one_lt : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  rw [logbRelIndexToAddSubgroup, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_left, addMul, h6, Nat.card_zmultiples]
  erw [order]
  rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one one_lt, mul_one]

theorem logbRel_bot_eq_sum (hj : ∀ l, j l ≤ m + 1) : logbRelIndexToAddSubgroup (fn264 g j) ⊥ = ∑ l, (j l : ℝ) := by
  induction d with
  | zero => rw [logbRel_eq_zero (A := fn264 g j) (iSup_le fun l : Fin 0 => l.elim0), Finset.univ_eq_empty, Finset.sum_empty]
  | succ d ih =>
    have low : (fn264 g fun l : Fin d => j l.castSucc) ≤ fn264 g fun _ : Fin d => m + 1 :=
      iSup_mono fun l => addMul_le_addMul _ (hj _)
    have high : addMul (ModP.absEqGt g d) (j (Fin.last d)) ≤ field35 g d :=
      ((addMul_le_addMul _ (hj _)).trans (addMul_add_one_eq _).le).trans (Submodule.span_mono (by simpa using ⟨d, le_rfl, rfl⟩))
    have modular := logbRel_bot_add_logbRel (aux318 g fun l : Fin d => j l.castSucc) (addMul4 (ModP.absEqGt g d) (j (Fin.last d)))
    rw [((isCompl_fin_eq_gt g d).disjoint.mono low high).eq_bot, logbRel_eq_zero le_rfl, add_zero, ← eq_fin_eq_gt,
      ih fun l => hj _, logbRel_addMul_absEq_bot g d (hj _)] at modular
    rw [modular, Fin.sum_univ_castSucc]

theorem logbRel_addMul_bot_eq {a : VecPow p m} (ha : ExistsAbsEqZero a) {i : ℕ} (hi : i ≤ m + 1) : logbRelIndexToAddSubgroup (addMul a i) ⊥ = i := by
  obtain ⟨g, rfl⟩ := ha
  exact logbRel_addMul_absEq_bot g 0 hi

theorem logbRel_eq_logbRel_bot (h : IsCompl A A') (hN : N = N ⊓ A ⊔ N ⊓ A') :
    logbRelIndexToAddSubgroup N A' = logbRelIndexToAddSubgroup (N ⊓ A) ⊥ ∧ logbRelIndexToAddSubgroup ⊤ (N ⊔ A') = logbRelIndexToAddSubgroup A N := by
  constructor
  · have field101 : N ⊓ A ⊓ (N ⊓ A') = ⊥ := (h.disjoint.mono inf_le_right inf_le_right).eq_bot
    rw [← logbRel_eq_logbRel2 N A']
    conv_lhs => enter [1]; rw [hN]
    rw [logbRel_eq_logbRel, ← logbRel_eq_logbRel2, field101]
  · have top : A ⊔ (N ⊔ A') = ⊤ := top_unique (h.sup_eq_top.ge.trans (sup_le_sup_left le_sup_right _))
    have part : N ⊔ A' = N ⊓ A ⊔ A' := by
      conv_lhs => rw [hN]
      rw [sup_assoc, sup_eq_right.2 (inf_le_right : N ⊓ A' ≤ A')]
    have meet : A ⊓ (N ⊔ A') = A ⊓ N := by
      rw [part, inf_comm, sup_inf_assoc_of_le _ inf_le_right, h.symm.inf_eq_bot, sup_bot_eq, inf_comm]
    rw [← top, logbRel_eq_logbRel, ← logbRel_eq_logbRel2, meet, logbRel_eq_logbRel2]

end CoreLib.JetTheory
