module

public import Arithmetic.CoreLib.Networks.EqOptionExistsMemAbbrev
public import Arithmetic.CoreLib.Networks.LogImageUnionLeLogImage
public import Arithmetic.CoreLib.Networks.TameAnd
public import Arithmetic.CoreLib.Networks.EqGtEqExpMul

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace CoreLib.Networks.NSEq4

variable {I I' : Finset BitIdx} {x x' : VarPath BitIdx} {j : ℕ} {E E' : Finset ℝ}

private theorem memZero_erase (h : MemZeroLt x E) (h' : MemZeroLt x E') {e : ℝ} (he : e ∉ E') :
    MemZeroLt x (E.erase e) := by
  refine ⟨fun u hu => h.1 u (mem_of_mem_erase hu), fun s t hs hst H => ?_⟩
  have hE : ∀ u ∈ E, u ≠ e → u < s ∨ t ≤ u := fun u hu x3 => H u (mem_erase.2 ⟨x3, hu⟩)
  by_cases h6 : e < s ∨ t ≤ e
  · exact h.2 s t hs hst fun u hu => if hu' : u = e then hu' ▸ h6 else hE u hu hu'
  obtain ⟨h8, het⟩ : s ≤ e ∧ e < t := by simpa [not_or] using h6
  obtain ⟨e', x2, x4⟩ := exists_min_image ((insert t E').filter (e < ·)) id ⟨t, by simp [het]⟩
  have hee' : e < e' := (mem_filter.1 x2).2
  have h9 : e' ≤ t := x4 t (by simp [het])
  have h₁ : x s = x e := h.2 s e hs h8 fun u hu =>
    if hu' : u = e then .inr hu'.ge else (hE u hu hu').imp_right (het.le.trans ·)
  have h₂ : x e = x e' := h'.2 e e' (hs.trans_le h8) hee'.le fun u hu =>
    (lt_or_gt_of_ne fun H : u = e => he (H ▸ hu)).imp_right fun H => x4 u (by simp [hu, H])
  have h₃ : x e' = x t := h.2 e' t (hs.trans_le (h8.trans hee'.le)) h9 fun u hu =>
    if hu' : u = e then .inl (hu' ▸ hee') else (hE u hu hu').imp_left (·.trans_le (h8.trans hee'.le))
  exact h₁.trans (h₂.trans h₃)

open Classical in
private theorem memZero_filter_eq_gt (E : Finset ℝ) (h : MemZeroLt x E) :
    MemZeroLt x (E.filter fun e => ∀ E', MemZeroLt x E' → e ∈ E') := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases h6 : ∀ e ∈ E, ∀ E', MemZeroLt x E' → e ∈ E'
    · rwa [filter_true_of_mem h6]
    push Not at h6
    obtain ⟨e, heE, E', x3, he⟩ := h6
    have := ih (E.erase e) (erase_ssubset heE) (memZero_erase h x3 he)
    rwa [filter_erase, erase_eq_of_notMem] at this
    exact fun H => he ((mem_filter.1 H).2 E' x3)

theorem memZero_existsMem2 (h : MemZeroLt x E) : MemZeroLt x (existsMemZeroFilter x) := by
  have h' : ∃ E, MemZeroLt x E := ⟨E, h⟩
  rw [existsMemZeroFilter, dite_eq_left h']
  exact memZero_filter_eq_gt _ h'.choose_spec

theorem memZero_existsMem (hx : x.IsTame) : MemZeroLt x (existsMemZeroFilter x) := memZero_existsMem2 (memZero hx).choose_spec

theorem existsMem_subset (h : MemZeroLt x E) : existsMemZeroFilter x ⊆ E := by
  classical
  intro e he
  rw [existsMemZeroFilter, dite_eq_left ⟨E, h⟩] at he
  exact (mem_filter.1 he).2 E h

theorem zero_lt22 {e : ℝ} (he : e ∈ existsMemZeroFilter x) : 0 < e := by
  by_cases h : ∃ E, MemZeroLt x E
  · exact (memZero_existsMem2 h.choose_spec).1 e he
  · simp [existsMemZeroFilter, dite_eq_right h] at he

theorem trivObj_varPath_bitIdx_eq {t : ℝ} (ht : 0 < t) : (VarPath.trivObj : VarPath BitIdx) t = ⊤ := by
  simp [VarPath.trivObj, VarPath.F, ht.not_ge]

theorem existsMem_trivObj_eq_empty : existsMemZeroFilter VarPath.trivObj = ∅ :=
  subset_empty.1 (existsMem_subset ⟨by simp, fun _ _ hs hst _ => by rw [trivObj_varPath_bitIdx_eq hs, trivObj_varPath_bitIdx_eq (hs.trans_le hst)]⟩)

theorem logRatio_trivObj_eq_zero : logRatioDivMul VarPath.trivObj I j = 0 := by
  rw [logRatioDivMul, setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun t ht => by
    simp only [trivObj_varPath_bitIdx_eq ht, logImage_top_eq_zero]]
  simp

private theorem memZero_rescaleBy_image_mul (h : MemZeroLt x E) {y : ℝ} (hy : 0 < y) :
    MemZeroLt (x.rescaleBy y) (E.image (y * ·)) := by
  refine ⟨fun u hu => ?_, fun s t hs hst H => ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hu
    exact mul_pos hy (h.1 e he)
  · refine h.2 _ _ (div_pos hs hy) (by gcongr) fun e he => ?_
    rw [lt_div_iff₀' hy, div_le_iff₀' hy]
    exact H _ (mem_image_of_mem _ he)

theorem mul_mem_existsMem_rescaleBy (hx : x.IsTame) {y : ℝ} (hy : 0 < y) {e : ℝ} : y * e ∈ existsMemZeroFilter (x.rescaleBy y) ↔ e ∈ existsMemZeroFilter x := by
  have h₁ := memZero_rescaleBy_image_mul (memZero_existsMem hx) hy
  have h₂ := memZero_rescaleBy_image_mul (memZero_existsMem2 h₁) (inv_pos.2 hy)
  have hx' : (x.rescaleBy y).rescaleBy y⁻¹ = x := funext fun t => by
    rw [VarPath.rescaleBy, VarPath.rescaleBy, div_inv_eq_mul, mul_div_cancel_right₀ _ hy.ne']
  rw [hx'] at h₂
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e', x2, h'⟩ := mem_image.1 (existsMem_subset h₁ h)
    exact mul_left_cancel₀ hy.ne' h' ▸ x2
  · obtain ⟨e', x2, rfl⟩ := mem_image.1 (existsMem_subset h₂ h)
    rwa [mul_inv_cancel_left₀ hy.ne']

theorem logRatio_rescaleBy_eq_mul {y : ℝ} (hy : 0 < y) : logRatioDivMul (x.rescaleBy y) I j = y * logRatioDivMul x I j := by
  have h := integral_comp_mul_right_Ioi (fun t => logImageCMFieldProperties (x t) I j) 0 (inv_pos.2 hy)
  simp only [zero_mul, inv_inv, smul_eq_mul] at h
  simp only [logRatioDivMul, VarPath.rescaleBy, div_eq_mul_inv _ y, h]
  ring

theorem zero_zero (hE : ∀ e ∈ E, 0 < e) : ∃ (n : ℕ) (e : Fin (n + 1) → ℝ), StrictMono e ∧ e 0 = 0 ∧
    univ.image (fun α : Fin n => e α.succ) = E := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), ?_, rfl, ?_⟩
  · exact Fin.strictMono_cons.2 ⟨fun α => hE _ (E.orderEmbOfFin_mem rfl α), (E.orderEmbOfFin rfl).strictMono⟩
  · simp only [Fin.cons_succ]
    exact E.image_orderEmbOfFin_univ rfl

theorem zero_lt_logRatio (j : ℕ) : 0 < logRatio j := by unfold logRatio; positivity

theorem logRatio_pow_eq_div_pow (j : ℕ) : logRatio j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendsto_eq_gt_logRatio : Tendsto (fun j : ℕ => logRatio j * (j + 1)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ))).comp (tendsto_add_atTop_nat 1)
  have h' := (h.const_mul 4).sqrt
  rw [mul_zero, Real.sqrt_zero] at h'
  refine h'.congr fun j => ?_
  rw [Real.sqrt_eq_iff_mul_self_eq (by simp only [Function.comp]; positivity) (by have := zero_lt_logRatio j; positivity),
    ← sq, mul_pow, logRatio_pow_eq_div_pow]
  simp only [Function.comp]
  push_cast
  field_simp
  ring

theorem tendsto_logRatio_zero : Tendsto logRatio atTop (𝓝 0) :=
  squeeze_zero (fun j => (zero_lt_logRatio j).le)
    (fun j => le_mul_of_one_le_right (zero_lt_logRatio j).le (le_add_of_nonneg_left j.cast_nonneg)) tendsto_eq_gt_logRatio

theorem add_eq10 {t : ℝ} (ht : 0 < t) : x.add x' t = x t ⊓ x' t := ite_eq_right ht.not_ge

theorem of_exists_union (hd : Disjoint I I') (hx : field45 I x) (hx' : field45 I' x') : ∃ C : ℝ, ∀ j, #(I ∪ I') ≤ j →
    |logRatioDivMul (x.add x') (I ∪ I') j - (logRatioDivMul x I j + logRatioDivMul x' I' j)| ≤ C * (logRatio j * (j + 1)) := by
  obtain ⟨C, hC⟩ := logImage_union_le_logImage I I' hd
  have hp := (hx.add hx').1.1
  have hE : ∀ e ∈ existsMemZeroFilter x ∪ existsMemZeroFilter x' ∪ existsMemZeroFilter (x.add x'), 0 < e := fun e he => by
    simp only [mem_union] at he
    rcases he with (he | he) | he <;> exact zero_lt22 he
  obtain ⟨n, e, he, h0, h6⟩ := zero_zero hE
  refine ⟨(∑ α : Fin n, (e α.succ - e α.castSucc)) * C / 2, fun j hj => ?_⟩
  rw [logRatio_eq_logRatio_div hp e he h0 (h6 ▸ (memZero_existsMem hp).mono subset_union_right hE),
    logRatio_eq_logRatio_div hx.1.1 e he h0 (h6 ▸ (memZero_existsMem hx.1.1).mono (subset_union_left.trans subset_union_left) hE),
    logRatio_eq_logRatio_div hx'.1.1 e he h0
      (h6 ▸ (memZero_existsMem hx'.1.1).mono (subset_union_right.trans subset_union_left) hE),
    ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, abs_mul, abs_of_pos (half_pos (zero_lt_logRatio j))]
  calc _ ≤ logRatio j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (C * (j + 1)) := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ => ?_))
          (half_pos (zero_lt_logRatio j)).le
        have hα : 0 < e α.succ := h0 ▸ he α.succ_pos
        have h8 : 0 ≤ e α.succ - e α.castSucc := sub_nonneg.2 (he α.castSucc_lt_succ).le
        obtain ⟨h₁, h₂⟩ := hC j hj _ _ (hx.2.pos _ hα) (hx'.2.pos _ hα)
        rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg h8, add_eq10 hα, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 h₁)]
        exact mul_le_mul_of_nonneg_left (by linarith) h8
    _ = _ := by rw [← sum_mul]; ring

theorem oneEq_eqOption_eq_gt_rec_eq_gt (I : Finset BitIdx) (j : ℕ) (x : VarPath BitIdx) (E : Finset ℝ) :
    OneEqOneZeroNe (eqOptionEqRecCMFieldProperties I j x E) fun ω => Option.rec ω fun e => ω.fn225 (x e) where
  one _ := by classical exact ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero _ _ h := by
    classical
    refine ite_eq_right fun H => h (funext ?_)
    rintro (_ | e)
    exacts [H.1, H.2 e]
  wt _ _ := rfl

theorem norm_zero_plane_norm (a : ℝ) : ‖(!₂[a, 0] : Plane)‖ = |a| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem eqOption_field_le_mul {R : ℝ} (hR : 0 ≤ R) (h : ∀ e ∈ E, |e| ≤ R) : (eqOptionEqRecCMFieldProperties I j x E).field23 ≤ R * logRatio j := by
  refine Real.iSup_le ?_ (mul_nonneg hR (zero_lt_logRatio j).le)
  rintro (_ | e)
  · exact norm_zero.trans_le (mul_nonneg hR (zero_lt_logRatio j).le)
  · refine (norm_zero_plane_norm _).trans_le ?_
    rw [abs_mul, abs_of_pos (zero_lt_logRatio j)]
    exact mul_le_mul_of_nonneg_right (h e e.2) (zero_lt_logRatio j).le

theorem tendsto_eq_gt_eqOption_field_atTop_zero (I : Finset BitIdx) (x : VarPath BitIdx) :
    Tendsto (fun j => (eqOptionExistsMemAbbrev I j x).field23) atTop (𝓝 0) := by
  have h := tendsto_logRatio_zero.const_mul (∑ e ∈ existsMemZeroFilter x, |e|)
  rw [mul_zero] at h
  exact squeeze_zero (fun j => LabelledNetwork.zero_le_field2 _) (fun j => eqOption_field_le_mul (sum_nonneg fun _ _ => abs_nonneg _)
    fun e he => single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he) h

private theorem eqvEq2 {e : LabelledNetwork (CMFieldProperties I j)} {ψ} (he : OneEqOneZeroNe e ψ) (hd : ∀ l, e.d l = 0) (hw : e.field7 = 0)
    (l₀ : e.L) (h₀ : ∀ ω ω', ψ ω l₀ = ψ ω' l₀ → ω = ω') : e.EqvEqEqLabelledNetwork :=
  ⟨aux430 he (OneEqOneZeroNe.eqEq8 _) (fun l => .inl (hd l)) (fun l _ _ h => by rw [h () (hd l).symm]) hw.le,
    aux430 (OneEqOneZeroNe.eqEq8 _) he (fun _ => .inl rfl) (fun _ _ _ h => h₀ _ _ (h l₀ (hd l₀))) hw.ge⟩

theorem eqOption_trivObj_eqvEq : (eqOptionExistsMemAbbrev I j VarPath.trivObj).EqvEqEqLabelledNetwork := by
  refine eqvEq2 (oneEq_eqOption_eq_gt_rec_eq_gt _ _ _ _) ?_ (neg_eq_zero.2 logRatio_trivObj_eq_zero) none fun _ _ h => h
  rintro (_ | ⟨e, he⟩)
  · rfl
  · simp [existsMem_trivObj_eq_empty] at he

theorem eqOption_eqv_eqOption : (eqOptionExistsMemAbbrev I j x).aux27.Eqv (eqOptionExistsMemAbbrev I j x) := by
  have hd : ∀ l, (eqOptionExistsMemAbbrev I j x).aux27.d l = (eqOptionExistsMemAbbrev I j x).d l := by
    rintro (_ | e) <;> ext i <;> fin_cases i <;> simp [LabelledNetwork.aux27, eqOptionExistsMemAbbrev, eqOptionEqRecCMFieldProperties, zeroSubOne]
  exact ⟨aux430 (oneEq_eqOption_eq_gt_rec_eq_gt _ _ _ _).aux27 (oneEq_eqOption_eq_gt_rec_eq_gt _ _ _ _) (fun l => .inr ⟨l, (hd l).symm⟩)
      (fun l _ _ h => h l (hd l).symm) le_rfl,
    aux430 (oneEq_eqOption_eq_gt_rec_eq_gt _ _ _ _) (oneEq_eqOption_eq_gt_rec_eq_gt _ _ _ _).aux27 (fun l => .inr ⟨l, hd l⟩) (fun l _ _ h => h l (hd l)) le_rfl⟩

theorem eqOption_aux_eqv_eqOption_rescaleBy (hx : x.IsTame) {y : ℝ} (hy : 0 ≤ y) : (eqOptionExistsMemAbbrev I j (aux48 x y)).Eqv ((eqOptionExistsMemAbbrev I j x).rescaleBy y) := by
  rcases hy.eq_or_lt with rfl | hy
  · have h : ((eqOptionExistsMemAbbrev I j x).rescaleBy 0).EqvEqEqLabelledNetwork :=
      eqvEq2 ((oneEq_eqOption_eq_gt_rec_eq_gt _ _ _ _).rescaleBy 0) (fun l => zero_smul ℝ _) (zero_mul _) none fun _ _ h => h
    rw [aux48, ite_eq_left le_rfl]
    exact ⟨eqOption_trivObj_eqvEq.1.trans h.2, h.1.trans eqOption_trivObj_eqvEq.2⟩
  rw [aux48, ite_eq_right hy.not_ge]
  have hw : (eqOptionExistsMemAbbrev I j (x.rescaleBy y)).field7 = ((eqOptionExistsMemAbbrev I j x).rescaleBy y).field7 :=
    (congrArg Neg.neg (logRatio_rescaleBy_eq_mul hy)).trans (mul_neg _ _).symm
  have hd : ∀ (e : existsMemZeroFilter x) (e' : existsMemZeroFilter (x.rescaleBy y)), y * e = e' →
      ((eqOptionExistsMemAbbrev I j x).rescaleBy y).d (some e) = (eqOptionExistsMemAbbrev I j (x.rescaleBy y)).d (some e') := fun e e' h => by
    ext i
    fin_cases i <;> simp [LabelledNetwork.rescaleBy, eqOptionExistsMemAbbrev, eqOptionEqRecCMFieldProperties, ← h, mul_assoc]
  have hx' : ∀ (e e' : ℝ), y * e = e' → x.rescaleBy y e' = x e := fun e e' h => by
    rw [← h, VarPath.rescaleBy, mul_div_cancel_left₀ _ hy.ne']
  have h₀ : ((eqOptionExistsMemAbbrev I j x).rescaleBy y).d none = 0 := smul_zero y
  have down : ∀ e' : existsMemZeroFilter (x.rescaleBy y), ∃ e : existsMemZeroFilter x, y * e = e' := fun e' =>
    have h : y * (e' / y) = e' := mul_div_cancel₀ _ hy.ne'
    ⟨⟨e' / y, (mul_mem_existsMem_rescaleBy hx hy).1 (h.symm ▸ e'.2)⟩, h⟩
  refine ⟨aux430 (oneEq_eqOption_eq_gt_rec_eq_gt _ _ _ _) ((oneEq_eqOption_eq_gt_rec_eq_gt _ _ _ _).rescaleBy y) ?_ ?_ hw.le,
    aux430 ((oneEq_eqOption_eq_gt_rec_eq_gt _ _ _ _).rescaleBy y) (oneEq_eqOption_eq_gt_rec_eq_gt _ _ _ _) ?_ ?_ hw.ge⟩
  · rintro (_ | e')
    · exact .inl rfl
    · exact .inr ⟨some _, hd _ _ (down e').choose_spec⟩
  · rintro (_ | e') ω ω' h
    · exact h none h₀
    · obtain ⟨e, he⟩ := down e'
      change ω.fn225 (x.rescaleBy y e') = ω'.fn225 (x.rescaleBy y e')
      rw [hx' _ _ he]
      exact h (some e) (hd _ _ he)
  · rintro (_ | e)
    · exact .inl h₀
    · exact .inr ⟨some ⟨_, (mul_mem_existsMem_rescaleBy hx hy).2 e.2⟩, (hd _ _ rfl).symm⟩
  · rintro (_ | e) ω ω' h
    · exact h none h₀.symm
    · change ω.fn225 (x e) = ω'.fn225 (x e)
      rw [← hx' e _ rfl]
      exact h (some ⟨_, (mul_mem_existsMem_rescaleBy hx hy).2 e.2⟩) (hd _ _ rfl).symm

end CoreLib.Networks.NSEq4
