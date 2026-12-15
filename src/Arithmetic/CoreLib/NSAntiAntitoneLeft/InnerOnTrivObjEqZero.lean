module

public import Arithmetic.CoreLib.NSAntiAntitoneLeft.AntiAntitoneLeft
public import Arithmetic.CoreLib.NSAntiAntitoneLeft.TrivObjVarPathEqLe

@[expose] public section

open Set
noncomputable section
namespace CoreLib.NSAntiAntitoneLeft
open VarPath
set_option linter.unusedSectionVars false
variable {N : Type} [Alphabet N] [DecidableEq N] {I I' D : Finset N} {x x' y y' : VarPath N} {Y Y' : VarT N}

def field44 (I : Finset N) (x : VarPath N) (t : ℝ) : ℝ := entropy I (x.fn70 I t)

theorem heightFn_eq_sSup_field (x : VarPath N) (I : Finset N) : x.heightFn I = sSupAbsLeTheoremImp (field44 I x) := rfl

theorem fn131 (h : x.Tame I) : AntiAntitoneLeft (entropy I (ofCoords I)) (field44 I x) where
  anti _ _ st := entropy_le_entropy I (monotone16 h st)
  left t := (h.left t).imp fun _ imp2 => ⟨imp2.1, fun s hs => by rw [field44, field44, VarPath.fn70, imp2.2 s hs, VarPath.fn70]⟩
  low := h.low.imp fun a ha t ht => by
    rw [field44, VarPath.fn70, le_bot_iff.1 ((h.mono ht).trans_eq ha), bot_sup_eq]
  high := h.high.imp fun b hb t ht => by
    rw [field44, VarPath.fn70, top_le_iff.1 (hb.ge.trans (h.mono ht)), top_sup_eq, entropy_top_varT_eq_zero]

theorem integral_zero_entropy_ofCoords {u v : ℝ → ℝ} (h : ∀ r ∈ Ioc 0 (entropy I (ofCoords I)), u r = v r) :
    ∫ r in (0 : ℝ)..entropy I (ofCoords I), u r = ∫ r in (0 : ℝ)..entropy I (ofCoords I), v r :=
  intervalIntegral.integral_congr_ae (.of_forall fun r hr => h r (by rwa [uIoc_of_le (zero_le_entropy _ _)] at hr))

section Zero4
variable {r : ℝ}

theorem rescaleBy_heightFn_eq_mul_heightFn (x : VarPath N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) : (x.rescaleBy ξ).heightFn I r = ξ * x.heightFn I r := by
  rw [VarPath.heightFn, VarPath.heightFn, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem lift_heightFn_eq_add (h : x.Tame I) (ϱ : ℝ) (hr : r ∈ Ioc 0 (entropy I (ofCoords I))) :
    (x.lift ϱ I).heightFn I r = ϱ + x.heightFn I r :=
  sSup_eq (e := field44 I (x.lift ϱ I)) fun t => by
    rw [field44, lift_eq_sub, ← sub_le_iff_le_add', heightFn_eq_sSup_field, (fn131 h).le_sSup_iff_le hr, field44]

theorem heightFn_eq {a : ℝ} (h : ∀ t, x.fn70 I t = if t ≤ a then ofCoords I else ⊤)
    (hr : r ∈ Ioc 0 (entropy I (ofCoords I))) : x.heightFn I r = a :=
  sSup_eq (e := field44 I x) fun t => by
    rw [field44, h]
    split_ifs with ht
    · exact iff_of_true hr.2 ht
    · exact iff_of_false (by rw [entropy_top_varT_eq_zero]; exact hr.1.not_ge) ht

theorem heightFn_eq_le_entropy (h : Y.Supported I) (hr : r ∈ Ioc 0 (entropy I (ofCoords I))) :
    (F Y).heightFn I r = if r ≤ entropy I Y then 1 else 0 :=
  sSup_eq (e := field44 I (F Y)) fun t => by
    rw [field44, eq_le_zero_ofCoords h]
    split_ifs with h₀ hY h₁ hY h₁
    · exact iff_of_true hr.2 (h₀.trans zero_le_one)
    · exact iff_of_true hr.2 h₀
    · exact iff_of_true ‹_› ‹_›
    · exact iff_of_false ‹_› ‹_›
    · exact iff_of_false (by rw [entropy_top_varT_eq_zero]; exact hr.1.not_ge) ‹_›
    · exact iff_of_false (by rw [entropy_top_varT_eq_zero]; exact hr.1.not_ge) ‹_›

theorem move_heightFn_eq_heightFn {g : Equiv.Perm (Sample N)} (hg : Renaming g I) : (x.move g).heightFn I = x.heightFn I := by
  funext r
  simp only [VarPath.heightFn, move_eq_move4 hg, (hg.entropy_move_eq_entropy (supported4 x I _)).2]

end Zero4

theorem innerOn_trivObj_eq_zero (x : VarPath N) : innerOn I x trivObj = 0 := by
  rw [innerOn, integral_zero_entropy_ofCoords (v := fun _ => 0) fun r hr => by rw [heightFn_eq trivObj_varPath_eq_le hr, mul_zero],
    intervalIntegral.integral_zero]

theorem innerOn_eq_entropy (h : Y.Supported I) (le : Y ≤ Y') : innerOn I (F Y) (F Y') = entropy I Y' := by
  have h' : Y'.Supported I := h.trans le
  have val : ∀ r ∈ Ioc 0 (entropy I (ofCoords I)), (F Y).heightFn I r * (F Y').heightFn I r =
      indicator {r | r ≤ entropy I Y'} (fun _ => (1 : ℝ)) r := fun r hr => by
    rw [heightFn_eq_le_entropy h hr, heightFn_eq_le_entropy h' hr, indicator_apply]
    by_cases hr' : r ≤ entropy I Y'
    · simp [hr', hr'.trans (entropy_le_entropy I le)]
    · simp [hr']
  rw [innerOn, integral_zero_entropy_ofCoords val, intervalIntegral.integral_indicator ⟨zero_le_entropy _ _, entropy_le_entropy I h'⟩]
  simp

theorem field_union_add_eq (h : x.Tame I) (h' : x'.Tame I') (hd : Disjoint I I') (t : ℝ) :
    field44 (I ∪ I') (x.add x') t = field44 I x t + field44 I' x' t := by
  rw [field44, add_union_eq h h' hd, entropy_union_eq_entropy_add_entropy hd (supported4 _ _ _) (supported4 _ _ _), field44, field44]

theorem innerOn_union_add_eq (h : x.Tame I) (h' : x'.Tame I') (hd : Disjoint I I') :
    innerOn (I ∪ I') (x.add x') (x.add x') = innerOn I x x + innerOn I' x' x' :=
  (fn131 h).integral_zero_sSup_mul_sSup_eq_integral (fn131 h') (fn131 (h.add h' hd)) (field_union_add_eq h h' hd)

theorem le219 (h : x.Tame I) (h' : x'.Tame I) (hd : Disjoint I D) (hc : TameAndTame (I ∪ D) x x')
    (hD : entropy D (ofCoords D) ≠ 0) {s t : ℝ} (hs : s ≤ 0) (ht : ¬t ≤ 0) : x.fn70 I s ≤ x'.fn70 I t := by
  have comp := hc.2.2 s t
  rw [union_eq_trivObj_varPath h hd, union_eq_trivObj_varPath h' hd, trivObj_varPath_eq_le, trivObj_varPath_eq_le, ite_eq_left hs, ite_eq_right ht, inf_top_eq] at comp
  rcases comp with le | le
  · exact le241 (supported4 _ _ _) (supported4 _ _ _) hd le
  · have top : ⊤ ≤ ofCoords D := le241 le_top le_rfl hd.symm
      (inf_le_right.trans ((supported4 x' I t).trans (le.trans inf_le_right)))
    exact absurd (by rw [top_le_iff.1 top, entropy_top_varT_eq_zero]) hD

theorem tameAnd3 (h : TameAndTame I x x') : TameAndTame I x' x := ⟨h.2.1, h.1, fun s t => (h.2.2 t s).symm⟩

theorem innerOn_union_eq_innerOn (h : x.Tame I) (h' : x'.Tame I) (hd : Disjoint I D) (hc : TameAndTame (I ∪ D) x x') :
    innerOn (I ∪ D) x x' = innerOn I x x' := by
  have x2 : (trivObj : VarPath N).Tame D := trivObj_varPath_tame
  have more : ∀ {y : VarPath N}, y.Tame I → ∀ t, field44 (I ∪ D) y t = field44 I y t + field44 D trivObj t := fun hy t => by
    rw [← field_union_add_eq hy x2 hd, add_trivObj_eq]
  have drop : ∀ t, field44 D (trivObj : VarPath N) t = if t ≤ 0 then entropy D (ofCoords D) else 0 := fun t => by
    rw [field44, trivObj_varPath_eq_le, apply_ite (entropy D), entropy_top_varT_eq_zero]
  rw [← add_zero (innerOn I x x'), ← innerOn_trivObj_eq_zero (I := D) trivObj]
  refine (AntiAntitoneLeft.integral_zero_sSup_mul2 (fn131 h) (fn131 h') (fn131 x2) (fn131 x2) (fn131 hc.1)
    (fn131 hc.2.1) fun s t => ?_ :)
  have pos := zero_le_entropy D (ofCoords D)
  rw [more h, more h', drop, drop]
  by_cases hD : entropy D (ofCoords D) = 0
  · simp [hD]
  split_ifs with hs ht ht
  · rw [min_self, min_add_add_right]
  · have le : field44 I x' t ≤ field44 I x s := entropy_le_entropy I (le219 h h' hd hc hD hs ht)
    rw [min_eq_right le, min_eq_right pos, min_eq_right (add_le_add le pos)]
  · have le : field44 I x s ≤ field44 I x' t := entropy_le_entropy I (le219 h' h hd (tameAnd3 hc) hD ht hs)
    rw [min_eq_left le, min_eq_left pos, min_eq_left (add_le_add le pos)]
  · rw [min_self, min_add_add_right]

theorem innerOn_eq_innerOn (h : x.Tame I) (h' : x'.Tame I) (le : I ⊆ I') (hc : TameAndTame I' x x') :
    innerOn I' x x' = innerOn I x x' := by
  rw [← Finset.union_sdiff_of_subset le] at hc ⊢
  exact innerOn_union_eq_innerOn h h' Finset.disjoint_sdiff hc

theorem tameAnd (h : x.Tame I) : TameAndTame I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun st => monotone16 h st) fun x2 => monotone16 h x2⟩

theorem eq_trivObj2 (h : x.Tame I) (h₀ : innerOn I x x = 0) : x = trivObj := by
  obtain ⟨above, below⟩ := (fn131 h).zero_lt_imp_eq h₀
  funext t
  rw [NeZeroImp.trivObj_varPath_eq_le_zero_bot_top]
  split_ifs with ht
  · rw [h.neg t ht, ← eq271 (Y := ofCoords I) le_rfl (supported4 x I t) (below t ht).ge, ofCoords_offPart_eq_bot]
  · rw [← eq440 h (not_le.1 ht)]
    exact eq271 (supported4 x I t) le_top ((above t (not_le.1 ht)).trans (entropy_top_varT_eq_zero I).symm).le

end CoreLib.NSAntiAntitoneLeft
