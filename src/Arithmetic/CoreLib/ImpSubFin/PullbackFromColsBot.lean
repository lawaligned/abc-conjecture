module

public import Arithmetic.CoreLib.ImpSubFin.PredEqGtSelMat

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ImpSubFin
open GlobalSystem
variable {A : GlobalSystem} {σ : UltrafilterFilterLe}

theorem card_fin_pow_le (l l' : ImpSubFin A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    (Fintype.card (Fin (l.m J) ⊕ Fin (l'.m J)) : ℝ) ^ 3 ≤ c * σ.u J := by
  obtain ⟨c, hc⟩ := l.rank
  obtain ⟨c', hc'⟩ := l'.rank
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (l.m J)) (Nat.cast_nonneg (l'.m J)) 3
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  norm_num at this
  linarith

theorem absLe_fromCols_exp_mul (l l' : ImpSubFin A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    AbsLeDef (Matrix.fromCols (l.t J) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l.norm
  obtain ⟨c', hc'⟩ := l'.norm
  refine ⟨max c c', ?_⟩
  filter_upwards [hc, hc', σ.zero_lt2] with J h h' pos k i
  cases i with
  | inl i => exact (h k i).trans (by gcongr; exact le_max_left _ _)
  | inr i => exact (h' k i).trans (by gcongr; exact le_max_right _ _)

theorem absLe_fromCols_zero_matrix (l l' : ImpSubFin A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    AbsLeDef (Matrix.fromCols (0 : Matrix Unit (Fin (l.m J)) ℚ) (l'.t J)) (Real.exp (c * σ.u J)) := by
  refine l'.norm.imp fun c hc => hc.mono fun J h k i => ?_
  cases i with
  | inl i => simpa using (Real.exp_pos _).le
  | inr i => exact h k i

def eqGtEqGt2 (l l' : ImpSubFin A σ) : ImpSubFin A σ :=
  ofData (fun J => aux51 (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J => struct_aux2 (l.word J) (l'.word J)) (card_fin_pow_le l l') (absLe_fromCols_exp_mul l l')

def pullbackFromColsBot (l l' : ImpSubFin A σ) (J : ℕ) : A.M.Sub (Fin (l.m J) ⊕ Fin (l'.m J)) :=
  aux51 (l.S J) (l'.S J) ⊓ LatticeSystem.Sub.pullback (Matrix.fromCols (l.t J) (l'.t J)) ⊥

theorem mem_pullbackFrom_one_iff {l l' : ImpSubFin A σ} {J : ℕ} {x} : x ∈ (pullbackFromColsBot l l' J).1 ↔
    (x ∘ .inl ∈ (l.S J).1 ∧ x ∘ .inr ∈ (l'.S J).1) ∧
      CoreLib.actOn A.M.W (l.t J) (x ∘ .inl) + CoreLib.actOn A.M.W (l'.t J) (x ∘ .inr) = 0 := by
  rw [pullbackFromColsBot, LatticeSystem.Sub.mem_one_iff_mem_one_and_mem, LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one, LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero, actOn_fromCols_eq_actOn]
  rfl

theorem struct_pullbackFrom (l l' : ImpSubFin A σ) (J : ℕ) : A.Struct70 (pullbackFromColsBot l l' J) :=
  struct43 (struct_aux2 (l.word J) (l'.word J)) (struct_pullback_sub _ struct_bot_sub2)

def aux28 (l l' : ImpSubFin A σ) : ImpSubFin A σ :=
  ofData (pullbackFromColsBot l l') (fun J => Matrix.fromCols 0 (l'.t J)) (struct_pullbackFrom l l') (card_fin_pow_le l l') (absLe_fromCols_zero_matrix l l')

theorem le_eqGt3 (l l' : ImpSubFin A σ) : l ≤ eqGtEqGt2 l l' :=
  le_ofData_iff_pred.2 ⟨_, (pred_eq_gt_selMat fun _ => id).pred_eq_gt_fromRows pred_zero9, .of_forall fun J x hx => by
    rw [actOn_fromRows_eq_elim, actOn_selMat_eq_comp, actOn_zero_eq_zero, actOn_fromCols_eq_actOn]
    exact ⟨⟨hx, (l'.S J).1.zero_mem⟩, by simp [← Pi.zero_def]⟩⟩

theorem le_eqGt4 (l l' : ImpSubFin A σ) : l' ≤ eqGtEqGt2 l l' :=
  le_ofData_iff_pred.2 ⟨_, pred_zero9.pred_eq_gt_fromRows (pred_eq_gt_selMat fun _ => id), .of_forall fun J x hx => by
    rw [actOn_fromRows_eq_elim, actOn_selMat_eq_comp, actOn_zero_eq_zero, actOn_fromCols_eq_actOn]
    exact ⟨⟨(l.S J).1.zero_mem, hx⟩, by simp [← Pi.zero_def]⟩⟩

theorem aux_le4 (l l' : ImpSubFin A σ) : aux28 l l' ≤ l :=
  ofData_le_iff_pred.2 ⟨_, (pred_eq_gt_selMat fun _ => .inl).sub6, .of_forall fun J x hx => by
    rw [actOn_sub_eq_sub_actOn, actOn_selMat_eq_comp, actOn_fromCols_eq_actOn, actOn_zero_eq_zero, zero_add, map_neg]
    exact ⟨(l.S J).1.neg_mem (mem_pullbackFrom_one_iff.1 hx).1.1, eq_neg_of_add_eq_zero_right (mem_pullbackFrom_one_iff.1 hx).2⟩⟩

theorem aux_le5 (l l' : ImpSubFin A σ) : aux28 l l' ≤ l' :=
  ofData_le_iff_pred.2 ⟨_, pred_eq_gt_selMat fun _ => .inr, .of_forall fun J x hx => by
    rw [actOn_selMat_eq_comp, actOn_fromCols_eq_actOn, actOn_zero_eq_zero, zero_add]
    exact ⟨(mem_pullbackFrom_one_iff.1 hx).1.2, rfl⟩⟩

theorem ExistsSubLe.mono {l l' : ImpSubFin A σ} (h : l.ExistsSubLe) (le : l ≤ l') : l'.ExistsSubLe :=
  h.imp fun _ hφ => hφ.trans le

theorem impSub_existsSub : (o : ImpSubFin A σ).ExistsSubLe := ⟨0, by rw [neg_zero]; exact zero8 o⟩

theorem le273 (l : ImpSubFin A σ) {ϑ h6 : ℝ} (h : ϑ ≤ h6) : fn210 ϑ l ≤ fn210 h6 l :=
  (leLe (h6 - ϑ) (sub_nonneg.2 h) _).trans (by simpa using (add_add ϑ (h6 - ϑ) l).1)

theorem ExistsSubLe.aux28 {l l' : ImpSubFin A σ} (h : l.ExistsSubLe) (h' : l'.ExistsSubLe) : (aux28 l l').ExistsSubLe := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨g, hg, e⟩ := sub_le_iff_pred.1 ((le273 o (neg_le_neg (le_max_left φ φ'))).trans hφ)
  obtain ⟨g', hg', e'⟩ := sub_le_iff_pred.1 ((le273 o (neg_le_neg (le_max_right φ φ'))).trans hφ')
  refine ⟨max φ φ', sub_le_ofData_impSub.2 ⟨_, hg.sub6.pred_eq_gt_fromRows hg', ?_⟩⟩
  filter_upwards [e, e'] with J e e' x hx
  rw [actOn_fromRows_eq_elim, actOn_sub_eq_sub_actOn, mem_pullbackFrom_one_iff, actOn_fromCols_eq_actOn, actOn_zero_eq_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
    map_neg, ← (e x hx).2, ← (e' x hx).2]
  exact ⟨⟨⟨(l.S J).1.neg_mem (e x hx).1, (e' x hx).1⟩, neg_add_cancel _⟩, (e' x hx).2⟩

theorem prodOne_aux_pullback_fromCols (d : DegreeFn A) {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.Struct70 S) (hS' : A.Struct70 S') {t : Matrix Unit ι ℚ} (t' : Matrix Unit ι' ℚ)
    (ht : (S.map t : A.M.Sub Unit) = ⊤) :
    d.prodOneSubDimOf (aux51 S S' ⊓ LatticeSystem.Sub.pullback (Matrix.fromCols t t') ⊥) (Matrix.fromCols 0 t') =
      d.prodOneSubDimOf S t + d.prodOneSubDimOf S' t' - d.prodOneSubDimOf (aux51 S S') (Matrix.fromCols t t') := by
  classical
  set K : A.M.Sub (ι ⊕ ι') := aux51 S S' ⊓ LatticeSystem.Sub.pullback (Matrix.fromCols t t') ⊥ with hK
  set pr : Matrix ι' (ι ⊕ ι') ℚ := Matrix.fromCols 0 1 with hpr
  have h6 : ∀ x, CoreLib.actOn A.M.W pr x = fun k => x (.inr k) := fun x => by
    rw [actOn_fromCols_eq_actOn, actOn_zero_eq_zero, actOn_one_matrix_eq2, zero_add]
  have wK : A.Struct70 K := struct43 (struct_aux2 hS hS') (struct_pullback_sub _ struct_bot_sub2)
  have mul : t' * pr = Matrix.fromCols 0 t' := by simp [hpr, Matrix.mul_fromCols]
  have field49 : (K.map pr : A.M.Sub ι') = S' := by
    refine LatticeSystem.Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun hy => ?_⟩
    · rw [← e, h6]
      exact hx.1.2
    · obtain ⟨x, hx, e⟩ : -CoreLib.actOn A.M.W t' y ∈ (S.map t).1 := ht ▸ LatticeSystem.Sub.mem_top_sub_one _
      refine ⟨Sum.elim x y, ⟨⟨hx, hy⟩, LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one.2 (LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero.2 ?_)⟩, h6 _⟩
      rw [actOn_fromCols_eq_actOn]
      exact add_eq_zero_iff_eq_neg.2 e
  have ker : K ⊓ LatticeSystem.Sub.pullback (t' * pr) ⊥ = aux51 (S ⊓ LatticeSystem.Sub.pullback t ⊥) (S' ⊓ LatticeSystem.Sub.pullback t' ⊥) := by
    refine LatticeSystem.Sub.ext fun x => ?_
    simp only [hK, LatticeSystem.Sub.mem_one_iff_mem_one_and_mem, LatticeSystem.Sub.mem_oplus_one_iff_eq_gt_inl, LatticeSystem.Sub.mem_pullback_one_iff_actOn_mem_one, LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero, actOn_fromCols_eq_actOn, actOn_mul_eq_actOn2, h6]
    exact ⟨fun ⟨⟨h, e⟩, e'⟩ => ⟨⟨h.1, by simpa [e'] using e⟩, h.2, e'⟩,
      fun ⟨h, h'⟩ => ⟨⟨⟨h.1, h'.1⟩, by rw [h.2, h'.2, add_zero]⟩, h'.2⟩⟩
  have zero : ∀ {X : A.M.Sub ι} {X' : A.M.Sub ι'}, A.Struct70 X → A.Struct70 X' → d.prodOneSubDimOf (aux51 X X') pr = 0 := by
    intro X X' hX hX'
    have := d.prodOne_aux_fromCols_eq hX hX' (0 : Matrix Unit ι ℚ) 0 (by simp)
    rw [Matrix.fromCols_zero, d.prodOne_eq_zero hX (by simp), d.prodOne_eq_zero (struct_aux2 hX hX') (by simp),
      LatticeSystem.Sub.pullback_zero_matrix_eq, inf_top_eq] at this
    linarith
  have h₁ := d.prodOne_aux_fromCols_eq hS hS' t t' (ht ▸ le_top)
  have h₂ := d.prodOne_mul_add_prodOne wK t' pr
  rw [ker, zero (struct43 hS (struct_pullback_sub _ struct_bot_sub2)) (struct43 hS' (struct_pullback_sub _ struct_bot_sub2)), field49, mul] at h₂
  linarith

variable {d : DegreeFn A} (R : (eqGtEq6 d σ).Real)

theorem eqGt_eq3 (l l' : ImpSubFin A σ) : R.U (eqGtEqGt2 l l') = R.U l ⊔ R.U l' := by
  have le : R.U l ⊔ R.U l' ≤ R.U (eqGtEqGt2 l l') := sup_le (R.mono (le_eqGt3 l l')) (R.mono (le_eqGt4 l l'))
  have mem := (R.C.C Unit).supClosed (R.mem l) (R.mem l')
  refine le_antisymm (Closed2.le272 (R.mem _) mem fun φ => ?_) le
  refine le_sup_left.trans (ge_of_eq (b := R.C.window φ (R.U (eqGtEqGt2 l l'))) ?_)
  have fn269 : _ = R.C.toSubUnitFintype.fn269 (R.C.window φ (R.U (eqGtEqGt2 l l'))) :=
    tendsto_nhds_unique (tendsto_eq_gt_prodOne_aux_top_fromCols R φ l l') (tendsto_eq_gt_prodOne3 R φ)
  exact congrArg Subtype.val (ModularVal.eq179 (L := R.C.L Unit)
    (a := ⟨_, R.C.fintypeMemPowerOfPowMem φ _ mem⟩) (b := ⟨_, R.C.fintypeMemPowerOfPowMem φ _ (R.mem _)⟩) (sup_le_sup_right le _) fn269.ge)

theorem aux_eq2 {l l' : ImpSubFin A σ} (h : l.ExistsSubLe) (h' : l'.ExistsSubLe) : R.U (aux28 l l') = R.U l ⊓ R.U l' := by
  have le : R.U (aux28 l l') ≤ R.U l ⊓ R.U l' := le_inf (R.mono (aux_le4 l l')) (R.mono (aux_le5 l l'))
  obtain ⟨mem, -, lim⟩ := h.U R
  obtain ⟨mem', -, lim'⟩ := h'.U R
  obtain ⟨-, -, x2⟩ := (h.mono (le_eqGt3 l l')).U R
  obtain ⟨x3, -, x4⟩ := (h.aux28 h').U R
  have fn269 := tendsto_nhds_unique x4 (((lim.add lim').sub x2).congr' ?_)
  · have modular := SubUnitFintype.add_eq_add23 (⟨_, mem⟩ : R.C.L Unit) ⟨_, mem'⟩
    rw [eqGt_eq3] at fn269
    refine congrArg Subtype.val (ModularVal.eq179 (L := R.C.L Unit)
      (a := ⟨_, x3⟩) (b := ⟨_, mem⟩ ⊓ ⟨_, mem'⟩) le ?_)
    exact (eq_sub_of_add_eq' modular).le.trans fn269.ge
  · filter_upwards [h.map_sub_unit_eq] with J tendstoAtTop
    rw [aux28, eqGtEqGt2, prodOne_ofData_impSub_ofData, prodOne_ofData_impSub_ofData, pullbackFromColsBot, prodOne_aux_pullback_fromCols d (l.word J) (l'.word J) _ tendstoAtTop, sub_div, add_div]

theorem eqEq_le_eqEq (g : ℕ → RenamingGroup CoordIdx) {l l' : ImpSubFin A σ} (h : l ≤ l') : eqEq9 g l ≤ eqEq9 g l' := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k, hk, e.mono fun J tendstoAtTop => ⟨?_, ?_⟩⟩
  · exact ((A.act.hom (g J)).fintypeMatrix2 _ _).ge.trans ((A.act.hom (g J)).mono tendstoAtTop.1)
  · refine ((A.act.hom (g J)).mono tendstoAtTop.2).trans_eq ?_
    rw [LatticeSystem.Hom.fintypeMatrix3, LatticeSystem.Hom.appBotEqBot]
    rfl

theorem eqEq_aux_impSub_eq (g : ℕ → RenamingGroup CoordIdx) {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Struct70 (S J)) :
    (eqEq9 g (aux36 S h) : ImpSubFin A σ) = aux36 (fun J => (A.act.hom (g J)).app Unit (S J)) fun J => struct_app _ (h J) := by
  simp only [eqEq9, aux36, ofData]
  congr
  exact funext fun J => (A.act.hom (g J)).fintypeMatrix2 _ _

theorem eq78 (g : ℕ → RenamingGroup CoordIdx) : (eqEq9 g o : ImpSubFin A σ) = o := by
  rw [o, eqEq_aux_impSub_eq]
  simp only [LatticeSystem.Hom.app_top_eq_top]

end ImpSubFin
end CoreLib
