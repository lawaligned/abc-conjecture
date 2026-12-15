module
public import Arithmetic.CoreLib.JetTheory.StructEqGtSpan
public import Arithmetic.CoreLib.JetTheory.DependsOnRVFrobLimit

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.NSAddEq2
open MetricCone ModP
variable {p m : ℕ} [Fact p.Prime] (g : fn85 p m)

abbrev aux38 : Struct50 p m := .span _ {ModP.absEqGt g 0, ModP.absEqGt g 1}

theorem aux458 : (aux38 g).FG := by
  rw [aux38, span_absEq_zero_absEq]
  exact aux318 g _
theorem isCompl4 : IsCompl (aux38 g) (field35 g 2) := by
  convert isCompl_fin_eq_gt_add_one_field g 2 using 1
  rw [aux38, span_absEq_zero_absEq]
  exact congrArg (fn264 g) (funext fun l => by fin_cases l <;> rfl)
theorem logbRel_aux_bot_eq : logbRelIndexToAddSubgroup (aux38 g) ⊥ = 2 * m + 2 := by
  rw [aux38, span_absEq_zero_absEq, logbRel_bot_eq_sum (Fin.forall_fin_two.2 ⟨le_rfl, le_rfl⟩), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring
omit [Fact p.Prime] in
theorem span_absEq_zero_add (s : ZMod (p ^ (m + 1))) : (.span _ {ModP.absEqGt g 0 + s • ModP.absEqGt g 1} : Struct50 p m) ≤ aux38 g :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_span_pair.2 ⟨1, s, by rw [one_smul]⟩)
omit [Fact p.Prime] in
theorem spanAbs_le_aux (s) : spanAbsEqZero g s ≤ aux38 g :=
  Submodule.span_le.2 (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, s, by rw [one_smul]⟩)
    (Submodule.mem_span_pair.2 ⟨0, p, by rw [zero_smul, zero_add]⟩))
theorem spanAbs (s) : (spanAbsEqZero g s).FG := aux372 (aux458 g) (spanAbs_le_aux g s)
theorem logbRel_spanAbs_bot_eq (s) : logbRelIndexToAddSubgroup (spanAbsEqZero g s) ⊥ = 2 * m + 1 := by
  obtain ⟨g', -, -, e⟩ := absEq_zero_eq_absEq g s
  rw [e, logbRel_bot_eq_sum (Fin.forall_fin_two.2 ⟨le_rfl, Nat.le_succ m⟩), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring
theorem isCompl_span (s : ZMod (p ^ (m + 1))) : IsCompl (.span _ {ModP.absEqGt g 0 + s • ModP.absEqGt g 1}) (hyp g 0) := by
  obtain ⟨g', e₀, e, -⟩ := absEq_zero_eq_absEq g s
  have statement_eq : hyp g' 0 = hyp g 0 := congrArg (Submodule.span _) (Set.image_congr fun l hl => e l hl)
  exact e₀ ▸ statement_eq ▸ isCompl_span_absEq g' 0
omit [Fact p.Prime] in
theorem field_le_zero : field35 g 2 ≤ hyp g 0 :=
  Submodule.span_mono (Set.image_mono fun l (hl : 2 ≤ l) => show l ≠ 0 by omega)
theorem codisjoint_zero_aux : Codisjoint (hyp g 0) (aux38 g) :=
  (isCompl_span_absEq g 0).symm.codisjoint.mono_right (Submodule.span_mono (by simp))
theorem one_span_eq : hyp g 0 ⊓ aux38 g = .span _ {ModP.absEqGt g 1} := by
  have le : (.span _ {ModP.absEqGt g 1} : Struct50 p m) ≤ hyp g 0 := Submodule.span_mono (by rintro _ rfl; exact ⟨1, by simp, rfl⟩)
  rw [aux38, Set.pair_comm, Submodule.span_insert, inf_comm, sup_inf_assoc_of_le _ le, (isCompl_span_absEq g 0).inf_eq_bot,
    sup_bot_eq]

variable {M : FinSystem.{0} (Fbar p)} {κ : ℝ} {ζ : Struct50 p m → M.F} (h : MassTotalOfEq m κ ζ)
include h

theorem nrm_aux_spanAbs_pow (s) : nrm (ζ (aux38 g) ⊞₂ ζ (spanAbsEqZero g s)) ^ 2 = (8 * m + 5) * κ := by
  rw [nrm_pow_eq_nrm_pow_add_nrm, h.nrm_pow_eq_mul_logbRel_bot (aux458 g), h.nrm_pow_eq_mul_logbRel_bot (spanAbs g s), h.structImpInner_ _ _ (aux458 g) (spanAbs g s),
    inf_eq_right.2 (spanAbs_le_aux g s), logbRel_aux_bot_eq, logbRel_spanAbs_bot_eq]
  ring
theorem span_absEq_one_eq : ζ (.span _ {ModP.absEqGt g 1}) = ζ (hyp g 0) ⊞₂ ζ (aux38 g) := by
  rw [h.eq360 (.inr (atTop4 g 0)) (.inl (aux458 g)) (codisjoint_zero_aux g), one_span_eq]
theorem opposite_aux_field : RFiltration.Opposite (ζ (aux38 g)) (ζ (field35 g 2)) :=
  h.opposite2 (.inl (aux458 g)) (.inr (atTop_field g 2)) (isCompl4 g)
theorem opposite_span (s : ZMod (p ^ (m + 1))) : RFiltration.Opposite (ζ (.span _ {ModP.absEqGt g 0 + s • ModP.absEqGt g 1})) (ζ (hyp g 0)) :=
  h.opposite2 (.inl (Submodule.fg_span_singleton _)) (.inr (atTop4 g 0)) (isCompl_span g s)
theorem pred_aux_field {N : Struct50 p m} (le : N ≤ aux38 g) : RFiltration.Pred64 (ζ (aux38 g)) (ζ (field35 g 2)) (ζ N) :=
  h.pred18 (aux458 g) (atTop_field g 2) (isCompl4 g) (.inl (aux372 (aux458 g) le)) (.inl le)
theorem pred_aux_field_zero : RFiltration.Pred64 (ζ (aux38 g)) (ζ (field35 g 2)) (ζ (hyp g 0)) :=
  h.pred11 (aux458 g) (atTop_field g 2) (isCompl4 g) (.inr (atTop4 g 0)) (.inr (field_le_zero g))

theorem nrm_zero_zeroFbar_eqZero_span_absEq_zero :
    nrm (zero7 p (zeroFbarOnePoint p) (eqZeroFbar (ζ (.span _ {ModP.absEqGt g 0})) (ζ (spanAbsEqZero g 1)) (ζ (.span _ {ModP.absEqGt g 1})))) ^ 2 ≤
      (8 * m + 5) * κ := by
  have opposite2 := opposite_span g h 0
  have pred5 := pred_aux_field g h (span_absEq_zero_add g 0)
  rw [zero_smul, add_zero] at opposite2 pred5
  rw [span_absEq_one_eq g h, ← nrm_aux_spanAbs_pow g h 1]
  exact pow_le_pow_left₀ (zero_le_nrm _)
    (nrm_zero_zeroFbar_eqZero_le_nrm (opposite_aux_field g h) pred5 (pred_aux_field g h (spanAbs_le_aux g 1)) (pred_aux_field_zero g h) opposite2) 2

theorem nrm_zero_zeroFbar_eqZero_spanAbs_zero_span :
    nrm (zero7 p (zeroFbarOnePoint p) (eqZeroFbar (ζ (spanAbsEqZero g 0)) (ζ (.span _ {ModP.absEqGt g 0 + ModP.absEqGt g 1})) (ζ (.span _ {ModP.absEqGt g 1})))) ^ 2 ≤
      (8 * m + 5) * κ := by
  have opposite2 := opposite_span g h 1
  have pred5 := pred_aux_field g h (span_absEq_zero_add g 1)
  rw [one_smul] at opposite2 pred5
  rw [span_absEq_one_eq g h, ← nrm_aux_spanAbs_pow g h 0]
  exact pow_le_pow_left₀ (zero_le_nrm _)
    (nrm_zero_zeroFbar_eqZero (opposite_aux_field g h) (pred_aux_field g h (spanAbs_le_aux g 0)) pred5 (pred_aux_field_zero g h) opposite2) 2

end CoreLib.JetTheory.NSAddEq2
