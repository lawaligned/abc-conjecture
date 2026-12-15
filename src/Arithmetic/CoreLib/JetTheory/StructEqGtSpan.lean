module
public import Arithmetic.CoreLib.JetTheory.ReflTransGen
public import Arithmetic.CoreLib.JetTheory.IsProbabilityMeasureAndMapEqAnd

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone ModP
variable {p m : ℕ} [Fact p.Prime] {M : FinSystem.{0} (Fbar p)} {κ : ℝ} {ζ : Struct50 p m → M.F} {A A' N N' : Struct50 p m}

namespace MassTotalOfEq
variable (h : MassTotalOfEq m κ ζ)
include h

theorem opposite2 (hA : OrAtTopDef A) (hA' : OrAtTopDef A') (c : IsCompl A A') : RFiltration.Opposite (ζ A) (ζ A') := by
  rw [RFiltration.Opposite, h.mod A A' hA hA', c.sup_eq_top, c.inf_eq_bot, h.top, h.bot, zero_eq]

theorem pred5 (hA : A.FG) (hA' : AtTopBasisVecMem A') (c : IsCompl A A') (hN : OrAtTopDef N) (e : N = N ⊓ A ⊔ N ⊓ A') :
    RFiltration.Pred64 (ζ A) (ζ A') (ζ N) := by
  refine ((h.opposite2 (.inl hA) (.inr hA') c).eq_pred_iff _).2 ?_
  obtain ⟨e₁, e₂⟩ := logbRel_eq_logbRel_bot c e
  rcases hN with hN | hN
  · rw [h.structImpInner_ N A hN hA, h.inner_2 N A' hN hA', e₁, add_neg_cancel]
  · rw [inner__eq_inner_, h.inner_2 A N hA hN, h.field168 N A' hN hA', e₂, neg_add_cancel]

theorem pred18 (hA : A.FG) (hA' : AtTopBasisVecMem A') (c : IsCompl A A') (hN : OrAtTopDef N) (e : N ≤ A ∨ N ≤ A') :
    RFiltration.Pred64 (ζ A) (ζ A') (ζ N) := by
  refine h.pred5 hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  exact e.elim (fun e => le_sup_of_le_left (le_inf le_rfl e)) fun e => le_sup_of_le_right (le_inf le_rfl e)

theorem pred11 (hA : A.FG) (hA' : AtTopBasisVecMem A') (c : IsCompl A A') (hN : OrAtTopDef N) (e : A ≤ N ∨ A' ≤ N) :
    RFiltration.Pred64 (ζ A) (ζ A') (ζ N) := by
  refine h.pred5 hA hA' c hN ?_
  rcases e with e | e
  · rw [inf_eq_right.2 e, inf_comm, ← sup_inf_assoc_of_le _ e, c.sup_eq_top, top_inf_eq]
  · rw [inf_eq_right.2 e, sup_comm, inf_comm, ← sup_inf_assoc_of_le _ e, c.symm.sup_eq_top, top_inf_eq]

theorem eq224 (hN : OrAtTopDef N) (hN' : OrAtTopDef N') (e : Disjoint N N') : ζ N ⊞₂ ζ N' = ζ (N ⊔ N') := by
  rw [h.mod N N' hN hN', e.eq_bot, h.bot, zero_eq]

theorem eq360 (hN : OrAtTopDef N) (hN' : OrAtTopDef N') (e : Codisjoint N N') : ζ N ⊞₂ ζ N' = ζ (N ⊓ N') := by
  rw [h.mod N N' hN hN', e.eq_top, h.top, eq70, zero_eq]

theorem nrm_pow_eq_mul_logbRel_bot (hN : N.FG) : nrm (ζ N) ^ 2 = κ * logbRelIndexToAddSubgroup N ⊥ := by
  rw [← inner__eq_nrm_pow2, h.structImpInner_ N N hN hN, inf_idem]

theorem struct_eq_gt_span (g : fn85 p m) : RFiltration.Struct48 (fun l => ζ (.span _ {ModP.absEqGt g l})) fun l => ζ (hyp g l) where
  opposite2 l := h.opposite2 (.inl (Submodule.fg_span_singleton _)) (.inr (atTop4 g l)) (isCompl_span_absEq g l)
  pred5 l l' := by
    have k := fun {N} => h.pred18 (N := N) (Submodule.fg_span_singleton _) (atTop4 g l) (isCompl_span_absEq g l)
    have k' := fun {N} => h.pred11 (N := N) (Submodule.fg_span_singleton _) (atTop4 g l) (isCompl_span_absEq g l)
    rcases eq_or_ne l l' with rfl | ne
    · exact ⟨k (.inl (Submodule.fg_span_singleton _)) (.inl le_rfl), k (.inr (atTop4 g l)) (.inr le_rfl)⟩
    · exact ⟨k (.inl (Submodule.fg_span_singleton _)) (.inr (Submodule.span_mono (by
          rintro _ rfl; exact ⟨l', ne.symm, rfl⟩))),
        k' (.inr (atTop4 g l')) (.inl (Submodule.span_mono (by rintro _ rfl; exact ⟨l, ne, rfl⟩)))⟩
end MassTotalOfEq

namespace MassTotal
variable (h : MassTotal m κ ζ)
include h

theorem pred64 (hN : OrAtTopDef N) : Pred14 (ζ N) :=
  let ⟨g, hg⟩ := hN.aux238
  h.normal g _ (.gen ⟨N, hg, rfl⟩)

theorem eq49 (hN : OrAtTopDef N) (h0 : ζ N ≠ 0) (a : ℝ) : (ζ N).lawOn {a} = 0 := (h.pred64 hN).eq49 h0 a
end MassTotal

end CoreLib.JetTheory
