module

public import Arithmetic.CoreLib.NSAbsFinEq.IsUniform2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq.NSAux19
variable {R : UltrafilterFilterLeAtTopImp}

theorem aux144 {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.comapEqGtOneDef, q p) :
    ∀ᶠ i in (R.U : Filter ℕ), ∃ P, q (i, P) := by
  by_contra none
  obtain ⟨p, hp, hp'⟩ := (h.and (R.tendsto_comapEq_filter.eventually (Ultrafilter.eventually_not.2 none))).exists
  exact hp' ⟨p.2, hp⟩

theorem isUniform13 {σ : Type} [Fintype σ] (d d' : DecidableEq σ) {Z : σ → impOmegaImp} {E}
    (h : @UltrafilterFilterLeAtTopImp.IsUniformEqGtAnd R σ _ d Z E) : @UltrafilterFilterLeAtTopImp.IsUniformEqGtAnd R σ _ d' Z E :=
  Subsingleton.elim d d' ▸ h

theorem tendsto_eq_gt_log_pow :
    Tendsto (fun p : ℕ × Nat.Primes => Real.log ((p.2 : ℕ) ^ R.n : ℕ) / R.J p.1) R.comapEqGtOneDef (𝓝 0) := by
  have tendstoAtTop := UltrafilterFilterLeAtTopImp.tendsto_filter_atTop.comp R.tendsto_comapEq_filter
  have sq := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendstoAtTop
  refine squeeze_zero' ?_ ?_ sq
  · filter_upwards [tendstoAtTop.eventually_ge_atTop 0] with p hp using div_nonneg (Real.log_natCast_nonneg _) hp
  · filter_upwards [tendstoAtTop.eventually_ge_atTop 1, NSPred7.one_mul_pow_le (R := R)] with p hp hle
    have pos : (0 : ℝ) < ((p.2 : ℕ) ^ R.n : ℕ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    refine div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp pos).2 (le_trans ?_ hle)) (zero_le_one.trans hp)
    exact le_mul_of_one_le_left pos.le hp

theorem tendsto_eq_gt11 {D : ∀ p : ℕ × Nat.Primes, Omega → ZMod ((p.2 : ℕ) ^ R.n)} (l : ∀ᶠ p in R.comapEqGtOneDef, Loc (D p))
    (h : (fun p => prOf fun ω => D p ω ≠ 0) =O[R.comapEqGtOneDef] fun p => 1 / R.J p.1) :
    Tendsto (fun p => ModP.H (D p)) R.comapEqGtOneDef (𝓝 0) := by
  have small : Tendsto (fun p => prOf fun ω => D p ω ≠ 0) R.comapEqGtOneDef (𝓝 0) :=
    h.trans_tendsto (tendsto_const_nhds.div_atTop (UltrafilterFilterLeAtTopImp.tendsto_filter_atTop.comp R.tendsto_comapEq_filter))
  have binary := (Real.binEntropy_continuous.tendsto' 0 0 Real.binEntropy_zero).comp small
  have count : Tendsto (fun p => (prOf fun ω => D p ω ≠ 0) * Real.log ((p.2 : ℕ) ^ R.n : ℕ)) R.comapEqGtOneDef (𝓝 0) :=
    (h.mul (isBigO_refl _ _)).trans_tendsto (tendsto_eq_gt_log_pow.congr fun p => (one_div_mul_eq_div _ _).symm)
  refine squeeze_zero' (.of_forall fun p => ModP.zero_le24 _) (l.mono fun p hp => ?_) (by simpa using binary.add count)
  simpa [ZMod.card] using ModP.le_binEntropy_prOf_eq hp 0

theorem tendsto_eq_gt_eq_gt_sub_comapEq {Z : Unit → impOmegaImp} {E E'} (h : R.IsUniformEqGtAnd Z E) (h' : R.IsUniformEqGtAnd Z E') :
    Tendsto (fun p => ModP.H fun ω => E p () ω - E' p () ω) R.comapEqGtOneDef (𝓝 0) := by
  refine tendsto_eq_gt11 ((h.1.and h'.1).mono fun p hp => (hp.1.1.paired hp.2.1).comp fun c => c.1 () - c.2 ()) ?_
  refine NSPred7.eq170 (h.2.add h'.2) (fun _ => NSPred7.zero_le_prOf2 _) (.of_forall fun p => ?_)
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_contra agree
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at agree
  exact hω (by rw [agree.1, agree.2, sub_self])

end CoreLib.NSAbsFinEq.NSAux19
