module

public import Arithmetic.CoreLib.NSAbsFinEq.EqGtDivLamPow
import Arithmetic.CoreLib.NSAbsFinEq.AbsOneDivLam
import Arithmetic.CoreLib.NSAbsFinEq.IntegralInAux

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSMemAbsEq
open NSAbsDivLam

variable {R : UltrafilterFilterLeAtTopImp} {S : ImpImp5 R} {T : ℕ → Struct62 S.A}

private theorem tendsto_eq_gt_dist2 (p q : fn153 S T) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (separationQuotientBddExistsNamespace.mk p) (separationQuotientBddExistsNamespace.mk q))) :=
  (separationQuotientBddExistsNamespace.tendsto_eq_gt_dist2 p q).congr fun i => abs_one_div_lam S i _

private theorem aux421 (x : S.X) : ∃ y : bddExistsEqGt S, S.Struct41 y.val x.1 ∧ x.1 = separationQuotientBddExistsNamespace.mk y := by
  obtain ⟨adm, b, e⟩ := S.struct_rep_one x
  exact ⟨⟨_, b⟩, ⟨adm, b, e⟩, e⟩

private theorem one_eq_and_smul (g : ProjectiveVarieties) (x : S.X) :
    ∃ y y' : bddExistsEqGt S, x.1 = separationQuotientBddExistsNamespace.mk y ∧ (g • x).1 = separationQuotientBddExistsNamespace.mk y' ∧ ∀ i, y'.val i = g i • y.val i := by
  obtain ⟨y, rep, e⟩ := aux421 x
  obtain ⟨-, b, e'⟩ := (rep.eqEq9 g).1
  exact ⟨y, ⟨_, b⟩, e, e', fun _ => rfl⟩

private theorem tendsto_eq_gt_inner__average_div_lam {x z : S.eqEq23} {y y'} (h : S.Struct41 y x) (h' : S.Struct41 y' z) :
    Tendsto (fun i => MetricCone.inner_ (y i).average2 (y' i).average2 / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (MetricCone.inner_ x z)) := by
  have lim := (h.tendsto_eq_gt_inner__inner_ h').sub (h.1.mean.tendsto_div_nhds_zero.mul h'.1.mean.tendsto_div_nhds_zero)
  rw [zero_mul, sub_zero] at lim
  refine lim.congr fun i => ?_
  rw [RFiltration.inner__average_eq_inner_ (totalOf_eq_one S.A), sub_div, div_mul_div_comm, ← sq]

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).Struct52)
include H

private theorem theoremExists_smul_one_eq (g : ProjectiveVarieties) (x : S.X) : theoremExistsFilter H (g • x).1 = g • theoremExistsFilter H x.1 := by
  obtain ⟨y, y', e, e', hy⟩ := one_eq_and_smul g x
  rw [e, e', theoremExists_eq_eqGt, theoremExists_eq_eqGt, smul_eq9]
  exact separationQuotientBddExistsNamespace.eq136 (H.mono fun i hi => (congrArg (T i).ν (hy i)).trans (hi.smulEqSmul2 _ _))

private theorem dist_theoremExists_one_theoremExists (x : S.X) : dist (theoremExistsFilter H x.1) (theoremExistsFilter H 0) = MetricCone.nrm x.1 := by
  obtain ⟨y, rep, e⟩ := aux421 x
  refine tendsto_nhds_unique ?_ rep.tendsto_eq_gt_nrm2.2.1
  rw [e, theoremExists_eq_eqGt, theoremExists_zero_eq_eqEq]
  exact (tendsto_eq_gt_dist2 _ _).congr' (H.mono fun i hi => congrArg (· / _) (hi.distEq _))

private theorem memIcc3 (x : S.eqEq23) : Convexity.MemIccZeroOneSub (eqGtDivLamPow x : ZeroEq S T → ℝ) := fun p q t ht => by
  obtain ⟨y, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient x
  obtain ⟨p, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient p
  obtain ⟨q, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient q
  obtain ⟨m, hm⟩ := separationQuotientBddExistsNamespace.aux329 p q ht
  rw [separationQuotientBddExistsNamespace.geodPt_eq p q m ht hm]
  refine le_of_tendsto_of_tendsto (((tendsto_eq_gt_div14 H y p).const_mul _).add ((tendsto_eq_gt_div14 H y q).const_mul _))
    (tendsto_eq_gt_div14 H y m) (H.mono fun i hi => ?_)
  simp only [← mul_div_assoc, ← add_div, hm]
  exact div_le_div_of_nonneg_right (hi.memIcc _ _ _ t ht) (sq_nonneg _)

private theorem zero_eq_zero22 (x : S.eqEq23) : eqGtDivLamPow x (theoremExistsFilter H 0) = 0 := by
  obtain ⟨y, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient x
  rw [theoremExists_zero_eq_eqEq]
  refine tendsto_nhds_unique (tendsto_eq_gt_div14 H y _) (tendsto_const_nhds.congr' (H.mono fun i hi => ?_))
  simp only [fn153.eqEq16, hi.eqZero, zero_div]

private theorem eq_smul_eq (t : ℝ≥0) (x : S.eqEq23) (p : ZeroEq S T) : eqGtDivLamPow (t • x) p = t * eqGtDivLamPow x p := by
  obtain ⟨y, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient x
  obtain ⟨p, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient p
  rw [separationQuotientBddExistsNamespace.smul_eq9]
  refine tendsto_nhds_unique (tendsto_eq_gt_div14 H _ p) (((tendsto_eq_gt_div14 H y p).const_mul _).congr' (H.mono fun i hi => ?_))
  simp only [separationQuotientBddExistsNamespace.eqGtSmul, hi.smulEq, mul_div_assoc]

private theorem eqGt_smul_one_smul (g : ProjectiveVarieties) (x : S.X) (p : ZeroEq S T) : eqGtDivLamPow (g • x).1 (g • p) = eqGtDivLamPow x.1 p := by
  obtain ⟨y, y', e, e', hy⟩ := one_eq_and_smul g x
  obtain ⟨p, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient p
  rw [e, e', smul_eq9]
  refine tendsto_nhds_unique (tendsto_eq_gt_div14 H _ _) ((tendsto_eq_gt_div14 H y p).congr' (H.mono fun i hi => ?_))
  simp only [fn153.eqEq9, hy, hi.smul3]

private theorem sub12 (x z : S.eqEq23) (p q : ZeroEq S T) :
    (eqGtDivLamPow x p - eqGtDivLamPow z p) - (eqGtDivLamPow x q - eqGtDivLamPow z q) ≤ dist x z * dist p q := by
  obtain ⟨y, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient x
  obtain ⟨y', rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient z
  obtain ⟨p, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient p
  obtain ⟨q, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient q
  refine le_of_tendsto_of_tendsto (((tendsto_eq_gt_div14 H y p).sub (tendsto_eq_gt_div14 H y' p)).sub
    ((tendsto_eq_gt_div14 H y q).sub (tendsto_eq_gt_div14 H y' q))) ((separationQuotientBddExistsNamespace.tendsto_eq_gt_dist2 y y').mul (tendsto_eq_gt_dist2 p q))
    (H.mono fun i hi => ?_)
  simp only [← sub_div, abs_one_div_lam, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (hi.sub8 _ _ _ _) (sq_nonneg _)

private theorem inner__one_le_eqGt (x z : S.X) : MetricCone.inner_ x.1 z.1 ≤ eqGtDivLamPow x.1 (theoremExistsFilter H z.1) := by
  obtain ⟨y, rep, e⟩ := aux421 x
  obtain ⟨y', x2, e'⟩ := aux421 z
  refine le_of_tendsto_of_tendsto (tendsto_eq_gt_inner__average_div_lam rep x2) (b := R.U) (g := fun i =>
    (T i).b (y.val i) ((T i).ν (y'.val i)) / (S.lam i : ℝ) ^ 2) ?_ (H.mono fun i hi => ?_)
  · rw [e, e', theoremExists_eq_eqGt]
    exact tendsto_eq_gt_div14 H y (eqGtTheoremTheoremExistsEq H y')
  · exact div_le_div_of_nonneg_right (hi.inner_Le _ _) (sq_nonneg _)

private theorem dist_pow_le_dist_pow (x : S.eqEq23) (p : ZeroEq S T) :
    dist p (theoremExistsFilter H x) ^ 2 ≤ dist p (theoremExistsFilter H 0) ^ 2 + MetricCone.nrm x ^ 2 - 2 * eqGtDivLamPow x p := by
  obtain ⟨y, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient x
  obtain ⟨p, rfl⟩ := separationQuotientBddExistsNamespace.surjective_bddExists_imp_separationQuotient p
  rw [theoremExists_eq_eqGt, theoremExists_zero_eq_eqEq]
  refine le_of_tendsto_of_tendsto ((tendsto_eq_gt_dist2 p _).pow 2) ((((tendsto_eq_gt_dist2 p fn153.eqEq16).pow 2).add
    ((separationQuotientBddExistsNamespace.tendsto_eq_gt_nrm2 y).pow 2)).sub ((tendsto_eq_gt_div14 H y p).const_mul 2)) (H.mono fun i hi => ?_)
  simp only [abs_one_div_lam, div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (hi.distPowLeDistPow _ _) (sq_nonneg _)

theorem eqZero_struct : (eqZeroEqEq H).Struct52 where
  smulEqSmul2 := theoremExists_smul_one_eq H
  distLeDist x y := ((eq_of_exists_eqEq H).choose_spec.1.dist_le_mul x.1 y.1).trans_eq (one_mul _)
  distEq := dist_theoremExists_one_theoremExists H
  memIcc x := memIcc3 H x.1
  eqZero x := zero_eq_zero22 H x.1
  smulEq t x := eq_smul_eq H t x.1
  smul3 := eqGt_smul_one_smul H
  sub8 x y := sub12 H x.1 y.1
  inner_Le := inner__one_le_eqGt H
  distPowLeDistPow x := dist_pow_le_dist_pow H x.1

end CoreLib.NSAbsFinEq.NSMemAbsEq
