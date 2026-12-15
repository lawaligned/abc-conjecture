module

public import Arithmetic.CoreLib.ModP.PredAbsEqLowEqAnd
import Arithmetic.CoreLib.ModP.CoordIdxEvensSupported

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}
variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} {G : OmegaImpZMod W j}

namespace NSAbsEqEq
theorem struct59 {B : Struct4} {x : W.M.F} (hx : B.Supported x) : MetricCone.Struct39 (B.sub6 W) (B.top W) x :=
  MetricCone.Struct39.symm ((B.opposite2.eq_pred_iff x).1 (Struct4.pred_top_sub2 hx))

omit [W.IsDense] in
theorem eq_zero108 (B : Struct4) : B.sub6 W ⊞₂ B.top W = 0 := (eq70 _ _).trans B.opposite2

theorem sub_eq_sub11 {B : Struct4} {x x' : W.M.F} (hx : B.Supported x) (hx' : B.Supported x') (e : x ⊞₂ x' = B.top W) :
    (x' ⊞₂ B.sub6 W) ⊞₂ (x ⊞₂ B.sub6 W) = B.sub6 W := by
  have opposite2 := eq_zero108 (W := W) B
  rw [← Struct39.eq520 opposite2 (Struct39.box opposite2 (struct59 hx') (struct50 opposite2)) (struct59 hx), eq70 _ x,
    ← Struct39.eq520 opposite2 (struct59 hx) (struct59 hx'), e, B.opposite2, zero_eq10]

variable (h : Struct39 p η l) (hG : And3 D η l j G) (g : fn85 p j) (i : ℕ)
include h hG

theorem pred94 : ∀ᶠ n in atTop, RFiltration.Pred64 ((coordIdxPowAdd evens g i).top W) ((coordIdxPowAdd evens g i).sub6 W) (one8 G n) := by
  filter_upwards [one_eq_add_one h hG g i] with n hn
  have opposite2 := (coordIdxPowAdd evens g i).opposite2 (W := W)
  rw [hn, opposite2.eq_pred_iff]
  exact Struct39.box opposite2 (struct59 (coordIdx_evens_supported (inPolar_add_one_linForm h hG (mapRange_absEq_ne_zero g i)).2)).symm
    ((opposite2.eq_pred_iff _).1 (Struct4.pred58 (coordIdx_evens_pred_bigSum h hG g i _)))

theorem inner__one_coordIdx_evens : ∀ᶠ n in atTop, inner_ (one8 G n) ((coordIdxPowAdd evens g i).sub6 W) = -(j * logRatio η) ∧
    ∀ x, (coordIdxPowAdd evens g i).Supported x → inner_ (one8 G n) (x ⊞₂ (coordIdxPowAdd evens g i).sub6 W) = inner_ (one8 G n) x - j * logRatio η := by
  filter_upwards [pred94 h hG g i, inner__one_ofRV_linForm h hG (mapRange_absEq_ne_zero g i)] with n hn e
  have par := ((coordIdxPowAdd evens g i).opposite2.eq_pred_iff _).1 hn
  have e' : inner_ (one8 G n) ((coordIdxPowAdd evens g i).sub6 W) = -(j * logRatio η) := by
    rw [(coordIdx_evens_linForm_absEq g i).top, e] at par
    linarith
  exact ⟨e', fun x hx => by rw [Struct39.inner__add_inner__inner_ (eq_zero108 _) (struct59 hx) (MetricCone.Struct39.symm par), e', sub_eq_add_neg]⟩

theorem inner__one_divZ_linForm : ∀ᶠ n in atTop, inner_ (one8 G n) (divZCompDef D η l j (linFormEvensAbbrev (absEqGt g i))) = 0 :=
  (opposite_divZ_linForm_absEq h hG g i).2.mono fun _ hn => by rw [← one_bot_eq_one h hG, (hn _ bot_le).1]

theorem ofRVP_linForm_absEq_divZ : ofRVPDigitZero G (linFormEvensAbbrev (absEqGt g i)) ⊞₂ divZCompDef D η l j (linFormEvensAbbrev (absEqGt g i)) = (coordIdxPowAdd evens g i).top W := by
  rw [(coordIdx_evens_linForm_absEq g i).top, hG.ofRVP_divZ_eq_ofRV h (isUniform_linForm_absEq3 g i)]

theorem inner__add_one_linForm : inner_ (G.up (j + 1) (linFormEvensAbbrev (absEqGt g i))) (divZCompDef D η l j (linFormEvensAbbrev (absEqGt g i)) ⊞₂ (coordIdxPowAdd evens g i).sub6 W) =
    -(j * logRatio η) := by
  have par := struct59 (coordIdx_evens_supported (inPolar_add_one_linForm h hG (mapRange_absEq_ne_zero g i)).2)
  rw [Struct39.inner__add_inner__inner_ (eq_zero108 _) (struct59 (coordIdx_evens_supported (inPolar_divZ_linForm_and h hG (mapRange_absEq_ne_zero g i)).2)) par, inner__eq_inner_,
    (hG.inner__ofRVP_add_one h (isUniform_linForm_absEq3 g i)).2.1]
  rw [MetricCone.Struct39, (coordIdx_evens_linForm_absEq g i).top, inner__eq_inner_ _ (ofRV W _),
    (hG.bigSum_eq_gt_lt h j.le_succ).2.2.2.2.1 _ (isUniform_linForm_absEq3 g i)] at par
  linarith
end NSAbsEqEq

namespace FinSystemVecNe
variable (O : FinSystemVecNe D η l G) (h : Struct39 p η l) (hG : And3 D η l j G) {γ : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ)
open NSAbsEqEq
include h hG

theorem top_eq (g : fn85 p j) (i : ℕ) : O.eq53 ((coordIdxPowAdd evens g i).top W) =
    (O.G' (absEqGt g i) ⊞₂ O.Z.F 1 (mapRangePDigitZero (absEqGt g i))) ⊞₂ O.eq53 (divZCompDef D η l j (linFormEvensAbbrev (absEqGt g i))) := by
  have ha := mapRange_absEq_ne_zero g i
  rw [← O.ofRVP_linForm_eq_one h hG ha, ← ofRVP_linForm_absEq_divZ h hG]
  refine (O.T.dist_unit_eq_dist_and_unit_eq ?_).2
  filter_upwards [inner__one_ofRV_linForm h hG ha, inner__one_ofRVP_linForm h hG ha, inner__one_divZ_linForm h hG g i] with n e₁ e₂ e₃
  rw [ofRVP_linForm_absEq_divZ h hG, (coordIdx_evens_linForm_absEq g i).top, e₁, e₂, e₃, add_zero]

theorem coordIdx_evens_sub_eq_divZ_linForm_absEq (g : fn85 p j) (i : ℕ) : O.eq53 ((coordIdxPowAdd evens g i).sub6 W) =
    O.eq53 (divZCompDef D η l j (linFormEvensAbbrev (absEqGt g i)) ⊞₂ (coordIdxPowAdd evens g i).sub6 W) ⊞₂ O.eq53 (ofRVPDigitZero G (linFormEvensAbbrev (absEqGt g i)) ⊞₂ (coordIdxPowAdd evens g i).sub6 W) := by
  have ha := mapRange_absEq_ne_zero g i
  have hf := coordIdx_evens_supported (inPolar_ofRVP_linForm_and h hG ha).2
  have hC := coordIdx_evens_supported (inPolar_divZ_linForm_and h hG ha).2
  have e := sub_eq_sub11 hf hC (ofRVP_linForm_absEq_divZ h hG g i)
  refine (congrArg _ e.symm).trans (O.T.dist_unit_eq_dist_and_unit_eq ?_).2
  filter_upwards [inner__one_coordIdx_evens h hG g i, inner__one_ofRVP_linForm h hG ha, inner__one_divZ_linForm h hG g i] with n e₁ e₂ e₃
  rw [e, e₁.1, e₁.2 _ hf, e₁.2 _ hC, e₂, e₃]
  ring

theorem divZ_linForm_absEq_one (i : ℕ) : O.eq53 (divZCompDef D η l j (linFormEvensAbbrev (absEqGt 1 i)) ⊞₂ (coordIdxPowAdd evens (1 : fn85 p j) i).sub6 W) =
    O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.lowEqGt 1 i := by
  have ha := mapRange_absEq_ne_zero (1 : fn85 p j) i
  have hf := inPolar_ofRVP_linForm_and h hG ha
  have hC := inPolar_divZ_linForm_and h hG ha
  obtain ⟨-, hN, hon, -⟩ := aux6 ⟨hf.1, coordIdx_evens_supported hf.2⟩ ⟨hC.1, coordIdx_evens_supported hC.2⟩ (ofRVP_linForm_absEq_divZ h hG 1 i)
  have h6 := inner__add_one_linForm h hG 1 i
  have h8 : ∀ᶠ n in atTop, inner_ (one8 G n) (divZCompDef D η l j (linFormEvensAbbrev (absEqGt 1 i)) ⊞₂ (coordIdxPowAdd evens (1 : fn85 p j) i).sub6 W) =
      -(j * logRatio η) := by
    filter_upwards [inner__one_coordIdx_evens h hG 1 i, inner__one_divZ_linForm h hG 1 i] with n e₁ e₂
    rw [e₁.2 _ (coordIdx_evens_supported hC.2), e₂, zero_sub]
  have mulAddPowAddOne : existsLeImp D η l G (Finsupp.lapply i) =
      G.up (j + 1) (linFormEvensAbbrev (absEqGt 1 i)) ⊞₂ (divZCompDef D η l j (linFormEvensAbbrev (absEqGt 1 i)) ⊞₂ (coordIdxPowAdd evens (1 : fn85 p j) i).sub6 W) := existsLe_lapply_eq_add h hG i
  generalize divZCompDef D η l j (linFormEvensAbbrev (absEqGt 1 i)) ⊞₂ (coordIdxPowAdd evens (1 : fn85 p j) i).sub6 W = v at *
  obtain ⟨iso, add⟩ := O.T.dist_unit_eq_dist_and_unit_eq (u := G.up (j + 1) (linFormEvensAbbrev (absEqGt 1 i))) (u' := v) (by
    filter_upwards [inner__one_existsLe_eq h hG (isFinCovec_lapply i), inner__one_add_one h hG ha, h8] with n e₁ e₂ e₃
    rw [← mulAddPowAddOne, e₁, e₂, e₃, add_neg_cancel])
  have opposite2 := O.opposite_absEq_lowEq h hG 1 i
  have h₁ : inner_ (O.eq53 v) (O.G' (absEqGt 1 i)) = -(j * logRatio η) := by
    rw [inner__eq_inner_, inner_, O.nrm_eq_nrm4, O.nrm_eq_nrm4, iso]
    exact h6
  have h₂ : j * logRatio η ≤ inner_ (O.eq53 v) (O.lowEqGt 1 i) := O.le_inner__lowEq h hG 1 i (h8.mono fun n hn => by
    rw [hn, inner__eq_inner_, inner__eq_zero20 hN hon (coordIdx_evens_pred_bigSum h hG 1 i _), zero_sub, neg_neg])
  have par : MetricCone.Struct39 (O.G' (absEqGt 1 i)) (O.lowEqGt 1 i) (O.eq53 v) := le_antisymm (opposite2.inner__inner__le _) (by linarith)
  rw [O.isFinCovecImpOne _ (isFinCovec_lapply i), mulAddPowAddOne, add, eq70 _ (O.T.eq53.unit2 v)]
  exact (Struct39.aux340 opposite2 par).symm

include hγ
theorem totalOf_eq_one (i i' : ℕ) :
    inner_ (O.eq53 ((coordIdxPowAdd evens (1 : fn85 p j) i).top W)) (O.Z.F γ (Finsupp.single i' 1)) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    inner_ (O.eq53 ((coordIdxPowAdd evens (1 : fn85 p j) i).sub6 W)) (O.Z.F γ (Finsupp.single i' 1)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have ha := mapRange_absEq_ne_zero (1 : fn85 p j) i
  have hd : (Finsupp.single i' 1 : Vec p) ≠ 0 := by simp
  have one : AdmissibleWt p 1 := AdmissibleWt.const 1
  have neImpImp := (opposite_divZ_linForm_absEq h hG 1 i).2
  have h8 : inner_ (O.Z.F γ (Finsupp.single i' 1)) (O.Z.F 1 (mapRangePDigitZero (absEqGt (1 : fn85 p j) i))) =
      if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    rw [absEq_one_eq, mapRange_basisVec_vecPow_eq_single_one]
    split_ifs with e
    · simp [e, O.Z.inner__eq3 hγ one hd]
    · exact O.Z.inner__eq_zero13 hγ one (linearIndependent_zMod_single_one_vec_single (Ne.symm e))
  have mulAddPowAddOne : inner_ (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) =
      -if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    split_ifs with e
    · rw [O.Z.inner__eq_sub hγ one (isFinCovec_lapply i) (by simp [e])]
      simp
    · rw [O.Z.inner__eq_zero17 hγ one (isFinCovec_lapply i) hd (by simp [e]), neg_zero]
  have h6 := ((O.isFin3 h hG ha).field44 hγ).1 _ hd
  have h9 := (O.pred_absEq_lowEq_and h hG hγ 1 i hd).2
  have x2 := O.zero_le_inner_5 h hG hγ (coordIdx_evens_supported (inPolar_divZ_linForm_and h hG ha).2) (neImpImp.mono fun _ hn finOptionFin hB => (hn finOptionFin hB).1) hd
  have pf := O.zero_le_inner_5 h hG hγ ((zeroZero_abs_supported_and _).1.box _ (coordIdx_evens_supported (inPolar_ofRVP_linForm_and h hG ha).2) _ (Struct4.supported_top _).2)
    (neImpImp.mono fun _ hn finOptionFin hB => (hn finOptionFin hB).2) hd
  have le := (O.T.pred_unit_low (coordIdxPowAdd evens (1 : fn85 p j) i).opposite2 (pred94 h hG 1 i)).1.inner__inner__le (O.Z.F γ (Finsupp.single i' 1))
  have top := O.top_eq h hG 1 i
  have neg := O.coordIdx_evens_sub_eq_divZ_linForm_absEq h hG 1 i
  rw [O.divZ_linForm_absEq_one h hG] at neg
  rw [inner__eq_inner_] at h6 h9
  generalize O.Z.F γ (Finsupp.single i' 1) = z at *
  have t₁ := inner__add_inner__inner_ z (O.G' (absEqGt 1 i)) (O.Z.F 1 (mapRangePDigitZero (absEqGt (1 : fn85 p j) i)))
  have t₂ := (inner__add_inner__inner_ z _ _).trans_eq (congrArg (inner_ z) top.symm)
  have n₁ := inner__add_inner__inner_ z (O.Z.H 1 (Finsupp.lapply i)) (O.lowEqGt 1 i)
  have n₂ := (inner__add_inner__inner_ z _ _).trans_eq (congrArg (inner_ z) neg.symm)
  rw [inner__eq_inner_ _ z, inner__eq_inner_ _ z]
  constructor <;> linarith

theorem totalOf (g : fn85 p j) (i i' : ℕ) :
    inner_ (O.eq53 ((coordIdxPowAdd evens g i).top W)) (O.Z.F γ (mapRangePDigitZero (absEqGt g i'))) = (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    inner_ (O.eq53 ((coordIdxPowAdd evens g i).sub6 W)) (O.Z.F γ (mapRangePDigitZero (absEqGt g i'))) = -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have fn170 : coordIdxPowAdd evens g i = (coordIdxPowAdd evens (1 : fn85 p j) i).move (fn258 _ evens g) := by simp [coordIdxPowAdd, Struct4.move]
  obtain ⟨top, neg⟩ := Struct4.move_top_eq_smul (W := W) (fn258 _ evens g) (coordIdxPowAdd evens (1 : fn85 p j) i)
  have act := O.aux68 h hG hγ g (mapRange_absEq_ne_zero 1 i')
  rw [absEq_one_eq, mapRange_basisVec_vecPow_eq_single_one] at act
  rw [fn170, top, neg, ← theoremUnit_unit_eq_evens, ← theoremUnit_unit_eq_evens, eq53, eq53, ← O.T.unit_eq_unit3, ← O.T.unit_eq_unit3, ← act, inner__unit_eq_inner_2, inner__unit_eq_inner_2]
  exact O.totalOf_eq_one h hG hγ i i'
end FinSystemVecNe

end CoreLib.ModP
