module

public import Arithmetic.CoreLib.ModP.FinSystemVecNe
import Arithmetic.CoreLib.ModP.CoordIdxEvensSupported

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}
variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} {G : OmegaImpZMod W j}

namespace FinSystemVecNe
variable (O : FinSystemVecNe D η l G) (h : Struct39 p η l) (hG : And3 D η l j G) {γ : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ)
open NSAbsEqEq

omit [W.IsDense] in
theorem nrm_eq_nrm4 (u : W.M.F) : nrm (O.eq53 u) = nrm u := (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ u u).2
omit [W.IsDense] in
theorem inner__le_inner_5 (u u' : W.M.F) : inner_ u u' ≤ inner_ (O.eq53 u) (O.eq53 u') := (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ u u').1

include h hG
theorem zero_le_inner__one {d : Vec p} (hd : d ≠ 0) {u : W.M.F}
    (hu : ∀ᶠ n in atTop, inner_ (one8 G n) u ≤ inner_ (one9 G (Submodule.span (ZMod p) {d}) n) u) :
    0 ≤ inner_ (O.eq53 u) (O.Z.F 1 d) := by
  rw [O.vecNeZero d hd, inner__eq_inner_]
  exact O.T.le_inner__low_unit (and_one_span_zMod h hG d) u (hu.mono fun _ => sub_nonneg.2)

theorem nrm_one_pow_eq {d : Vec p} (hd : d ≠ 0) : nrm (O.Z.F 1 d) ^ 2 = Real.log p := by
  rw [O.vecNeZero d hd, O.T.nrm_eq (and_one_span_zMod h hG d) (r := √(Real.log p)), Real.sq_sqrt (Real.log_natCast_nonneg p)]
  filter_upwards [span_zMod_le_firstCoords2 d] with n hn
  rw [← Real.sqrt_sq dist_nonneg, dist_pow_eq_pow_add, nrm_one_span_zMod h hG hd hn, ← inner__eq_nrm_pow2, inner__one_eq_mul h hG, inner__eq_inner_, inner__one_finOption_eq_mul_logRatio h hG hn]
  congr 1
  ring

theorem real_univ_eq_log : O.Z.m.real Set.univ = Real.log p := by
  have hd : (Finsupp.single 0 1 : Vec p) ≠ 0 := by simp
  have := O.Z.inner__eq3 (γ := 1) (γ' := 1) (AdmissibleWt.const 1) (AdmissibleWt.const 1) hd
  rw [inner__eq_nrm_pow2, O.nrm_one_pow_eq h hG hd] at this
  simp [this]

theorem isFin3 {a : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) : O.Z.IsFinCovecImpNe (O.G' a) := by
  refine O.Z.isFin4 (fun d hd => O.zero_le_inner__one h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [span_zMod_le_firstCoords2 d, support_subset_range a, inner__one_add_one h hG ha] with n hn ha' e
    rw [e, inner__one_finOption_add h hG hn ha ha']
  · obtain ⟨n, hn, ha'⟩ := ((IsFinCovec.single_one_eq_zero_of_atTop_le hφ).and (support_subset_range a)).exists
    have one : carrierEqAbsAtTopSingle.Within (1 : fn85 p j) n :=
      ⟨fun _ _ => rfl, fun k hk => Finsupp.support_single_subset.trans (by simpa using hk)⟩
    obtain ⟨opposite2, -, -, -, pred5⟩ := pred_oneFirst_bigSum_add h hG one
    have e := (opposite2.eq_pred_iff _).1 (pred5 a ha ha')
    have e₁ : inner_ (G.up (j + 1) (linFormEvensAbbrev a)) (oneFirstCoordsDef G n) = j * logRatio η := by rw [inner__eq_inner_, oneFirstCoordsDef, inner__one_finOption_add h hG le_rfl ha ha']
    have e₂ : inner_ (G.up (j + 1) (linFormEvensAbbrev a)) (one9 G (LinearMap.ker φ ⊓ firstCoords p n) n) = j * logRatio η := by
      rw [inner__eq_inner_, inner__one_finOption_add h hG inf_le_right ha ha']
    rw [O.isFinCovecImpOne φ hφ, existsLe_eq_kerFirst_one h hG hφ hn]
    refine le_trans (le_trans ?_ (inner__add_inner__inner_ _ _ _)) (O.inner__le_inner_5 _ _)
    linarith

theorem isFin2 {y : W.M.F} (hy : ExistsSupportedInAndCoordIdxPow p j y) : O.Z.IsFinCovecImpNe (O.eq53 y) := by
  obtain ⟨I, hI, hn⟩ := hy
  have field101 : ∀ s : Finset ℕ, Disjoint (s.image fun i => coordIdx (p ^ (j + 1)) (evens i)) I := fun s => by
    rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hn _
  have zero : ∀ n, ∀ finOptionFin ≤ firstCoords p n, inner_ (one9 G finOptionFin n) y = 0 := fun n finOptionFin hB =>
    inner__eq_zero22 (field101 _) (zero_le_inner__one_of_inPolar_one h hG hB).1 ((zero_le_inner__one_of_inPolar_one h hG hB).2.1.supportedIn5 (dependsOn_coordsOn_set_coordIdx _)) hI
  refine O.Z.isFin4 (fun d hd => O.zero_le_inner__one h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [span_zMod_le_firstCoords2 d] with n hn
    rw [← one_bot_eq_one h hG, zero n _ hn, zero n _ bot_le]
  · obtain ⟨n, hn⟩ := (IsFinCovec.single_one_eq_zero_of_atTop_le hφ).exists
    have on := (supportedIn_image_eq_gt h hG hφ).2 (Finset.range n) fun i hi => hn i (by simpa using hi)
    rw [O.isFinCovecImpOne φ hφ, inner__eq_inner_]
    exact (inner__eq_zero22 (field101 _) (supportedIn_image_eq_gt h hG hφ).1 on hI).ge.trans (O.inner__le_inner_5 _ _)

theorem opposite_absEq_lowEq (g : fn85 p j) (i : ℕ) : RFiltration.Opposite (O.G' (absEqGt g i)) (O.lowEqGt g i) := by
  have hG' := inPolar_add_one_linForm h hG (mapRange_absEq_ne_zero g i)
  have a4 : And2 (one8 G) (one8 G) := (and_eq_gt (one8 G) 0).congr (Eventually.of_forall fun _ => zero_eq10 _)
  have e : ∀ᶠ n in atTop, one8 G n = bigSumEqGt G g ((Finset.range n).erase i) ⊞₂ G.up (j + 1) (linFormEvensAbbrev (absEqGt g i)) :=
    (one_eq_add_one h hG g i).mono fun _ hn => hn.trans (eq70 _ _)
  rw [RFiltration.Opposite, eq70, lowEqGt, O.T.low_unit_eq_low (and_one_eq_gt h hG g i) (a4.congr e), ← O.T.low_eq_low2 a4 e,
    O.T.low_eq_zero]
  refine e.mono fun n hn => ?_
  rw [hn]
  exact (zeroMem_abs_exists_ge (bigSumEqGt G g ((Finset.range n).erase i)) (G.up (j + 1) (linFormEvensAbbrev (absEqGt g i)))).add _ ⟨1, 0, by simp⟩ _
    ⟨0, 1, by simp⟩ _ ⟨1, 1, by simp⟩

theorem le_inner__lowEq (g : fn85 p j) (i : ℕ) {u : W.M.F} {r : ℝ}
    (hu : ∀ᶠ n in atTop, r ≤ inner_ (bigSumEqGt G g ((Finset.range n).erase i)) u - inner_ (one8 G n) u) :
    r ≤ inner_ (O.eq53 u) (O.lowEqGt g i) := by
  rw [inner__eq_inner_]
  exact O.T.le_inner__low_unit (and_one_eq_gt h hG g i) u hu

theorem pred_absEq_lowEq_and_of_opposite_absEq (g : fn85 p j) (i : ℕ) : RFiltration.Opposite (O.G' (absEqGt g i)) (O.lowEqGt g i) ∧
    ∀ u, (coordIdxPowAdd evens g i).Pred49 W u → RFiltration.Pred64 (O.G' (absEqGt g i)) (O.lowEqGt g i) (O.eq53 u) ∧ inner_ (O.G' (absEqGt g i)) (O.eq53 u) = 0 := by
  have opposite2 := O.opposite_absEq_lowEq h hG g i
  refine ⟨opposite2, fun u hu => ?_⟩
  have hG' := inPolar_add_one_linForm h hG (mapRange_absEq_ne_zero g i)
  have h₁ : 0 ≤ inner_ (O.G' (absEqGt g i)) (O.eq53 u) := (inner__eq_zero20 hG'.1 (coordIdx_evens_supported hG'.2) hu).ge.trans (O.inner__le_inner_5 _ _)
  have h₂ := O.le_inner__lowEq h hG g i ((inner__one_span_zMod h hG hu).mono fun _ hn => (sub_eq_zero.2 hn.2).ge)
  have h₃ := opposite2.inner__inner__le (O.eq53 u)
  rw [opposite2.eq_pred_iff, inner__eq_inner_ (O.G' _)] at *
  constructor <;> linarith

theorem ofRVP_linForm_eq_one {a : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) : O.eq53 (ofRVPDigitZero G (linFormEvensAbbrev a)) = O.G' a ⊞₂ O.Z.F 1 (mapRangePDigitZero a) := by
  have e : ∀ᶠ n in atTop, ofRVPDigitZero G (linFormEvensAbbrev a) ⊞₂ one8 G n =
      one9 G (Submodule.span (ZMod p) {mapRangePDigitZero a}) n ⊞₂ G.up (j + 1) (linFormEvensAbbrev a) :=
    (support_subset_range a).mono fun _ => ofRVP_linForm_one_eq h hG ha
  rw [eq70, O.vecNeZero _ ha, O.T.low_unit_eq_low (and_one_span_zMod h hG _) ((and_eq_gt _ _).congr e), ← O.T.low_eq_low2 (and_eq_gt _ _) e,
    ← O.T.unitEqLow]
  filter_upwards [e, inner__one_ofRVP_linForm h hG ha, inner__one_add_one h hG ha, span_zMod_le_firstCoords2 (mapRangePDigitZero a)] with n hn hf hG' hB
  rw [← hn, hG', inner__one_finOption_eq_mul_logRatio h hG hB, (zeroMem_abs_exists_ge (ofRVPDigitZero G (linFormEvensAbbrev a)) (one8 G n)).add _ ⟨1, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _
    ⟨0, 1, by simp⟩, hf, inner__one_eq_mul h hG, add_comm]
end FinSystemVecNe

end CoreLib.ModP
