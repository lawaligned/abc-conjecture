module

public import Arithmetic.CoreLib.ModP.IsFin
import Arithmetic.CoreLib.ModP.CoordIdxEvensSupported

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}

namespace NSAbsEqEq
variable {M : FinSystem.{0} (Fbar p)} {Γ : Type} [Group Γ] (a : SysAction Γ M) (g : Γ)

theorem inner__unit_eq_inner_2 (x y : M.F) : inner_ (a.unit2 g x) (a.unit2 g y) = inner_ x y := inner__eq_inner_15 _ _ x y

theorem zeroMem_eq : ZeroMemSmul {x : M.F × M.F | a.unit2 g x.1 = x.2} where
  zero := zero_eq_zero29 _ _
  smul := by
    rintro c x _ (rfl : a.unit2 g x = _)
    exact smul_eq_smul42 _ _ c x
  box := by
    rintro x _ y _ (rfl : a.unit2 g x = _) (rfl : a.unit2 g y = _)
    exact eq551 _ _ x y
  closed := isClosed_eq ((isometry5 (a.hom g) (a.dimOf g Unit)).continuous.comp continuous_fst) continuous_snd
  fib N z z' s hz := by
    refine ((frobLimit_eq_gt_eq2 p _ _ _ (a.hom g) (a.dimOf g Unit)).symm.trans (frobLimit_eq_frobLimit2 p _ _ _ _ fun v fn94 => ?_) :)
    obtain ⟨v, hv', rfl⟩ := Finset.mem_map.1 fn94
    rw [Function.leftInverse_invFun (ptEmb p).injective v]
    exact hz v hv'

end NSAbsEqEq

variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} {G : OmegaImpZMod W j}

namespace FinSystemVecNe
variable (O : FinSystemVecNe D η l G) (h : Struct39 p η l) (hG : And3 D η l j G) {γ : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ)
open NSAbsEqEq
include h hG

theorem unit_one_eq_one (g : fn85 p j) {c : GLfin p} (hc : ∀ a, c.1 (mapRangePDigitZero a) = mapRangePDigitZero (g.1 a)) {d : Vec p} (hd : d ≠ 0) :
    O.T.b.unit2 g (O.Z.F 1 d) = O.Z.F 1 (c.1 d) := by
  have e : ∀ᶠ n in atTop, one9 G (Submodule.span (ZMod p) {c.1 d}) n =
      (theoremUnitEq W j).unit2 g (one9 G (Submodule.span (ZMod p) {d}) n) := by
    filter_upwards [carrierEqAbsAtTopSingle.within g, span_zMod_le_firstCoords2 d] with n hn hB
    rw [theoremUnit_unit_eq_evens, evens_smul_one_finOption h hG hB hn fun a => ?_]
    simp only [← hc, Submodule.mem_span_singleton, ← c.1.map_smul, c.1.injective.eq_iff]
  rw [O.vecNeZero d hd, O.vecNeZero _ (by simpa using hd), O.T.andImpUnit g _ (and_one_span_zMod h hG d), O.T.low_eq_low2 (and_one_span_zMod h hG _) e]

theorem unit_one_eq_one2 {g : fn85 p j} {i : ℕ} (hg : carrierEqAbsAtTopSingle.Within g i) {φ : Covec p} (hφ : IsFinCovec p φ) (hi : LtSingleOne p i φ) :
    O.T.b.unit2 g (O.Z.H 1 φ) = O.Z.H 1 φ := by
  obtain ⟨I, hI, on⟩ := disjoint_rangeImage_pow_add h hG hφ hi
  rw [O.isFinCovecImpOne φ hφ, O.T.unit_eq_unit3, theoremUnit_unit_eq_evens, on _ _ (renaming_one_rangeImage evens le_pow_add_one2 hg) hI.symm]

theorem zero_le_inner__lowEq (g : fn85 p j) (i : ℕ) {d : Vec p} (hd : d ≠ 0) : 0 ≤ inner_ (O.lowEqGt g i) (O.Z.F 1 d) := by
  have hG' := inPolar_add_one_linForm h hG (mapRange_absEq_ne_zero g i)
  have h6 := nrm_add_one_pow_eq_mul h hG (mapRange_absEq_ne_zero g i)
  have h8 : nrm (O.lowEqGt g i) ^ 2 = j * logRatio η := by rw [(nrm_eq_nrm_and (O.opposite_absEq_lowEq h hG g i)).1, O.nrm_eq_nrm4, h6]
  have h9 := O.nrm_one_pow_eq h hG hd
  have pos : 0 ≤ Real.log p + j * logRatio η := by rw [← h8, ← h9]; positivity
  have le : dist (O.lowEqGt g i) (O.Z.F 1 d) ≤ √(Real.log p + j * logRatio η) := by
    rw [O.vecNeZero d hd]
    refine O.T.dist_low_le (and_one_eq_gt h hG g i) (and_one_span_zMod h hG d) ?_
    filter_upwards [one_eq_add_one h hG g i, span_zMod_le_firstCoords2 d, carrierEqAbsAtTopSingle.within g, eventually_gt_atTop i]
      with n hV hB hg hi
    have e₁ := inner__one_eq_mul h hG n
    rw [inner__eq_nrm_pow2, hV, nrm_pow_eq_nrm_pow_add_nrm, h6, inner__eq_zero20 hG'.1 (coordIdx_evens_supported hG'.2) (coordIdx_evens_pred_bigSum h hG g i _)] at e₁
    have e₂ := sum_mem_inner__inner__bigSum (one9 G (Submodule.span (ZMod p) {d}) n) ((Finset.range n).erase i)
      fun k => G.up (j + 1) (linFormEvensAbbrev (absEqGt g k))
    rw [Finset.sum_congr rfl fun k hk => inner__one_finOption_add h hG hB (mapRange_absEq_ne_zero g k)
      (hg.2 k (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, nsmul_eq_mul,
      Nat.cast_pred (by omega), inner__eq_inner_] at e₂
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_pow_eq_pow_add, nrm_one_span_zMod h hG hd hB, bigSumEqGt]
    rw [bigSumEqGt] at e₁
    linarith
  have := (Real.le_sqrt dist_nonneg pos).1 le
  rw [dist_pow_eq_pow_add, h8, h9] at this
  linarith

include hγ
theorem aux68 (g : fn85 p j) {a : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) :
    O.T.b.unit2 g (O.Z.F γ (mapRangePDigitZero a)) = O.Z.F γ (mapRangePDigitZero (g.1 a)) := by
  obtain ⟨c, hc⟩ := one_one4 g
  obtain ⟨i, hi⟩ := (carrierEqAbsAtTopSingle.within g).exists
  rw [← hc]
  refine (O.Z.mem59 O.Z (zeroMem_eq O.T.b g) c i (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 _ ha
  · exact O.unit_one_eq_one h hG g hc (ne_zero41 hd)
  · rw [comp_one_toLinearMap_eq hi hc hφ']
    exact O.unit_one_eq_one2 h hG hi hφ hφ'

theorem zero_le_inner_7 {i : ℕ} {u : W.M.F} (hu : SupportedIn (rangeImageEq (p ^ (j + 1)) evens i) u)
    (hz : ∀ d, ¬ SupportSubsetRange p i d → ∀ᶠ n in atTop, inner_ (one8 G n) u ≤ inner_ (one9 G (Submodule.span (ZMod p) {d}) n) u)
    {d : Vec p} (hd : d ≠ 0) : 0 ≤ inner_ (O.Z.F γ d) (O.eq53 u) := by
  rw [inner__eq_inner_]
  refine (O.Z.cone2 (coneClosed_abs_zero_le O.T.mass (O.eq53 u)) i (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 d hd
  · exact O.zero_le_inner__one h hG (ne_zero41 hd) (hz d hd)
  · obtain ⟨I, hI, on⟩ := disjoint_rangeImage_pow_add h hG hφ hφ'
    rw [Set.mem_ofPred_eq, O.isFinCovecImpOne φ hφ, inner__eq_inner_]
    exact (inner__eq_zero22 hI.symm (supportedIn_image_eq_gt h hG hφ).1 on hu).ge.trans (O.inner__le_inner_5 _ _)

theorem aux9 {i : ℕ} {u : W.M.F} (hu : DependsOnRV (coordsOn (rangeImageEq (p ^ (j + 1)) evens i)) u) {d : Vec p} (hd : d ≠ 0) :
    0 ≤ inner_ (O.Z.F γ d) (O.eq53 u) := by
  refine O.zero_le_inner_7 h hG hγ (hu.supportedIn5 (dependsOn_coordsOn_set_coordIdx _)) (fun d hd => ?_) hd
  obtain ⟨a, rfl⟩ := mapRange_eq (j := j) d
  obtain ⟨g, rfl, hg⟩ := absEq_eq_and_lt hd
  exact (inner__one_span_zMod h hG (coordIdx_evens_pred hg hu)).mono fun _ hn => hn.1.ge

theorem zero_le_inner_5 {g : fn85 p j} {i : ℕ} {u : W.M.F} (hu : (coordIdxPowAdd evens g i).Supported u)
    (hz : ∀ᶠ n in atTop, ∀ finOptionFin ≤ firstCoords p n, inner_ (one9 G finOptionFin n) u = 0) {d : Vec p} (hd : d ≠ 0) :
    0 ≤ inner_ (O.Z.F γ d) (O.eq53 u) := by
  obtain ⟨n, hn, hi⟩ := ((carrierEqAbsAtTopSingle.within g).and (eventually_gt_atTop i)).exists
  refine O.zero_le_inner_7 h hG hγ (supportedIn_rangeImage_pow_add_one hn hi hu) (fun d _ => ?_) hd
  filter_upwards [hz, span_zMod_le_firstCoords2 d] with m hm hB
  rw [← one_bot_eq_one h hG, hm _ hB, hm _ bot_le]

theorem pred_absEq_lowEq_and (g : fn85 p j) (i : ℕ) {d : Vec p} (hd : d ≠ 0) :
    RFiltration.Pred64 (O.G' (absEqGt g i)) (O.lowEqGt g i) (O.Z.F γ d) ∧ inner_ (O.lowEqGt g i) (O.Z.F γ d) = 0 := by
  obtain ⟨opposite2, off⟩ := O.pred_absEq_lowEq_and_of_opposite_absEq h hG g i
  obtain ⟨n, hn, hi⟩ := ((carrierEqAbsAtTopSingle.within g).and (eventually_gt_atTop i)).exists
  have h₁ : 0 ≤ inner_ (O.lowEqGt g i) (O.Z.F γ d) := by
    refine (O.Z.cone2 (coneClosed_abs_zero_le O.T.mass (O.lowEqGt g i)) n (fun d hd => ?_) (fun φ hφ hφ' => ?_) hγ).1 d hd
    · exact O.zero_le_inner__lowEq h hG g i (ne_zero41 hd)
    · obtain ⟨I, hI, on⟩ := disjoint_rangeImage_pow_add h hG hφ hφ'
      obtain ⟨k, e⟩ := off _ (coordIdx_evens_pred4 hn hi hI on)
      rw [opposite2.eq_pred_iff, inner__eq_inner_, e, zero_add] at k
      rw [Set.mem_ofPred_eq, O.isFinCovecImpOne φ hφ, inner__eq_inner_]
      exact k.ge
  have h₂ := ((O.isFin3 h hG (mapRange_absEq_ne_zero g i)).field44 hγ).1 d hd
  have h₃ := opposite2.inner__inner__le (O.Z.F γ d)
  rw [opposite2.eq_pred_iff]
  rw [inner__eq_inner_] at h₁ h₂
  rw [inner__eq_inner_ (O.lowEqGt g i)]
  constructor <;> linarith
end FinSystemVecNe

end CoreLib.ModP
