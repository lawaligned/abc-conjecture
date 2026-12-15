module

public import Arithmetic.CoreLib.ModP.OneFirstCoordsDef
public import Arithmetic.CoreLib.ModP.DilatransvectionMonoEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
variable {p : ℕ} [Fact p.Prime] {j d : ℕ} {g g' : fn85 p j} {s s' : Finset ℕ} {finOptionFin arg68 : Submodule (ZMod p) (Vec p)}

namespace NSExistsSetZero
theorem le202 (p j : ℕ) [hp : Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  hp.out.two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

def eqEq6 : fn85 p j →* carrierEqAbsAtTopSingle (ZMod p) := (eq_and_within (p := p) (n := j)).choose
theorem eqEq_one_mapRange_eq (g : fn85 p j) (a : VecPow p j) : (eqEq6 g).1 (mapRangePDigitZero a) = mapRangePDigitZero (g.1 a) :=
  (eq_and_within (p := p) (n := j)).choose_spec.2.1 g a
theorem aux345 {h : carrierEqAbsAtTopSingle (ZMod p)} (hh : carrierEqAbsAtTopSingle.Within h d) : ∃ g : fn85 p j, eqEq6 g = h ∧ carrierEqAbsAtTopSingle.Within g d :=
  (eq_and_within (p := p) (n := j)).choose_spec.2.2 h d hh

theorem pDigit_zMod_pow_eq_pow (n : ℕ) : pDigit p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [pDigit, pow_zero, Nat.div_one, ZMod.val_natCast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 ((Nat.mod_modEq _ _).of_dvd (dvd_pow_self p j.succ_ne_zero))
theorem pDigit_zero_zMod_pow2 (x : ZMod p) : pDigit p 0 (x.val : ZMod (p ^ (j + 1))) = x := by
  rw [pDigit_zMod_pow_eq_pow, ZMod.natCast_zmod_val]
theorem mapRange_eq_pDigit_zero (a : VecPow p j) (l : ℕ) : mapRangePDigitZero a l = pDigit p 0 (a l) := rfl
theorem mapRange_basisVec_vecPow_eq_single_one (l : ℕ) : mapRangePDigitZero (basisVec l : VecPow p j) = Finsupp.single l 1 := by
  rw [mapRangePDigitZero, Finsupp.mapRange_single, ← Nat.cast_one (R := ZMod (p ^ (j + 1))), pDigit_zMod_pow_eq_pow, Nat.cast_one]
theorem mapRange_add_eq_mapRange_add_mapRange (a b : VecPow p j) : mapRangePDigitZero (a + b) = mapRangePDigitZero a + mapRangePDigitZero b := Finsupp.ext fun _ => pDigit_zero_add_eq _ _
theorem mapRange_smul_eq_pDigit_zero_smul_mapRange (c : ZMod (p ^ (j + 1))) (a : VecPow p j) : mapRangePDigitZero (c • a) = pDigit p 0 c • mapRangePDigitZero a :=
  Finsupp.ext fun _ => pDigit_zero_mul_eq _ _
theorem surjective_mapRange_vecPow_imp : Function.Surjective (mapRangePDigitZero : VecPow p j → Vec p) := fun v =>
  ⟨v.mapRange (fun x => (x.val : ZMod (p ^ (j + 1)))) (by simp), Finsupp.ext fun l => pDigit_zero_zMod_pow2 (v l)⟩
theorem mapRange_mem_zMod {a : VecPow p j} (h : a.support ⊆ s) : mapRangePDigitZero a ∈ fn287 (ZMod p) s :=
  mem38.2 (Finsupp.support_mapRange.trans h)
theorem eqEq_one_single_one (g : fn85 p j) (l : ℕ) : (eqEq6 g).1 (Finsupp.single l 1) = mapRangePDigitZero (absEqGt g l) := by
  rw [← eqEq_one_mapRange_eq, mapRange_basisVec_vecPow_eq_single_one]
theorem mapRange_absEq_ne_zero (g : fn85 p j) (l : ℕ) : mapRangePDigitZero (absEqGt g l) ≠ 0 := by
  rw [← eqEq_one_single_one]
  simp
theorem within_eqEq (hg : carrierEqAbsAtTopSingle.Within g d) : carrierEqAbsAtTopSingle.Within (eqEq6 g) d :=
  ⟨fun l hl => by rw [eqEq_one_single_one, absEqGt, hg.1 l hl, mapRange_basisVec_vecPow_eq_single_one],
    fun l hl => by rw [eqEq_one_single_one]; exact mem38.1 (mapRange_mem_zMod (hg.2 l hl))⟩
theorem firstCoords_le_firstCoords {d d' : ℕ} (h : d ≤ d') : firstCoords p d ≤ firstCoords p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))

theorem pred_finOption_iff_within : Pred15 g s d finOptionFin ↔
    carrierEqAbsAtTopSingle.Within g d ∧ s ⊆ Finset.range d ∧ finOptionFin = (fn287 (ZMod p) s).map (eqEq6 g).1.toLinearMap := by
  simp only [Pred15, eq_span_eq_gt, Submodule.map_span, Set.image_image, LinearEquiv.coe_coe, eqEq_one_single_one]
theorem pred_range_firstCoords (hg : carrierEqAbsAtTopSingle.Within g d) : Pred15 g (Finset.range d) d (firstCoords p d) :=
  pred_finOption_iff_within.2 ⟨hg, subset_rfl, (range_map_one_toLinearMap (within_eqEq hg)).symm⟩
theorem pred_empty_bot (hg : carrierEqAbsAtTopSingle.Within g d) : Pred15 g ∅ d ⊥ := ⟨hg, Finset.empty_subset _, by simp⟩
theorem pred_span_zMod_mapRange (hg : carrierEqAbsAtTopSingle.Within g d) {i : ℕ} (hi : i < d) :
    Pred15 g {i} d (Submodule.span (ZMod p) {mapRangePDigitZero (absEqGt g i)}) := ⟨hg, by simpa using hi, by simp⟩
end NSExistsSetZero
open NSExistsSetZero

namespace Pred15
theorem finrank_zMod_finOption_eq (h : Pred15 g s d finOptionFin) : Module.finrank (ZMod p) finOptionFin = s.card := by
  rw [(pred_finOption_iff_within.1 h).2.2, LinearEquiv.finrank_map_eq, finrank_eq_card]
theorem mono (h : Pred15 g s d finOptionFin) {d' : ℕ} (hd : d ≤ d') : Pred15 g s d' finOptionFin :=
  ⟨within2 h.1 hd, h.2.1.trans (Finset.range_mono hd), h.2.2⟩
theorem aux20 (h : Pred15 g s d finOptionFin) (h' : Pred15 g s' d arg68) : Pred15 g (s ∪ s') d (finOptionFin ⊔ arg68) := by
  refine pred_finOption_iff_within.2 ⟨h.1, Finset.union_subset h.2.1 h'.2.1, ?_⟩
  rw [(pred_finOption_iff_within.1 h).2.2, (pred_finOption_iff_within.1 h').2.2, ← Submodule.map_sup, ← Finsupp.supported_union,
    ← Finset.coe_union]
theorem aux41 (h : Pred15 g s d finOptionFin) (h' : Pred15 g s' d arg68) : Pred15 g (s ∩ s') d (finOptionFin ⊓ arg68) := by
  refine pred_finOption_iff_within.2 ⟨h.1, Finset.inter_subset_left.trans h.2.1, ?_⟩
  rw [(pred_finOption_iff_within.1 h).2.2, (pred_finOption_iff_within.1 h').2.2, ← Submodule.map_inf _ (eqEq6 g).1.injective,
    ← Finsupp.supported_inter, ← Finset.coe_inter]
theorem move (h : Pred15 g s d finOptionFin) (hg : carrierEqAbsAtTopSingle.Within g' d) (e : ∀ a, mapRangePDigitZero a ∈ finOptionFin ↔ mapRangePDigitZero (g'.1 a) ∈ arg68) :
    Pred15 (g' * g) s d arg68 := by
  refine pred_finOption_iff_within.2 ⟨within_mul hg h.1, h.2.1, Submodule.ext fun v => ?_⟩
  obtain ⟨a, rfl⟩ := surjective_mapRange_vecPow_imp (j := j) v
  obtain ⟨a, rfl⟩ := g'.1.surjective a
  rw [← e, (pred_finOption_iff_within.1 h).2.2, ← eqEq_one_mapRange_eq, map_mul]
  exact exists_congr fun x => and_congr_right fun _ => (eqEq6 g').1.injective.eq_iff.symm
end Pred15

theorem pred_finOption_and_pred {finOptionFin arg68 : Submodule (ZMod p) (Vec p)} {d : ℕ} (h : finOptionFin ≤ firstCoords p d) (h' : arg68 ≤ firstCoords p d) :
    ∃ (g : fn85 p j) (s s' : Finset ℕ), Pred15 g s d finOptionFin ∧ Pred15 g s' d arg68 ∧ Pred15 g (s ∪ s') d (finOptionFin ⊔ arg68) ∧
      Pred15 g (s ∩ s') d (finOptionFin ⊓ arg68) := by
  obtain ⟨k, s, s', hk, hs, hs', e, e'⟩ := within_and_subset_range h h'
  obtain ⟨g, rfl, hg⟩ := aux345 (j := j) hk
  have a := pred_finOption_iff_within.2 ⟨hg, hs, e⟩
  have a' := pred_finOption_iff_within.2 ⟨hg, hs', e'⟩
  exact ⟨g, s, s', a, a', a.aux20 a', a.aux41 a'⟩
theorem pred_finOption {finOptionFin : Submodule (ZMod p) (Vec p)} {d : ℕ} (h : finOptionFin ≤ firstCoords p d) :
    ∃ (g : fn85 p j) (s : Finset ℕ), Pred15 g s d finOptionFin :=
  let ⟨g, s, _, a, _⟩ := pred_finOption_and_pred (j := j) h h
  ⟨g, s, a⟩

namespace NSExistsSetZero
theorem pred_finOption_and_lt (h : finOptionFin ≤ firstCoords p d) {a : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) (h6 : a.support ⊆ Finset.range d) :
    ∃ (g : fn85 p j) (s : Finset ℕ) (i : ℕ), Pred15 g s d finOptionFin ∧ i < d ∧ absEqGt g i = a := by
  obtain ⟨g, s, s', hs, hs', -⟩ := pred_finOption_and_pred (j := j) (arg68 := Submodule.span (ZMod p) {mapRangePDigitZero a}) h
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 (mapRange_mem_zMod h6)))
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (hs'.finrank_zMod_finOption_eq.symm.trans (finrank_span_singleton ha))
  have hi : i < d := by simpa using hs'.2.1
  have line : Submodule.span (ZMod p) {mapRangePDigitZero a} = Submodule.span (ZMod p) {mapRangePDigitZero (absEqGt g i)} := by simpa using hs'.2.2
  obtain ⟨v, rfl⟩ := g.1.surjective a
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (line.le (Submodule.mem_span_singleton_self _))
  have fn94 : mapRangePDigitZero v = c • Finsupp.single i 1 := (eqEq6 g).1.injective (by rw [eqEq_one_mapRange_eq, map_smul, eqEq_one_single_one, hc])
  have unit : IsUnit (1 + Finsupp.lapply (R := ZMod (p ^ (j + 1))) i (v - basisVec i)) := by
    have : pDigit p 0 (v i) = c := by simpa [mapRange_eq_pDigit_zero] using congrArg (· i) fn94
    rw [isUnit_iff_pDigit_zero]
    simpa [this] using fun e => ha (by rw [← hc, e, zero_smul])
  have fin : ∀ l, d ≤ l → Finsupp.lapply (R := ZMod (p ^ (j + 1))) i (basisVec l : VecPow p j) = 0 := fun l hl =>
    Finsupp.single_eq_of_ne (by omega)
  let k := dilatransvectionMonoEq _ _ unit (eventually_atTop.2 ⟨d, fin⟩)
  have hk : carrierEqAbsAtTopSingle.Within k d := within_dilatransvectionMono _ _ fin
    (sub_mem (mem_range3 hs.1 (mem38.2 h6)) (single_one_mem (Finset.mem_range.2 hi)))
  have self : absEqGt (g * k) i = g.1 v := congrArg g.1 (by simp [k, dilatransvectionMono_one_eq_add])
  have other : ∀ l ≠ i, absEqGt (g * k) l = absEqGt g l := fun l hl => congrArg g.1 (by
    simp [k, dilatransvectionMono_one_eq_add, Finsupp.single_eq_of_ne hl.symm])
  refine ⟨g * k, s, i, ⟨within_mul hs.1 hk, hs.2.1, ?_⟩, hi, self⟩
  rw [hs.2.2, Submodule.span_eq_iSup_of_singleton_spans, Submodule.span_eq_iSup_of_singleton_spans,
    iSup_image, iSup_image]
  refine iSup_congr fun l => iSup_congr fun _ => ?_
  rcases eq_or_ne l i with rfl | hl
  · rw [self, line]
  · rw [other l hl]

theorem aux150 (h : Pred15 g s d finOptionFin) (h' : Pred15 g' s' d finOptionFin) :
    ∃ (π : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (j + 1)))), IsUnit M ∧
      (∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s) ∧ (∀ α β : Fin d, (α : ℕ) ∈ s → (β : ℕ) ∉ s → pDigit p 0 (M α β) = 0) ∧
      ∀ α, absEqGt g' (π α) = ∑ β, M α β • absEqGt g β := by
  have card : ∀ t ⊆ Finset.range d, Fintype.card {α : Fin d // (α : ℕ) ∈ t} = t.card := fun t ht => by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun α => ⟨α.1, α.2⟩, fun l => ⟨⟨l, Finset.mem_range.1 (ht l.2)⟩, l.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let e : {α : Fin d // (α : ℕ) ∈ s} ≃ {α : Fin d // (α : ℕ) ∈ s'} := Fintype.equivOfCardEq (by
    rw [card s h.2.1, card s' h'.2.1, ← h.finrank_zMod_finOption_eq, ← h'.finrank_zMod_finOption_eq])
  have hk := within_mul (within_inv h.1) h'.1
  have back : ∀ a, g.1 ((g⁻¹ * g').1 a) = g'.1 a := fun a => g.1.apply_symm_apply _
  refine ⟨e.extendSubtype, _, isUnit_fin_eq_gt hk e.extendSubtype,
    fun α => ⟨not_imp_not.1 (e.extendSubtype_not_mem α), e.extendSubtype_mem α⟩, fun α β hα hβ => ?_, fun α => ?_⟩
  · have mem : mapRangePDigitZero (absEqGt g' (e.extendSubtype α)) ∈ finOptionFin :=
      h'.2.2.ge (Submodule.subset_span ⟨_, e.extendSubtype_mem α hα, rfl⟩)
    obtain ⟨x, hx, ex⟩ := (pred_finOption_iff_within.1 h).2.2.le mem
    rw [absEqGt, ← back, ← eqEq_one_mapRange_eq] at ex
    rw [(eqEq6 g).1.injective ex] at hx
    exact Finsupp.notMem_support_iff.1 fun hm => hβ (mem38.1 hx hm)
  · rw [absEqGt, ← back, eq_sum_fin_smul (one_mem_range hk (single_one_mem (Finset.mem_range.2 (e.extendSubtype α).2))), map_sum]
    simp only [map_smul, Matrix.of_apply]

theorem pred_range_erase_ker {φ : Covec p} (hφ : IsFinCovec p φ) : ∃ (g : fn85 p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0) ∧ (∀ l ∉ t, absEqGt g l = basisVec l) ∧ absEqGt g i = basisVec i ∧
    (∀ l, (absEqGt g l).support ⊆ {l, i}) ∧
    ∀ d, t ⊆ Finset.range d → Pred15 g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ firstCoords p d) := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  obtain ⟨t, ht⟩ : ∃ t : Finset ℕ, ∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0 :=
    ⟨(Finset.range d₀).filter fun l => φ (Finsupp.single l 1) ≠ 0, fun l => by
      simpa using fun h => lt_of_not_ge fun hl => h (hd₀ l hl)⟩
  obtain ⟨i, hi⟩ : ∃ i, φ (Finsupp.single i 1) ≠ 0 := by
    by_contra! h
    exact hφ.1 (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h l))
  let c : ℕ → ZMod p := fun l => if l = i then 0 else -(φ (Finsupp.single l 1) / φ (Finsupp.single i 1))
  let ψ := Finsupp.linearCombination (ZMod (p ^ (j + 1))) fun l => ((c l).val : ZMod (p ^ (j + 1)))
  have hψ : ∀ l, ψ (basisVec l) = (c l).val := fun l => by simp [ψ]
  have zero : ∀ l ∉ t, ψ (basisVec l) = 0 := fun l hl => by simp [hψ, c, not_not.1 (mt (ht l).2 hl)]
  have self : ψ (basisVec i) = 0 := by simp [hψ, c]
  have field35 : ∀ d, t ⊆ Finset.range d → ∀ l, d ≤ l → ψ (basisVec l) = 0 := fun d hd l hl =>
    zero l fun h => (Finset.mem_range.1 (hd h)).not_ge hl
  let g := dilatransvectionMonoEq ψ (basisVec i) (by simp [self]) (eventually_atTop.2 ⟨_, field35 _ t.subset_range_sup_succ⟩)
  have hg : ∀ l, absEqGt g l = basisVec l + ψ (basisVec l) • basisVec i := fun l => dilatransvectionMono_one_eq_add _ _ _
  have gi : absEqGt g i = basisVec i := by rw [hg, self, zero_smul, add_zero]
  refine ⟨g, i, t, (ht i).2 hi, ht, fun l hl => by rw [hg, zero l hl, zero_smul, add_zero], gi, fun l => ?_,
    fun d hd => ?_⟩
  · rw [hg]
    exact mem38.1 (add_mem (single_one_mem (by simp)) (Submodule.smul_mem _ _ (single_one_mem (by simp))))
  have w1 : carrierEqAbsAtTopSingle.Within g d := within_dilatransvectionMono _ _ (field35 d hd) (single_one_mem (hd ((ht i).2 hi)))
  have val : ∀ x, φ ((eqEq6 g).1 x) = x i * φ (Finsupp.single i 1) := fun x => by
    refine LinearMap.congr_fun (f := φ ∘ₗ (eqEq6 g).1.toLinearMap)
      (g := (Finsupp.lapply i).smulRight (φ (Finsupp.single i 1))) (Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_) x
    change φ ((eqEq6 g).1 (Finsupp.single l 1)) = Finsupp.single l (1 : ZMod p) i • φ (Finsupp.single i 1)
    rw [eqEq_one_single_one, hg, mapRange_add_eq_mapRange_add_mapRange, mapRange_smul_eq_pDigit_zero_smul_mapRange, mapRange_basisVec_vecPow_eq_single_one, mapRange_basisVec_vecPow_eq_single_one, hψ, pDigit_zero_zMod_pow2, map_add, map_smul]
    rcases eq_or_ne l i with rfl | hl
    · simp [c]
    · simp [c, hl, hi, Finsupp.single_eq_of_ne hl.symm]
  refine pred_finOption_iff_within.2 ⟨w1, Finset.erase_subset _ _, Submodule.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := (eqEq6 g).1.surjective y
  rw [Submodule.mem_inf, LinearMap.mem_ker, val, mul_eq_zero_iff_right hi]
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨x, mem38.2 (Finset.subset_erase.2 ⟨mem38.1 (mem_range3 (within_eqEq w1) h₂), ?_⟩), rfl⟩,
    fun ⟨x', hx', e⟩ => ?_⟩
  · exact Finsupp.notMem_support_iff.2 h₁
  · obtain rfl : x' = x := (eqEq6 g).1.injective e
    have := Finset.subset_erase.1 (mem38.1 hx')
    exact ⟨Finsupp.notMem_support_iff.1 this.2, one_mem_range (within_eqEq w1) (mem38.2 this.1)⟩
end NSExistsSetZero

end CoreLib.ModP
