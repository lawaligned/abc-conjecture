module

public import Arithmetic.CoreLib.ModP.SupportedInImageEqGt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}

namespace NSAbsEqEq

theorem le_pow_add_one2 : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem pDigit_zMod_pow_eq_pow (n : ℕ) (hn : n < p) : pDigit p 0 ((n : ℕ) : ZMod (p ^ (j + 1))) = n := by
  have : n < p ^ (j + 1) := hn.trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [pDigit, ZMod.val_cast_of_lt this, pow_zero, Nat.div_one]

theorem pDigit_zero_zMod_pow_add_one_eq (c : ZMod p) : pDigit p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  rw [pDigit_zMod_pow_eq_pow _ (ZMod.val_lt c), ZMod.natCast_zmod_val]

theorem mapRange_basisVec_vecPow_eq_single_one (l : ℕ) : mapRangePDigitZero (basisVec l : VecPow p j) = Finsupp.single l 1 := by
  have one : pDigit p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
    simpa using pDigit_zMod_pow_eq_pow (j := j) 1 (Fact.out : p.Prime).one_lt
  rw [mapRangePDigitZero, Finsupp.mapRange_single, one]

theorem mapRange_add_eq_mapRange_add_mapRange (a b : VecPow p j) : mapRangePDigitZero (a + b) = mapRangePDigitZero a + mapRangePDigitZero b :=
  Finsupp.ext fun l => pDigit_zero_add_eq (a l) (b l)

theorem mapRange_smul_eq_pDigit_zero_smul_mapRange (c : ZMod (p ^ (j + 1))) (a : VecPow p j) : mapRangePDigitZero (c • a) = pDigit p 0 c • mapRangePDigitZero a :=
  Finsupp.ext fun l => pDigit_zero_mul_eq c (a l)

theorem mapRange_eq (d : Vec p) : ∃ a : VecPow p j, mapRangePDigitZero a = d :=
  ⟨d.mapRange (fun c => ((c.val : ℕ) : ZMod (p ^ (j + 1)))) (by simp), Finsupp.ext fun l => pDigit_zero_zMod_pow_add_one_eq (d l)⟩

theorem one_one4 (g : fn85 p j) : ∃ c : GLfin p, ∀ a, c.1 (mapRangePDigitZero a) = mapRangePDigitZero (g.1 a) :=
  let ⟨b, _, hb, _⟩ := eq_and_within (p := p) (n := j)
  ⟨⟨(b g).1, (b g).2⟩, hb g⟩

omit [Fact p.Prime] in
theorem absEq_one_eq (l : ℕ) : absEqGt (1 : fn85 p j) l = basisVec l := rfl

theorem mapRange_absEq_ne_zero (g : fn85 p j) (i : ℕ) : mapRangePDigitZero (absEqGt g i) ≠ 0 := by
  obtain ⟨c, hc⟩ := one_one4 g
  rw [← hc, mapRange_basisVec_vecPow_eq_single_one]
  simp

theorem linearIndependent_zMod_single_one_vec_single {i i' : ℕ} (h : i ≠ i') :
    LinearIndependent (ZMod p) ![(Finsupp.single i 1 : Vec p), Finsupp.single i' 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have e₁ := DFunLike.congr_fun e i
  have e₂ := DFunLike.congr_fun e i'
  simp [h, h.symm] at e₁ e₂
  exact ⟨e₁, e₂⟩

theorem absEq_eq_and_lt {i : ℕ} {a : VecPow p j} (ha : ¬ SupportSubsetRange p i (mapRangePDigitZero a)) :
    ∃ g : fn85 p j, absEqGt g i = a ∧ ∀ l < i, absEqGt g l = basisVec l := by
  have ind : LinearIndependent (ZMod p) fun l : Fin (i + 1) =>
      mapRangePDigitZero ((Fin.snoc (fun l : Fin i => basisVec l) a : Fin (i + 1) → VecPow p j) l) := by
    have e := Fin.comp_snoc (mapRangePDigitZero : VecPow p j → Vec p) (fun l : Fin i => basisVec l) a
    rw [← Function.comp_def mapRangePDigitZero, e, linearIndependent_finSnoc]
    simp only [Function.comp_def, mapRange_basisVec_vecPow_eq_single_one]
    refine ⟨(Finsupp.basisSingleOne (R := ZMod p)).linearIndependent.comp Fin.val Fin.val_injective, fun h => ha ?_⟩
    have le : Submodule.span (ZMod p) (Set.range fun l : Fin i => (Finsupp.single l 1 : Vec p)) ≤ firstCoords p i := by
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact Finsupp.single_mem_supported _ _ (by simp)
    exact Finset.coe_subset.1 (le h)
  obtain ⟨g, hg⟩ := eq339 _ ind Fin.valEmbedding
  exact ⟨g, by simpa using hg (Fin.last i), fun l hl =>
    (hg (Fin.castSucc ⟨l, hl⟩)).trans (by rw [Fin.snoc_castSucc])⟩

theorem supportSubset_zero_iff_eq {d : Vec p} : SupportSubsetRange p 0 d ↔ d = 0 := by simp [SupportSubsetRange]

theorem ne_zero41 {i : ℕ} {d : Vec p} (h : ¬ SupportSubsetRange p i d) : d ≠ 0 := by
  rintro rfl
  exact h (by simp [SupportSubsetRange])

theorem absEq_zero_eq {a : VecPow p j} (ha : mapRangePDigitZero a ≠ 0) : ∃ g : fn85 p j, absEqGt g 0 = a :=
  (absEq_eq_and_lt (i := 0) (by rwa [supportSubset_zero_iff_eq])).imp fun _ h => h.1

theorem support_subset_range {R : Type} [Zero R] (a : ℕ →₀ R) : ∀ᶠ n in atTop, a.support ⊆ Finset.range n :=
  (eventually_gt_atTop (a.support.sup id)).mono fun _ hn _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hn)

theorem span_zMod_le_firstCoords {d : Vec p} {n : ℕ} (h : d.support ⊆ Finset.range n) : Submodule.span (ZMod p) {d} ≤ firstCoords p n := by
  rw [Submodule.span_singleton_le_iff_mem]
  exact Finset.coe_subset.2 h

theorem span_zMod_le_firstCoords2 (d : Vec p) : ∀ᶠ n in atTop, Submodule.span (ZMod p) {d} ≤ firstCoords p n :=
  (support_subset_range d).mono fun _ => span_zMod_le_firstCoords

theorem eq88 {d : Vec p} (hd : d ≠ 0) : ∃ φ : Covec p, IsFinCovec p φ ∧ φ d ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
  refine ⟨Finsupp.lapply i, ⟨fun e => hi ?_, (eventually_gt_atTop i).mono fun n hn => ?_⟩, hi⟩
  · exact DFunLike.congr_fun e d
  · simp [e, hn.ne']

theorem isFinCovec_lapply (i : ℕ) : IsFinCovec p (Finsupp.lapply i) := by
  refine ⟨fun e => ?_, (eventually_gt_atTop i).mono fun n hn => by simp [e, hn.ne']⟩
  simpa using DFunLike.congr_fun e (Finsupp.single i 1)

theorem IsFinCovec.single_one_eq_zero_of_atTop_le {φ : Covec p} (hφ : IsFinCovec p φ) :
    ∀ᶠ d in atTop, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 :=
  let ⟨n, hn⟩ := eventually_atTop.1 hφ.2
  (eventually_ge_atTop n).mono fun _ hd i hi => hn i (hd.trans hi)

theorem comp_one_toLinearMap_eq {g : fn85 p j} {i : ℕ} (hg : carrierEqAbsAtTopSingle.Within g i) {c : GLfin p} (hc : ∀ a, c.1 (mapRangePDigitZero a) = mapRangePDigitZero (g.1 a))
    {φ : Covec p} (hφ : LtSingleOne p i φ) : φ ∘ₗ c.1.symm.toLinearMap = φ := by
  have memPowDvdElimEq : ∀ d : Vec p, d.support ⊆ Finset.range i → φ d = 0 := fun d hd => by
    rw [← d.sum_single, map_finsuppSum]
    refine Finset.sum_eq_zero fun l hl => ?_
    beta_reduce
    rw [← Finsupp.smul_single_one, φ.map_smul, hφ l (Finset.mem_range.1 (hd hl)), smul_eq_mul, mul_zero]
  have e : φ ∘ₗ c.1.toLinearMap = φ := by
    refine Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_
    change φ (c.1 (Finsupp.single l 1)) = φ (Finsupp.single l 1)
    rw [← mapRange_basisVec_vecPow_eq_single_one (j := j), hc]
    rcases lt_or_ge l i with hl | hl
    · rw [memPowDvdElimEq (mapRangePDigitZero (absEqGt g l)) (Finsupp.support_mapRange.trans (hg.2 l hl)), mapRange_basisVec_vecPow_eq_single_one, hφ l hl]
    · rw [hg.1 l hl]
  refine LinearMap.ext fun d => ?_
  simpa using (DFunLike.congr_fun e (c.1.symm d)).symm

def absInftyEqGtBasisVec (j : ℕ) : OnePoint (ZMod p) → VecPow p j
  | OnePoint.infty => basisVec 1
  | (s : ZMod p) => basisVec 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • basisVec 1
def absInftyEq4 (j : ℕ) : OnePoint (ZMod p) → VecPow p j
  | OnePoint.infty => basisVec 0
  | (_ : ZMod p) => basisVec 1

omit [Fact p.Prime] in
theorem linForm_absInfty_eq_absInfty2 (v : OnePoint (ZMod p)) : linFormEvensAbbrev (absInftyEqGtBasisVec j v) = absInftyEq (linFormEvensAbbrev (basisVec 0)) (linFormEvensAbbrev (basisVec 1)) v := by
  cases v with
  | infty => rfl
  | coe s => exact (linForm_add_eq_linForm_add_linForm evens _ _).trans (by rw [linForm_smul_eq_gt]; rfl)

omit [Fact p.Prime] in
theorem linForm_absInfty_eq_absInfty_linForm_basisVec (v : OnePoint (ZMod p)) : linFormEvensAbbrev (absInftyEq4 j v) = absInftyEqGtAbs (linFormEvensAbbrev (basisVec 0)) (linFormEvensAbbrev (basisVec 1)) v := by
  cases v <;> rfl

theorem mapRange_absInfty_eq_absInfty (v : OnePoint (ZMod p)) :
    mapRangePDigitZero (absInftyEqGtBasisVec j v) = absInftyEq3 p (Finsupp.single 0 1) (Finsupp.single 1 1) v := by
  cases v with
  | infty => exact mapRange_basisVec_vecPow_eq_single_one 1
  | coe s => exact (mapRange_add_eq_mapRange_add_mapRange _ _).trans (by rw [mapRange_smul_eq_pDigit_zero_smul_mapRange, pDigit_zero_zMod_pow_add_one_eq, mapRange_basisVec_vecPow_eq_single_one, mapRange_basisVec_vecPow_eq_single_one]; rfl)

omit [Fact p.Prime] in
theorem absInfty_support_subset_range (v : OnePoint (ZMod p)) :
    (absInftyEqGtBasisVec j v).support ⊆ Finset.range 2 ∧ (absInftyEq4 j v).support ⊆ Finset.range 2 := by
  have s : ∀ l < 2, (basisVec l : VecPow p j).support ⊆ Finset.range 2 := fun l hl =>
    Finsupp.support_single_subset.trans (by simpa using hl)
  cases v with
  | infty => exact ⟨s 1 one_lt_two, s 0 two_pos⟩
  | coe c =>
    exact ⟨Finsupp.support_add.trans (Finset.union_subset (s 0 two_pos) (Finsupp.support_smul.trans (s 1 one_lt_two))),
      s 1 one_lt_two⟩

theorem absEq_zero_eq_absInfty_and_absEq_one (v : OnePoint (ZMod p)) : ∃ g : fn85 p j, absEqGt g 0 = absInftyEqGtBasisVec j v ∧ absEqGt g 1 = absInftyEq4 j v ∧
    Submodule.span (ZMod (p ^ (j + 1))) (absEqGt g '' (({0, 1} : Finset ℕ) : Set ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (absEqGt (1 : fn85 p j) '' (({0, 1} : Finset ℕ) : Set ℕ)) := by
  have ind : LinearIndependent (ZMod p) fun l : Fin 2 => mapRangePDigitZero ((![absInftyEqGtBasisVec j v, absInftyEq4 j v] : Fin 2 → VecPow p j) l) := by
    have e : (fun l : Fin 2 => mapRangePDigitZero ((![absInftyEqGtBasisVec j v, absInftyEq4 j v] : Fin 2 → VecPow p j) l)) =
        ![mapRangePDigitZero (absInftyEqGtBasisVec j v), mapRangePDigitZero (absInftyEq4 j v)] := by
      ext1 l; fin_cases l <;> rfl
    rw [e, mapRange_absInfty_eq_absInfty]
    cases v with
    | infty => simpa [absInftyEq3, absInftyEq4, mapRange_basisVec_vecPow_eq_single_one] using linearIndependent_zMod_single_one_vec_single (p := p) (one_ne_zero (α := ℕ))
    | coe s =>
      rw [LinearIndependent.pair_iff]
      intro a b e
      have e₁ := DFunLike.congr_fun e 0
      have e₂ := DFunLike.congr_fun e 1
      simp [absInftyEq3, absInftyEq4, mapRange_basisVec_vecPow_eq_single_one] at e₁ e₂
      exact ⟨e₁, by simpa [e₁] using e₂⟩
  obtain ⟨g, hg⟩ := eq339 _ ind Fin.valEmbedding
  have h₀ : absEqGt g 0 = absInftyEqGtBasisVec j v := hg 0
  have h₁ : absEqGt g 1 = absInftyEq4 j v := hg 1
  refine ⟨g, h₀, h₁, ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_pair, h₀, h₁, absEq_one_eq]
  cases v with
  | infty => rw [Set.pair_comm]; rfl
  | coe s =>
    refine Submodule.ext fun x => ?_
    simp only [Submodule.mem_span_pair, absInftyEqGtBasisVec, absInftyEq4]
    constructor <;> rintro ⟨a, b, rfl⟩
    · exact ⟨a, a * s.val + b, by module⟩
    · exact ⟨a, b - a * s.val, by module⟩

end NSAbsEqEq

end CoreLib.ModP
