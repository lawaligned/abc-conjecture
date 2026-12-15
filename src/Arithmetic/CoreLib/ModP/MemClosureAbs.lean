module

public import Arithmetic.CoreLib.ModP.BigSumAddOne

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSFn2
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ}

section Frames
omit [Fact p.Prime]
def eq_gt (p j : ℕ) {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) : fn85 p j :=
  let t : VecPow p j →ₗ[ZMod (p ^ (j + 1))] VecPow p j :=
    (Finsupp.lapply a).smulRight (basisVec b) + (Finsupp.lapply c).smulRight (basisVec d)
  have tt : ∀ x, t (t x) = 0 := fun x => by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1 + t) (1 - t) (LinearMap.ext fun x => by simp [tt]) (LinearMap.ext fun x => by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn => by
      simp [t, (max_lt_iff.1 hn).1.ne, (max_lt_iff.1 hn).2.ne]⟩
theorem eqGt_one_eq_add {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) (x : VecPow p j) :
    (eq_gt p j h).1 x = x + (x a • basisVec b + x c • basisVec d) := rfl
def fn16 (p j a b : ℕ) : fn85 p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn => by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩
theorem one_basisVec_eq_basisVec_swap (a b l : ℕ) : (fn16 p j a b).1 (basisVec l) = basisVec (Equiv.swap a b l) := by simp [fn16]

def eqMulAdd (p j i : ℕ) : fn85 p j := eq_gt p j (a := 2 * i + 2) (b := 0) (c := 2 * i + 3) (d := 1) (by omega)
def eqZeroEq (p j i : ℕ) : fn85 p j := eq_gt p j (a := 0) (b := 2 * i + 2) (c := 1) (d := 2 * i + 3) (by omega)
def zeroMulAdd (p j i : ℕ) : fn85 p j := fn16 p j 0 (2 * i + 2) * fn16 p j 1 (2 * i + 3)

theorem absEq_mul_eq_one (g h : fn85 p j) (l : ℕ) : absEqGt (g * h) l = g.1 (absEqGt h l) := rfl
theorem absEq_eqMul_eq_basisVec (i : ℕ) : absEqGt (eqMulAdd p j i) (2 * i + 2) = basisVec 0 + basisVec (2 * i + 2) ∧
    absEqGt (eqMulAdd p j i) (2 * i + 3) = basisVec 1 + basisVec (2 * i + 3) ∧
    ∀ l, l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → absEqGt (eqMulAdd p j i) l = basisVec l :=
  ⟨by rw [add_comm (basisVec 0)]; simp [eqMulAdd, eqGt_one_eq_add], by rw [add_comm (basisVec 1)]; simp [eqMulAdd, eqGt_one_eq_add], fun l h h' => by
    simp [eqMulAdd, eqGt_one_eq_add, h.symm, h'.symm]⟩
theorem absEq_eqZero_eq_basisVec (i : ℕ) : absEqGt (eqZeroEq p j i) 0 = basisVec 0 + basisVec (2 * i + 2) ∧ absEqGt (eqZeroEq p j i) 1 = basisVec 1 + basisVec (2 * i + 3) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → absEqGt (eqZeroEq p j i) l = basisVec l :=
  ⟨by simp [eqZeroEq, eqGt_one_eq_add], by simp [eqZeroEq, eqGt_one_eq_add], fun l h h' => by
    simp [eqZeroEq, eqGt_one_eq_add, h.symm, h'.symm]⟩
theorem absEq_zeroMul_eq_basisVec (i : ℕ) : absEqGt (zeroMulAdd p j i) 0 = basisVec (2 * i + 2) ∧ absEqGt (zeroMulAdd p j i) 1 = basisVec (2 * i + 3) ∧
    absEqGt (zeroMulAdd p j i) (2 * i + 2) = basisVec 0 ∧ absEqGt (zeroMulAdd p j i) (2 * i + 3) = basisVec 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → absEqGt (zeroMulAdd p j i) l = basisVec l := by
  simp +contextual [zeroMulAdd, absEq_mul_eq_one, one_basisVec_eq_basisVec_swap, Equiv.swap_apply_def]
end Frames

theorem permute_evens_linForm_eq (g : fn85 p j) (a : VecPow p j) : permute (fn258 _ evens g) (linFormEvensAbbrev a) = linFormEvensAbbrev (g.1 a) := permute_linForm_eq_linForm_one evens (le_pow_add_one2 p j) g a
def evensUnionOmitTheorem (g : fn85 p j) (a b : ℕ) : Struct4 := ⟨fn258 _ evens g, unionOmitFact p j a b⟩
theorem evensUnion_paired_linForm_absEq (g : fn85 p j) {a b : ℕ} (h : a ≠ b) : (evensUnionOmitTheorem g a b).Is (paired (linFormEvensAbbrev (absEqGt g a)) (linFormEvensAbbrev (absEqGt g b))) := by
  rw [Struct4.Is, ← permute_evens_linForm_eq, ← permute_evens_linForm_eq]
  exact (ker_permute_eq_move (fn258 _ evens g) (fn280 p j a b)).trans (congrArg _ (generalPosition_unionOmit_paired_basisVec h).is)
theorem evensUnion_sub_eq_coordIdx (g : fn85 p j) {a b : ℕ} (h : a ≠ b) :
    (evensUnionOmitTheorem g a b).sub6 W = (coordIdxPowAdd evens g a).sub6 W ⊞₂ (coordIdxPowAdd evens g b).sub6 W :=
  (union_struct (fn258 _ evens g) (by simpa [coordIdx_eq_coordIdx_iff] using h)).fn156.2.1
theorem isUniform_paired_linForm_linForm (g : fn85 p j) {a b : ℕ} (h : a ≠ b) : IsUniform (paired (linFormEvensAbbrev (absEqGt g a)) (linFormEvensAbbrev (absEqGt g b))) := by
  rw [← permute_evens_linForm_eq, ← permute_evens_linForm_eq]
  exact (generalPosition_unionOmit_paired_basisVec h).isUniform.permute _

theorem evensUnion_eqMul_zero_one_sub_eq_ofRV (i : ℕ) : (evensUnionOmitTheorem (eqMulAdd p j i) 0 1).sub6 W = ofRVUnionOmitZero W j (2 * i + 2) (2 * i + 3) := by
  have eq_gt_eq_gt2 : Renaming (fn258 _ evens (eqMulAdd p j i)).1 (unionOmitFact p j 0 1 ∪ unionOmitFact p j (2 * i + 2) (2 * i + 3)) := by
    refine (renaming_one_image_eq evens (le_pow_add_one2 p j) (s := {2 * i + 2, 2 * i + 3}) fun l hl =>
      (absEq_eqMul_eq_basisVec i).2.2 l (fun e => hl (by simp [e])) fun e => hl (by simp [e])).mono ?_
    have s₁ := Finsupp.support_add (g₁ := (basisVec 0 : VecPow p j)) (g₂ := basisVec (2 * i + 2))
    have s₂ := Finsupp.support_add (g₁ := (basisVec 1 : VecPow p j)) (g₂ := basisVec (2 * i + 3))
    have s₃ := fun l : ℕ => Finsupp.support_single_subset (a := l) (b := (1 : ZMod (p ^ (j + 1))))
    rw [← (absEq_eqMul_eq_basisVec i).1] at s₁
    rw [← (absEq_eqMul_eq_basisVec i).2.1] at s₂
    intro n hn
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hn
    obtain ⟨l, rfl | rfl, rfl⟩ | ⟨l, ⟨_, rfl | rfl, hl⟩, rfl⟩ := hn
    · simp [unionOmitFact]
    · simp [unionOmitFact]
    · rcases Finset.mem_union.1 (s₁ hl) with h | h <;> simp [unionOmitFact, Finset.mem_singleton.1 (s₃ _ h)]
    · rcases Finset.mem_union.1 (s₂ hl) with h | h <;> simp [unionOmitFact, Finset.mem_singleton.1 (s₃ _ h)]
  have s := (union_struct (fn258 _ evens (eqMulAdd p j i))
    (disjoint_unionOmit (p := p) (j := j) (a := 0) (b := 1) (c := 2 * i + 2) (d := 2 * i + 3) (by omega))).fn156 (W := W)
  rw [evensUnionOmitTheorem, s.2.2, ← evensUnionOmitTheorem, (evensUnion_paired_linForm_absEq _ (by omega)).top,
    Struct4.sub_eq_sub9 (B := ⟨_, _⟩) (B' := Struct4.oneEq _) eq_gt_eq_gt2.ofCoords_move_eq_ofCoords_move.2,
    oneEq_sub_eq_leSub, (absEq_eqMul_eq_basisVec i).1, (absEq_eqMul_eq_basisVec i).2.1, linFormEvensAbbrev, linFormEvensAbbrev, linForm_add_eq_linForm_add_linForm, linForm_add_eq_linForm_add_linForm]
  rfl
theorem evensUnion_eqMul_zero_one (i : ℕ) : (evensUnionOmitTheorem (eqMulAdd p j i) 0 1).Is (fn280 p j 0 1) := by
  have := evensUnion_paired_linForm_absEq (eqMulAdd p j i) zero_ne_one
  rwa [(absEq_eqMul_eq_basisVec i).2.2 0 (by omega) (by omega), (absEq_eqMul_eq_basisVec i).2.2 1 (by omega) (by omega)] at this

theorem coordOf_eq_coordOf_iff_coordIdx_eq_coordIdx {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (x y : Omega) : coordOf q l x = coordOf q l y ↔ x (coordIdx q l) = y (coordIdx q l) := by
  have : Setoid.ker (coordOf q l) x y ↔ ofCoords {coordIdx q l} x y := by rw [oneEq_coordIdx_coordOf hq l]; rfl
  exact this.trans ⟨fun e => congrFun e ⟨_, Finset.mem_singleton_self _⟩,
    fun e => funext fun ⟨n, hn⟩ => by obtain rfl := Finset.mem_singleton.1 hn; exact e⟩

theorem evensUnion_zero_one_moveOne {g : fn85 p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : absEqGt g m = basisVec 0) (h₁ : absEqGt g m' = basisVec 1)
    (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → absEqGt g l = basisVec l) : (evensUnionOmitTheorem g 0 1).moveOneOffPart = offPart (unionOmitFact p j m m') := by
  obtain ⟨d, hd⟩ := (carrierEqAbsAtTopSingle.within g).exists
  have eq_gt_eq_gt2 := (renaming_one_rangeImage evens (le_pow_add_one2 p j) hd).inv2
  ext x y
  have named : ∀ l l', absEqGt g l = basisVec l' → ((fn258 _ evens g).1.symm x (coordIdxPowAddOneEvens p j l) = (fn258 _ evens g).1.symm y (coordIdxPowAddOneEvens p j l) ↔
      x (coordIdxPowAddOneEvens p j l') = y (coordIdxPowAddOneEvens p j l')) := fun l l' e => by
    rw [← coordOf_eq_coordOf_iff_coordIdx_eq_coordIdx (le_pow_add_one2 p j), ← coordOf_eq_coordOf_iff_coordIdx_eq_coordIdx (le_pow_add_one2 p j), ← basisVec_eq_coordOf_evens, ← basisVec_eq_coordOf_evens]
    have := permute_evens_linForm_eq g (basisVec l)
    rw [show g.1 (basisVec l) = basisVec l' from e] at this
    rw [basisVecVecPowDef, basisVecVecPowDef, ← this]
    rfl
  have other : ∀ n, (∀ l, coordIdxPowAddOneEvens p j l ≠ n) → ∀ z, (fn258 _ evens g).1.symm z n = z n := fun n hn z =>
    congrFun (eq_gt_eq_gt2.1 z) ⟨n, fun h => let ⟨l, _, e⟩ := Finset.mem_image.1 h; hn l e⟩
  have field35 : ∀ a b n, (∀ l, coordIdxPowAddOneEvens p j l ≠ n) → n ∉ unionOmitFact p j a b := fun a b n hn h =>
    (Finset.mem_union.1 h).elim (fun e => hn a (Finset.mem_singleton.1 e).symm) fun e =>
      hn b (Finset.mem_singleton.1 e).symm
  have mem : ∀ a b l, coordIdxPowAddOneEvens p j l ∉ unionOmitFact p j a b ↔ l ≠ a ∧ l ≠ b := fun a b l => by simp [unionOmitFact, coordIdx_eq_coordIdx_iff]
  refine ⟨fun e => funext fun n => ?_, fun e => funext fun n => ?_⟩ <;> obtain ⟨n, hn⟩ := n <;>
    by_cases hl : ∀ l, coordIdxPowAddOneEvens p j l ≠ n
  · exact (other n hl x).symm.trans ((congrFun e ⟨n, field35 0 1 n hl⟩).trans (other n hl y))
  · obtain ⟨l, rfl⟩ : ∃ l, coordIdxPowAddOneEvens p j l = n := by simpa using hl
    have hn := (mem _ _ _).1 hn
    rcases eq_or_ne l 0 with rfl | l₀
    · exact (named m 0 h₀).1 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    rcases eq_or_ne l 1 with rfl | l₁
    · exact (named m' 1 h₁).1 (congrFun e ⟨_, (mem  _ _ _).2 (by omega)⟩)
    · exact (named l l (h l l₀ l₁ hn.1 hn.2)).1     (congrFun e ⟨_, (mem _ _ _).2 ⟨l₀, l₁⟩⟩)
  · exact (other n hl x).trans ((congrFun e ⟨n, field35 m m' n hl⟩).trans (other n hl y).symm)
  · obtain ⟨l, rfl⟩ : ∃ l, coordIdxPowAddOneEvens p j l = n := by simpa using hl
    have hn := (mem _ _ _).1 hn
    rcases eq_or_ne l m with rfl | l₀
    · exact (named l 0 h₀).2 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    rcases eq_or_ne l m' with rfl | l₁
    · exact (named l 1 h₁).2 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    · exact (named l l (h l hn.1 hn.2 l₀ l₁)).2     (congrFun e ⟨_, (mem _ _ _).2 ⟨l₀, l₁⟩⟩)

omit [Fact p.Prime] in
theorem zero_eq7 (I : Finset CoordIdx) : ∃ m, ∀ i ≥ m, Disjoint (unionOmitFact p j (2 * i + 2) (2 * i + 3)) I := by
  refine ⟨I.sup Prod.snd, fun i hi => ?_⟩
  have : ∀ l, i < l → coordIdxPowAddOneEvens p j l ∉ I := fun l hl h => by
    have : 2 * l ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) h
    omega
  simp [unionOmitFact, this (2 * i + 2) (by omega), this (2 * i + 3) (by omega)]

theorem evens_single_sub_eq_coordIdx_evens (g : fn85 p j) (a : ℕ) (θ : ℝ≥0) :
    fn151 W evens g (Finsupp.single a (-(θ : ℝ))) = θ • (coordIdxPowAdd evens g a).sub6 W := by
  rcases eq_or_ne θ 0 with rfl | h
  · simp [fn151, bigSum]
  · rw [fn151, Finsupp.support_single _ (by simpa using h), bigSum_eq3 (Finset.mem_singleton_self a) (by simp)]
    simp [fn162, Real.toNNReal_of_nonpos]

def sumMemSingle (s : Finset ℕ) (ϱ : ℝ≥0) : ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)
theorem sumMem_eq_mem_zero (s : Finset ℕ) (ϱ : ℝ≥0) (i : ℕ) : sumMemSingle s ϱ i = if i ∈ s then (ϱ : ℝ) else 0 := by
  simp [sumMemSingle, Finsupp.finsetSum_apply, Finsupp.single_apply]
theorem sumMem_eq_single_add {a b : ℕ} (h : a ≠ b) (ϱ : ℝ≥0) : sumMemSingle {a, b} ϱ = Finsupp.single a (ϱ : ℝ) + Finsupp.single b (ϱ : ℝ) :=
  Finset.sum_pair h
abbrev Struct14 (g : fn85 p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (absEqGt g '' s)
omit [Fact p.Prime] in
theorem struct_eq_struct2 {g g' : fn85 p j} {a b a' b' : ℕ} (h : absEqGt g a = absEqGt g' a') (h' : absEqGt g b = absEqGt g' b') :
    Struct14 g {a, b} = Struct14 g' {a', b'} := by simp only [Struct14, Finset.coe_pair, Set.image_pair, h, h']
omit [Fact p.Prime] in
theorem mem38 (g : fn85 p j) {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : absEqGt g l ∈ Struct14 g s := Submodule.subset_span ⟨l, h, rfl⟩
omit [Fact p.Prime] in
theorem struct_eq_struct {g g' : fn85 p j} {s s' : Finset ℕ} (h : ∀ l ∈ s, absEqGt g l ∈ Struct14 g' s') (h' : ∀ l ∈ s', absEqGt g' l ∈ Struct14 g s) :
    Struct14 g s = Struct14 g' s' :=
  le_antisymm (Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl))
    (Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h' l hl))
def fn228 (G : OmegaImpZMod W j) (g : fn85 p j) (s : Finset ℕ) (ϱ : ℝ≥0) : Set W.M.F := closure {x | AtTopAndInner_ G g (sumMemSingle s ϱ) x}

theorem fn228.mem_closureAbs2 {G : OmegaImpZMod W j} {g : fn85 p j} {s : Finset ℕ} {ϱ : ℝ≥0} {x : W.M.F} (h : x ∈ fn228 G g s ϱ) : x ∈ closureAbsExistsTheoremModPSystem G g :=
  closure_mono (fun _ hx => by exact ⟨_, hx⟩) h
theorem mem_closureAbs {G : OmegaImpZMod W j} {g : fn85 p j} {β : ℕ →₀ ℝ} {x : W.M.F} (h : AtTopAndInner_ G g β x) : x ∈ closureAbsExistsTheoremModPSystem G g :=
  subset_closure ⟨_, h⟩

variable [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ} (h : Struct39 p η l) {G : OmegaImpZMod W j} (hG : And3 D η l j G)
  {g g' : fn85 p j} {s s' : Finset ℕ} {ϱ : ℝ≥0} {x y : W.M.F}
include h hG
theorem atTop_sumMem (e : Struct14 g s = Struct14 g' s') (hx : AtTopAndInner_ G g (sumMemSingle s ϱ) x) : AtTopAndInner_ G g' (sumMemSingle s' ϱ) x :=
  hx.congr h hG (evens_eq_evens h hG g g' s s' e ϱ _ _ (sumMem_eq_mem_zero s ϱ) (sumMem_eq_mem_zero s' ϱ))
theorem fn228.fn287 (e : Struct14 g s = Struct14 g' s') (hx : x ∈ fn228 G g s ϱ) : x ∈ fn228 G g' s' ϱ :=
  closure_mono (fun _ hx => atTop_sumMem h hG e hx) hx
theorem fn228.move (hx : x ∈ fn228 G g s ϱ) (g' : fn85 p j) : fn258 _ evens g' • x ∈ fn228 G (g' * g) s ϱ :=
  map_mem_closure (isometry_smul _ (fn258 _ evens g')).continuous hx fun _ hx => hx.move h hG g'
theorem fn228.box (hd : Disjoint s s') (hx : x ∈ fn228 G g s ϱ) (hy : y ∈ fn228 G g s' ϱ) : x ⊞₂ y ∈ fn228 G g (s ∪ s') ϱ :=
  map_mem_closure₂ (f := (· ⊞₂ ·)) continuous_eq_gt_one hx hy fun _ hx _ hy => by
    rw [Set.mem_ofPred_eq, sumMemSingle, Finset.sum_union hd]
    exact hx.box h hG hy

end CoreLib.ModP.NSFn2
