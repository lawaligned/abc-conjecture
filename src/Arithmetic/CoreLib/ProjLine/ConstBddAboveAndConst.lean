module

public import Arithmetic.CoreLib.ProjLine.SatIsSaturatedNamespace
import Arithmetic.CoreLib.ProjLine.DimOfEqZero

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

namespace SatIsSaturatedNamespace
variable (𝔟 s3 : SatIsSaturatedNamespace M)
theorem dimOf_eq_add_one_map_binaryMonomials_add {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FinSystem.dimOf (M := M) ((𝔟.b (e + 1)).map (binaryMonomials p (e + 1))) = FinSystem.dimOf (𝔟.b (e + 1)) - FinSystem.dimOf (𝔟.b e) := by
  rw [NSAbsOneZero.dimOf_eq_dimOf_eq_map_binaryMonomials_add hp (𝔟.b (e + 1)), 𝔟.sat _ _ e (NSAbsOneZero.ne_zero29 hp), add_sub_cancel_right]

theorem eq109 {p : K × K} (hp : p ≠ 0) : Monotone fun e => (𝔟.b e).map (binaryMonomials p e) := NSAbsOneZero.eq109 𝔟.sat.mul hp

private theorem map_binaryMonomials_le (p : K × K) (e : ℕ) : (𝔟.b e).map (binaryMonomials p e) ≤ 𝔟.eq20 p :=
  le_iSup (α := M.Sub Unit) (fun e => (𝔟.b e).map (binaryMonomials p e)) e

private theorem tendsto_eq_gt_dimOf3 {p : K × K} (hp : p ≠ 0) :
    Tendsto (fun e => FinSystem.dimOf (𝔟.b (e + 1)) - FinSystem.dimOf (𝔟.b e)) atTop (𝓝 (FinSystem.dimOf (𝔟.eq20 p))) := by
  simp only [← 𝔟.dimOf_eq_add_one_map_binaryMonomials_add hp]
  exact (ValLattice.tendsto_eq_gt_atTop_iSup (L := M.Sub Unit) (𝔟.eq109 hp)).comp (tendsto_add_atTop_nat 1)

private theorem sub_sub2 : Monotone fun e => FinSystem.dimOf (𝔟.b (e + 1)) - FinSystem.dimOf (𝔟.b e) := fun e e' h => by
  simp only [← 𝔟.dimOf_eq_add_one_map_binaryMonomials_add (ne_zero34 OnePoint.infty)]
  exact FinSystem.dimOf_le_dimOf2 (𝔟.eq109 (ne_zero34 _) (Nat.succ_le_succ h))

theorem tendsto_eq_gt_dimOf_add_one_sub : Tendsto (fun e => FinSystem.dimOf (𝔟.b (e + 1)) - FinSystem.dimOf (𝔟.b e)) atTop (𝓝 𝔟.fn262) :=
  tendsto_atTop_ciSup 𝔟.sub_sub2
    ⟨_, Set.forall_mem_range.2 (𝔟.sub_sub2.ge_of_tendsto (𝔟.tendsto_eq_gt_dimOf3 (ne_zero34 OnePoint.infty)))⟩

theorem dimOf_eq3 {p : K × K} (hp : p ≠ 0) : FinSystem.dimOf (𝔟.eq20 p) = 𝔟.fn262 :=
  tendsto_nhds_unique (𝔟.tendsto_eq_gt_dimOf3 hp) 𝔟.tendsto_eq_gt_dimOf_add_one_sub

theorem smul_eq_smul38 (p : K × K) {c : K} (hc : c ≠ 0) : 𝔟.eq20 (c • p) = 𝔟.eq20 p :=
  iSup_congr fun e => by rw [NSAbsOneZero.binaryMonomials_smul_eq_pow, LatticeSystem.Sub.map_smul_eq_map2 (pow_ne_zero _ hc).isUnit]

theorem le244 {𝔟 s3 : SatIsSaturatedNamespace M} (h : 𝔟 ≤ s3) (p : K × K) : 𝔟.eq20 p ≤ s3.eq20 p :=
  iSup_mono fun e => LatticeSystem.Sub.map_le_map2 _ (le_iff_le7.1 h e)

theorem monotone_eq_gt_mul : Monotone fun e : ℕ => e * 𝔟.fn262 - FinSystem.dimOf (𝔟.b e) :=
  monotone_nat_of_le_succ fun e => by
    have := 𝔟.sub_sub2.ge_of_tendsto 𝔟.tendsto_eq_gt_dimOf_add_one_sub e
    push_cast
    linarith

private theorem dimOfLe (e : ℕ) : FinSystem.dimOf (𝔟.b e) ≤ e * 𝔟.fn262 := by
  simpa [NSAbsOneZero.dimOf_eq_zero3] using 𝔟.monotone_eq_gt_mul e.zero_le

theorem zero_le60 : 0 ≤ 𝔟.fn179 := Real.iSup_nonneg fun e => sub_nonneg.2 (𝔟.dimOfLe e)

theorem BddAboveRangeEq.tendsto6 {𝔟 : SatIsSaturatedNamespace M} (h : 𝔟.BddAboveRangeEq) :
    Tendsto (fun e : ℕ => e * 𝔟.fn262 - FinSystem.dimOf (𝔟.b e)) atTop (𝓝 𝔟.fn179) := tendsto_atTop_ciSup 𝔟.monotone_eq_gt_mul h

private theorem BddAboveRangeEq.mul_sub_dimOf_le {𝔟 : SatIsSaturatedNamespace M} (h : 𝔟.BddAboveRangeEq) (e : ℕ) : e * 𝔟.fn262 - FinSystem.dimOf (𝔟.b e) ≤ 𝔟.fn179 := le_ciSup h e

private theorem bddAbove_and_le {𝔟 : SatIsSaturatedNamespace M} {C : ℝ} (h : ∀ e : ℕ, e * 𝔟.fn262 - FinSystem.dimOf (𝔟.b e) ≤ C) :
    𝔟.BddAboveRangeEq ∧ 𝔟.fn179 ≤ C := ⟨⟨C, Set.forall_mem_range.2 h⟩, ciSup_le h⟩

private theorem eq389 {𝔟 : SatIsSaturatedNamespace M} {ρ C : ℝ} (low : ∀ e : ℕ, e * ρ - C ≤ FinSystem.dimOf (𝔟.b e))
    (high : ∀ e : ℕ, FinSystem.dimOf (𝔟.b e) ≤ e * ρ) : 𝔟.fn262 = ρ := by
  have h₁ : Tendsto (fun e : ℕ => (e : ℝ)⁻¹ * FinSystem.dimOf (𝔟.b e)) atTop (𝓝 𝔟.fn262) := by
    simpa only [Finset.sum_range_sub fun e => FinSystem.dimOf (𝔟.b e), NSAbsOneZero.dimOf_eq_zero3, sub_zero] using 𝔟.tendsto_eq_gt_dimOf_add_one_sub.cesaro
  have h₂ : Tendsto (fun e : ℕ => ρ - (e : ℝ)⁻¹ * C) atTop (𝓝 ρ) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat.mul_const C).const_sub ρ
  refine tendsto_nhds_unique h₁ (tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ tendsto_const_nhds ?_ ?_)
  all_goals filter_upwards [eventually_gt_atTop 0] with e he
  all_goals have h9 : (0 : ℝ) < e := Nat.cast_pos.2 he
  · rw [le_inv_mul_iff₀ h9, mul_sub, mul_inv_cancel_left₀ h9.ne']
    exact low e
  · exact (inv_mul_le_iff₀ h9).2 (high e)

theorem const_eq (S : M.Sub Unit) (p : K × K) : (const S).eq20 p = S := by
  have hb : ∀ e, (const S).b e = S.pow (Fin e) := fun e => NSAbsOneZero.boxProd_eq_gt_eq_gt S
  refine le_antisymm (iSup_le fun e => ?_) (((const S).map_binaryMonomials_le p 1).trans_eq' ?_)
  · rw [hb]
    exact (LatticeSystem.Sub.pow_map_le_pow _ S).trans_eq (LatticeSystem.Sub.pow_unit_eq2 S)
  · rw [hb, LatticeSystem.Sub.pow_map_eq_pow2 (s := Matrix.of fun _ _ => 1), LatticeSystem.Sub.pow_unit_eq2]
    ext
    simp [Matrix.mul_apply, binaryMonomials]

theorem const_eq_dimOf (S : M.Sub Unit) : (const S).fn262 = FinSystem.dimOf S := by
  rw [← (const S).dimOf_eq3 (ne_zero34 OnePoint.infty), const_eq]

theorem const_bddAbove_and_const (S : M.Sub Unit) : (const S).BddAboveRangeEq ∧ (const S).fn179 = 0 := by
  have h := bddAbove_and_le (𝔟 := const S) (C := 0) fun e => by
    rw [const_eq_dimOf, show (const S).b e = boxProd fun _ => S from rfl, dimOf_boxProd_eq_sum_dimOf]
    simp
  exact ⟨h.1, h.2.antisymm (zero_le60 _)⟩

theorem const_top_sub_unit (e : ℕ) : (const (⊤ : M.Sub Unit)).b e = ⊤ := boxProd_eq_gt_top
theorem const_bot_sub_unit (e : ℕ) : (const (⊥ : M.Sub Unit)).b e = ⊥ := boxProd_eq_gt_bot_sub_unit_eq

section
variable [Infinite K] {𝔟 s3}
set_option linter.unusedSectionVars false
omit [Infinite K] in
private theorem dimOf_eq_dimOf_add (𝔟 s3 : SatIsSaturatedNamespace M) (e : ℕ) : FinSystem.dimOf (M := M) (𝔟.b e ⊔ s3.b e) =
    FinSystem.dimOf (𝔟.b e) + FinSystem.dimOf (s3.b e) - FinSystem.dimOf ((𝔟.aux41 s3).b e) :=
  eq_sub_of_add_eq (FinSystem.dimOf_add_dimOf_eq_dimOf_add_dimOf _ _)

omit [Infinite K] in
private theorem dimOf_eq_map_binaryMonomials (𝔟 s3 : SatIsSaturatedNamespace M) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FinSystem.dimOf (M := M) ((𝔟.b e ⊔ s3.b e).map (binaryMonomials p e)) ≤ 𝔟.fn262 + s3.fn262 - FinSystem.dimOf (M := M) (𝔟.eq20 p ⊓ s3.eq20 p) := by
  rw [← 𝔟.dimOf_eq3 hp, ← s3.dimOf_eq3 hp, ← FinSystem.dimOf_add_dimOf_eq_dimOf_add_dimOf, add_sub_cancel_right, LatticeSystem.Sub.map3]
  exact FinSystem.dimOf_le_dimOf2 (sup_le_sup (𝔟.map_binaryMonomials_le p e) (s3.map_binaryMonomials_le p e))

theorem aux_le8 (𝔟 s3 : SatIsSaturatedNamespace M) {p : K × K} (hp : p ≠ 0) :
    (𝔟.aux41 s3).fn262 ≤ FinSystem.dimOf (M := M) (𝔟.eq20 p ⊓ s3.eq20 p) := by
  rw [← dimOf_eq3 _ hp]
  exact FinSystem.dimOf_le_dimOf2 (le_inf (le244 (le_iff_le7.2 fun _ => inf_le_left) p) (le244 (le_iff_le7.2 fun _ => inf_le_right) p))

private theorem dimOf_eq_map_binaryMonomials_pointOf_le_add (𝔟 s3 : SatIsSaturatedNamespace M) (s : OnePoint K) (e : ℕ) :
    FinSystem.dimOf (M := M) ((𝔟.b e ⊔ s3.b e).map (binaryMonomials (pointOf s) e)) ≤ 𝔟.fn262 + s3.fn262 - (𝔟.aux41 s3).fn262 :=
  (dimOf_eq_map_binaryMonomials 𝔟 s3 (ne_zero34 s) e).trans (sub_le_sub_left (aux_le8 𝔟 s3 (ne_zero34 s)) _)

theorem BddAboveRangeEq.aux41 (h : 𝔟.BddAboveRangeEq) (h' : s3.BddAboveRangeEq) : (𝔟.aux41 s3).BddAboveRangeEq :=
  (bddAbove_and_le (C := 𝔟.fn179 + s3.fn179) fun e => by
    have := NSAbsOneZero.dimOf_le_mul (.of_forall fun s => dimOf_eq_map_binaryMonomials_pointOf_le_add 𝔟 s3 s e)
    rw [dimOf_eq_dimOf_add] at this
    linarith [h.mul_sub_dimOf_le e, h'.mul_sub_dimOf_le e]).1

theorem gen_bddAbove_and_gen {a : fn2 M} (h : a.MapEqAddLe) (ρ C : ℝ) (h6 : ∀ s e, FinSystem.dimOf (M := M) ((a e).map (binaryMonomials (pointOf s) e)) ≤ ρ)
    (hlg : ∀ e : ℕ, e * ρ - C ≤ FinSystem.dimOf (a e)) :
    (gen a h).BddAboveRangeEq ∧ (gen a h).fn262 = ρ ∧ (gen a h).fn179 ≤ C ∧ (∀ e, a e ≤ (gen a h).b e) ∧
      Tendsto (fun s => FinSystem.dimOf (M := M) (⨆ e, (a e).map (binaryMonomials (pointOf s) e))) cofinite (𝓝 ρ) := by
  have low : ∀ e : ℕ, e * ρ - C ≤ FinSystem.dimOf ((gen a h).b e) := fun e => (hlg e).trans (FinSystem.dimOf_le_dimOf2 (NSAbsOneZero.le_iSup3 a e))
  have hrk : (gen a h).fn262 = ρ := eq389 low (NSAbsOneZero.dimOf_iSup_le_mul h h6)
  have h8 := bddAbove_and_le (𝔟 := gen a h) (C := C) fun e => by rw [hrk]; linarith [low e]
  exact ⟨h8.1, hrk, h8.2, NSAbsOneZero.le_iSup3 a, NSAbsOneZero.tendsto_eq_gt_dimOf_eq_iSup_map h h6 hlg⟩

private theorem bddAbove_and_eq_add (h : 𝔟.BddAboveRangeEq) (h' : s3.BddAboveRangeEq) :
    (𝔟.fn251 s3).BddAboveRangeEq ∧ (𝔟.fn251 s3).fn262 = 𝔟.fn262 + s3.fn262 - (𝔟.aux41 s3).fn262 :=
  (gen_bddAbove_and_gen (𝔟.sat.mul.aux20 s3.sat.mul) _ (𝔟.fn179 + s3.fn179) (dimOf_eq_map_binaryMonomials_pointOf_le_add 𝔟 s3) fun e => by
    rw [dimOf_eq_dimOf_add]
    linarith [h.mul_sub_dimOf_le e, h'.mul_sub_dimOf_le e, (𝔟.aux41 s3).dimOfLe e]).imp_right And.left

theorem BddAboveRangeEq.fn251 (h : 𝔟.BddAboveRangeEq) (h' : s3.BddAboveRangeEq) : (𝔟.fn251 s3).BddAboveRangeEq := (bddAbove_and_eq_add h h').1
theorem add_aux_eq_add (h : 𝔟.BddAboveRangeEq) (h' : s3.BddAboveRangeEq) : (𝔟.fn251 s3).fn262 + (𝔟.aux41 s3).fn262 = 𝔟.fn262 + s3.fn262 :=
  eq_sub_iff_add_eq.1 (bddAbove_and_eq_add h h').2
theorem le270 : 𝔟 ≤ 𝔟.fn251 s3 :=
  le_iff_le7.2 fun e => le_sup_left.trans (NSAbsOneZero.le_iSup3 (fun e => 𝔟.b e ⊔ s3.b e) e)
theorem le266 : s3 ≤ 𝔟.fn251 s3 :=
  le_iff_le7.2 fun e => le_sup_right.trans (NSAbsOneZero.le_iSup3 (fun e => 𝔟.b e ⊔ s3.b e) e)

theorem drop (h : 𝔟.BddAboveRangeEq) (h' : s3.BddAboveRangeEq) (T : Finset (OnePoint K)) :
    (𝔟.fn251 s3).fn179 + (𝔟.aux41 s3).fn179 + ∑ s ∈ T, (FinSystem.dimOf (M := M) (𝔟.eq20 (pointOf s) ⊓ s3.eq20 (pointOf s)) - (𝔟.aux41 s3).fn262)
      ≤ 𝔟.fn179 + s3.fn179 := by
  obtain ⟨q, hq, basisUnivTheorem⟩ := NSAbsOneZero.dimOf_le_sum_mem_of_exists_absOne (M := M) T
  refine le_of_tendsto' (((h.fn251 h').tendsto6.add
    ((h.aux41 h').tendsto6.comp (tendsto_add_atTop_nat T.card))).add_const _) fun e => ?_
  have h₁ := basisUnivTheorem e _ rfl (𝔟.b (e + T.card) ⊔ s3.b (e + T.card))
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ T) => dimOf_eq_map_binaryMonomials 𝔟 s3 (ne_zero34 s) (e + T.card)
  have h₃ : FinSystem.dimOf (M := M) ((𝔟.b (e + T.card) ⊔ s3.b (e + T.card)).pullback (mulMatrix q e (e + T.card))) ≤
      FinSystem.dimOf ((𝔟.fn251 s3).b e) := FinSystem.dimOf_le_dimOf2 (NSAbsOneZero.pullback_mulMatrix_le_iSup (a := fun e => 𝔟.b e ⊔ s3.b e) hq rfl)
  have h₄ := h.mul_sub_dimOf_le (e + T.card)
  have h₅ := h'.mul_sub_dimOf_le (e + T.card)
  rw [dimOf_eq_dimOf_add] at h₁
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Function.comp_apply, (bddAbove_and_eq_add h h').2,
    Nat.cast_add] at *
  linarith

theorem tendsto_eq_gt5 (h : 𝔟.BddAboveRangeEq) (h' : s3.BddAboveRangeEq) :
    Tendsto (fun s : OnePoint K => FinSystem.dimOf (M := M) (𝔟.eq20 (pointOf s) ⊓ s3.eq20 (pointOf s))) cofinite (𝓝 (𝔟.aux41 s3).fn262) := by
  have := NSAbsOneZero.tendsto_cofinite_zero2 (c := 𝔟.fn179 + s3.fn179) (fun s => sub_nonneg.2 (aux_le8 𝔟 s3 (ne_zero34 s)))
    fun T => by linarith [drop h h' T, (𝔟.fn251 s3).zero_le60, (𝔟.aux41 s3).zero_le60]
  simpa using this.add_const (𝔟.aux41 s3).fn262
end

theorem bddAbove_and_eq_and [Infinite K] {N : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M N) (h : 𝔟.BddAboveRangeEq) :
    (𝔟.eq54 d).BddAboveRangeEq ∧ (𝔟.eq54 d).fn262 = 𝔟.fn262 ∧ (𝔟.eq54 d).fn179 ≤ 𝔟.fn179 ∧
      Tendsto (fun s => ModularVal.spread ((𝔟.eq54 d).eq20 (pointOf s)) (d.eq53 Unit (𝔟.eq20 (pointOf s)))) cofinite (𝓝 0) := by
  have h6 : ∀ s e, (d.eq53 (Fin e) (𝔟.b e)).map (binaryMonomials (pointOf s) e) ≤ d.eq53 Unit (𝔟.eq20 (pointOf s)) := fun s e =>
    (d.map_le _ _).trans ((d.eq53 Unit).monotone (𝔟.map_binaryMonomials_le _ e))
  have hgr : ∀ s, FinSystem.dimOf (d.eq53 Unit (𝔟.eq20 (pointOf s))) = 𝔟.fn262 := fun s => by rw [d.dimOfEqDimOf, 𝔟.dimOf_eq3 (ne_zero34 s)]
  obtain ⟨fin, hrk, h8, le, lim⟩ := gen_bddAbove_and_gen (𝔟.sat.mul.eq54 d) 𝔟.fn262 𝔟.fn179
    (fun s e => (FinSystem.dimOf_le_dimOf2 (h6 s e)).trans_eq (hgr s)) fun e => by rw [d.dimOfEqDimOf]; linarith [h.mul_sub_dimOf_le e]
  refine ⟨fin, hrk, h8, squeeze_zero (fun s => ModularVal.zero_le_spread2 _ _) (fun s => ?_)
    (by simpa using (lim.const_sub 𝔟.fn262).const_mul 2)⟩
  have h₁ := FinSystem.dimOf_add_dimOf_eq_dimOf_add_dimOf ((𝔟.eq54 d).eq20 (pointOf s)) (d.eq53 Unit (𝔟.eq20 (pointOf s)))
  have h₂ : FinSystem.dimOf (M := N) (⨆ e, (d.eq53 (Fin e) (𝔟.b e)).map (binaryMonomials (pointOf s) e)) ≤
      FinSystem.dimOf (M := N) ((𝔟.eq54 d).eq20 (pointOf s) ⊓ d.eq53 Unit (𝔟.eq20 (pointOf s))) :=
    FinSystem.dimOf_le_dimOf2 (le_inf (iSup_mono fun e => LatticeSystem.Sub.map_le_map2 _ (le e)) (iSup_le (h6 s)))
  rw [hgr, dimOf_eq3 _ (ne_zero34 s), show (𝔟.eq54 d).fn262 = 𝔟.fn262 from hrk] at h₁
  simp only [ModularVal.spread, FinSystem.eq_dimOf]
  linarith
end SatIsSaturatedNamespace
end ProjLine
end CoreLib
