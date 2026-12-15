module

public import Arithmetic.CoreLib.ProjLine.SpreadGenLeMul
import Arithmetic.CoreLib.ModularVal.SpreadEqAddSub
import Arithmetic.CoreLib.RFiltration.InnerIndicStepEqInnerIndicStep

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
namespace ProjLine
namespace NSGenEqAnd
open ModularVal Pred36 MetricCone
variable {K : Type} [Field K] {Λ : Struct34 K} {M : FinSystem.{0} K}

theorem eq_and_sub_le {X I : Type*} [Nonempty I] {ρ : X → X → ℝ} (self : ∀ x, ρ x x = 0)
    (fn103 : ∀ x y w, ρ x w ≤ ρ x y + ρ y w) {g : I → X} {v : I → ℝ} (fn94 : ∀ i j, v i - v j ≤ ρ (g i) (g j)) :
    ∃ c : X → ℝ, (∀ i, c (g i) = v i) ∧ ∀ x y, c x - c y ≤ ρ x y := by
  have bdd : ∀ x, BddBelow (Set.range fun i => v i + ρ x (g i)) := fun x => by
    obtain ⟨j⟩ := ‹Nonempty I›
    exact ⟨v j - ρ (g j) x, Set.forall_mem_range.2 fun i => by linarith [fn94 j i, fn103 (g j) x (g i)]⟩
  refine ⟨fun x => ⨅ i, v i + ρ x (g i), fun j => le_antisymm ?_ (le_ciInf fun i => by linarith [fn94 j i]),
    fun x y => sub_le_comm.1 (le_ciInf fun i => ?_)⟩
  · exact (ciInf_le (bdd _) j).trans_eq (by rw [self, add_zero])
  · linarith [ciInf_le (bdd x) i, fn103 x y (g i)]

theorem sqrt_spread_le_sqrt {L : Type*} [Lattice L] [ModularVal L] (x y w : L) : √(spread x w) ≤ √(spread x y) + √(spread y w) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, (le_add18 x y w).trans ?_⟩
  rw [add_sq, Real.sq_sqrt (zero_le_spread2 x y), Real.sq_sqrt (zero_le_spread2 y w)]
  linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (spread x y))) (Real.sqrt_nonneg (spread y w))]

variable [Infinite K]

theorem eqEq_sub_eqEq_le_nrm_mul_sqrt {f g : ℕ} {𝔞 𝔟 : SatIsSaturatedNamespace M} (ha : 𝔞.BddAboveRangeEq) (hb : 𝔟.BddAboveRangeEq) (s : OnePoint K) (z : M.F) :
    𝔞.eqEqPtMatrixSmul Λ f s z - 𝔟.eqEqPtMatrixSmul Λ g s z ≤ nrm z * √(spread (gen Λ f 𝔞 ha) (gen Λ g 𝔟 hb)) := by
  obtain ⟨arg29, ha', fieldMulEqProdFinPow, -, h6⟩ := aux345 (Λ := Λ) ha (le_max_left f g)
  obtain ⟨x2, hb', mulSubEq, -, fn222⟩ := aux345 (Λ := Λ) hb (le_max_right f g)
  rw [← fieldMulEqProdFinPow, ← mulSubEq, ← h6, ← fn222, spread_eq_add_sub, ← gen_aux_eq_gen, gen_eq3, gen_eq3, gen_eq3, SatIsSaturatedNamespace.eqEqPtMatrixSmul, SatIsSaturatedNamespace.eqEqPtMatrixSmul, ← sub_div,
    div_le_iff₀' (zero_lt23 Λ _), ← mul_assoc, ← nrm_smul_eq_mul_nrm]
  exact SatIsSaturatedNamespace.eqEq_sub_eqEq_le3 (aux213 _) _ _ ha' hb' _

def GenEqAnd (s : OnePoint K) (z : M.F) (c : Pred36 Λ M → ℝ) : Prop :=
  (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.eqEqPtMatrixSmul Λ f s z) ∧ ∀ x y, c x - c y ≤ nrm z * √(spread x y)

theorem genEq_of_exists_pred (s : OnePoint K) (z : M.F) : ∃ c : Pred36 Λ M → ℝ, GenEqAnd s z c := by
  have : Nonempty (ℕ × {𝔟 : SatIsSaturatedNamespace M // 𝔟.BddAboveRangeEq}) := ⟨0, _, (SatIsSaturatedNamespace.const_bddAbove_and_const ⊥).1⟩
  obtain ⟨c, ext, subLe⟩ := eq_and_sub_le (ρ := fun x y : Pred36 Λ M => nrm z * √(spread x y))
    (fun x => by rw [spread_eq_zero, Real.sqrt_zero, mul_zero])
    (fun x y w => (mul_le_mul_of_nonneg_left (sqrt_spread_le_sqrt x y w) (zero_le_nrm z)).trans_eq (mul_add ..))
    (g := fun i : ℕ × {𝔟 : SatIsSaturatedNamespace M // 𝔟.BddAboveRangeEq} => gen Λ i.1 i.2.1 i.2.2) (v := fun i => i.2.1.eqEqPtMatrixSmul Λ i.1 s z)
    fun i j => eqEq_sub_eqEq_le_nrm_mul_sqrt i.2.2 j.2.2 s z
  exact ⟨c, fun f 𝔟 h => ext (f, ⟨𝔟, h⟩), subLe⟩

theorem tendsto_eq_gt_atTop3 {L : Type*} [Lattice L] [ModularVal L] {c : L → ℝ} {C : ℝ}
    (subLe : ∀ x y, c x - c y ≤ C * √(spread x y)) {u : ℕ → L} {x : L} (h : Tendsto (fun n => spread x (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => c (u n)) atTop (𝓝 (c x)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa using h.sqrt.const_mul C))
  exact abs_sub_le_iff.2 ⟨spread_eq_spread2 x (u n) ▸ subLe _ _, subLe _ _⟩

theorem tendsto_eq_gt4 {L : Type*} [Lattice L] [ModularVal L] {u : ℕ → L} {x : L}
    (h : Tendsto (fun n => spread x (u n)) atTop (𝓝 0)) : Tendsto (fun n => val (u n)) atTop (𝓝 (val x)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => (abs_sub_abs_le3 _ _).trans_eq (spread_eq_spread2 _ x)) h)

theorem bddAbove_le_and_tendsto {x y : Pred36 Λ M} (h : y ≤ x) : ∃ (f : ℕ → ℕ) (𝔞 𝔟 : ℕ → SatIsSaturatedNamespace M) (ha : ∀ n, (𝔞 n).BddAboveRangeEq)
    (hb : ∀ n, (𝔟 n).BddAboveRangeEq), (∀ n, 𝔟 n ≤ 𝔞 n) ∧ Tendsto (fun n => spread x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) ∧
      Tendsto (fun n => spread y (gen Λ (f n) (𝔟 n) (hb n))) atTop (𝓝 0) := by
  choose f 𝔞 𝔟 ha hb x3 ny using fun n : ℕ => spread_gen_le_and_spread_gen_le x y (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨f, 𝔞, fun n => (𝔞 n).aux41 (𝔟 n), ha, fun n => (ha n).aux41 (hb n), fun n => SatIsSaturatedNamespace.le_iff_le7.2 fun _ => inf_le_left,
    squeeze_zero (fun _ => zero_le_spread2 _ _) x3 lim,
    squeeze_zero (fun _ => zero_le_spread2 _ _) (fun n => ?_) (by simpa using lim.const_mul 2)⟩
  simpa only [inf_eq_right.2 h, one_div] using (spread_gen_le_mul (x3 n) (ny n)).2

theorem bddAbove_tendsto_eq_gt (x : Pred36 Λ M) : ∃ (f : ℕ → ℕ) (𝔞 : ℕ → SatIsSaturatedNamespace M) (ha : ∀ n, (𝔞 n).BddAboveRangeEq),
    Tendsto (fun n => spread x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) := by
  obtain ⟨f, 𝔞, -, ha, -, -, lim, -⟩ := bddAbove_le_and_tendsto (le_refl x)
  exact ⟨f, 𝔞, ha, lim⟩

section Level
omit [Infinite K]
variable (𝔟 : SatIsSaturatedNamespace M) (f : ℕ) (s : OnePoint K)

theorem eqEq_zero_eq_eqEq (z : M.F) : 𝔟.eqEqPtMatrixSmul Λ 0 s z = 𝔟.eqEq3 (ptMatrix s) z := by
  simp [SatIsSaturatedNamespace.eqEqPtMatrixSmul, Struct34.Q]

theorem eqEq_oneOne_eq_eqEq (z : M.F) : 𝔟.eqEqPtMatrixSmul (Struct34.one_one K) f s z = 𝔟.eqEq3 (ptMatrix s) z := by
  simp [SatIsSaturatedNamespace.eqEqPtMatrixSmul]

theorem eqEq_zero_eq_zero3 : 𝔟.eqEqPtMatrixSmul Λ f s 0 = 0 := by
  rw [SatIsSaturatedNamespace.eqEqPtMatrixSmul, MetricCone.smul_zero_eq_zero, SatIsSaturatedNamespace.eqEq_zero_eq_zero2 (aux213 _), zero_div]

theorem eqEq_aux_eq_eqEq_add_mul (z : M.F) (a : ℝ) : 𝔟.eqEqPtMatrixSmul Λ f s (z.aux30 a) = 𝔟.eqEqPtMatrixSmul Λ f s z + a * 𝔟.fn262 := by
  have hQ := (zero_lt23 Λ f).ne'
  have e : Λ.Q f • z.aux30 a = (Λ.Q f • z).aux30 (Λ.Q f * a) := RFiltration.ext (funext fun b => by
    rw [RFiltration.aux_step_eq_step_sub, RFiltration.smul_step_step (Λ.zero_lt26 f).ne', RFiltration.smul_step_step (Λ.zero_lt26 f).ne', RFiltration.aux_step_eq_step_sub, sub_div,
      mul_div_cancel_left₀ _ hQ])
  rw [SatIsSaturatedNamespace.eqEqPtMatrixSmul, SatIsSaturatedNamespace.eqEqPtMatrixSmul, e, SatIsSaturatedNamespace.eqEq_aux_eq_eqEq_add_mul2 (aux213 _), add_div, mul_assoc, mul_div_cancel_left₀ _ hQ]

theorem eqEq_sub_eqEq_le2 {x2 : SatIsSaturatedNamespace M} (h : x2 ≤ 𝔟) {z z' : M.F} (hz : ∀ a, z.step a ≤ z'.step a) :
    𝔟.eqEqPtMatrixSmul Λ f s z - x2.eqEqPtMatrixSmul Λ f s z ≤ 𝔟.eqEqPtMatrixSmul Λ f s z' - x2.eqEqPtMatrixSmul Λ f s z' := by
  simp only [SatIsSaturatedNamespace.eqEqPtMatrixSmul, ← sub_div]
  refine div_le_div_of_nonneg_right (SatIsSaturatedNamespace.eqEq_sub_eqEq_le_eqEq_sub_eqEq (aux213 _) _ _ h fun a => ?_) (zero_lt23 Λ f).le
  rw [RFiltration.smul_step_step (Λ.zero_lt26 f).ne', RFiltration.smul_step_step (Λ.zero_lt26 f).ne']
  exact hz _

theorem subZero_ptMatrix_eq : 𝔟.eq20 (subZeroOne (ptMatrix s)) = 𝔟.eq20 (pointOf s) := by
  rcases subZero_ptMatrix_eq_pointOf s with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, SatIsSaturatedNamespace.smul_eq_smul38 _ _ (neg_ne_zero.2 one_ne_zero)]

theorem eqEq_oneOne_eq_inner_ {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.eqEqPtMatrixSmul (Struct34.one_one K) f s z = inner_ (RFiltration.indic (𝔟.at (Struct34.one_one K) f s)) z := by
  rw [eqEq_oneOne_eq_eqEq, SatIsSaturatedNamespace.eqEq_eq_inner__indic2 (aux213 _) _ h₀ h₁, subZero_ptMatrix_eq, SatIsSaturatedNamespace.at, Struct34.oneOne_eq3]
end Level

namespace GenEqAnd
variable {s : OnePoint K} {z z' : M.F} {c c' : Pred36 Λ M → ℝ}

theorem tendsto6 (h : GenEqAnd s z c) {x : Pred36 Λ M} {f : ℕ → ℕ} {𝔞 : ℕ → SatIsSaturatedNamespace M} {ha : ∀ n, (𝔞 n).BddAboveRangeEq}
    (lim : Tendsto (fun n => spread x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0)) :
    Tendsto (fun n => (𝔞 n).eqEqPtMatrixSmul Λ (f n) s z) atTop (𝓝 (c x)) := by
  simpa only [h.1] using tendsto_eq_gt_atTop3 h.2 lim

theorem fn274 (h : GenEqAnd s z c) (S : M.Sub Unit) : c (fn274 Λ S) = inner_ (RFiltration.indic S) z := by
  rw [eq_gen_const_constBdd_one, h.1, eqEq_zero_eq_eqEq, SatIsSaturatedNamespace.const_eqEq_eq_inner_ (aux213 _)]

theorem trivObj (h : GenEqAnd s 0 c) (x : Pred36 Λ M) : c x = 0 := by
  obtain ⟨f, 𝔞, ha, lim⟩ := bddAbove_tendsto_eq_gt x
  exact tendsto_nhds_unique (by simpa only [eqEq_zero_eq_zero3] using h.tendsto6 lim) tendsto_const_nhds

theorem aux30 {a : ℝ} (h : GenEqAnd s z c) (h' : GenEqAnd s (z.aux30 a) c') (x : Pred36 Λ M) :
    c' x = c x + a * val x := by
  obtain ⟨f, 𝔞, ha, lim⟩ := bddAbove_tendsto_eq_gt x
  refine tendsto_nhds_unique (h'.tendsto6 lim) ?_
  simpa only [eqEq_aux_eq_eqEq_add_mul, gen_eq3] using (h.tendsto6 lim).add ((tendsto_eq_gt4 lim).const_mul a)

theorem sub_sub2 (h : GenEqAnd s z c) (h' : GenEqAnd s z' c') {x y : Pred36 Λ M} (hxy : y ≤ x)
    (hz : ∀ a, z.step a ≤ z'.step a) : c x - c y ≤ c' x - c' y := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb, le, lx, ly⟩ := bddAbove_le_and_tendsto hxy
  exact le_of_tendsto_of_tendsto' ((h.tendsto6 lx).sub (h.tendsto6 ly)) ((h'.tendsto6 lx).sub (h'.tendsto6 ly))
    fun n => eqEq_sub_eqEq_le2 _ _ _ (le n) hz

theorem eq_inner__indic_one {c : Pred36 (Struct34.one_one K) M → ℝ} (h : GenEqAnd s z c) {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥) (x : Pred36 (Struct34.one_one K) M) : c x = inner_ (RFiltration.indic (x.1 s)) z := by
  obtain ⟨f, 𝔞, ha, lim⟩ := bddAbove_tendsto_eq_gt x
  have subLe : ∀ S T : M.Sub Unit, inner_ (RFiltration.indic S) z - inner_ (RFiltration.indic T) z ≤ nrm z * √(spread S T) := fun S T => by
    rw [inner__eq_inner_ _ z, inner__eq_inner_ _ z, ← RFiltration.dist_indic_pow_eq_spread, Real.sqrt_sq dist_nonneg]
    exact inner__sub_inner__le_nrm_mul_dist ..
  have fib : Tendsto (fun n => spread (x.1 s) ((𝔞 n).at (Struct34.one_one K) (f n) s)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => zero_le_spread2 _ _) (fun n => (spread_le_iff_spread x (gen _ (f n) (𝔞 n) (ha n)) _).1 le_rfl s) lim
  refine tendsto_nhds_unique (h.tendsto6 lim) ?_
  simpa only [eqEq_oneOne_eq_inner_ _ _ _ h₀ h₁] using tendsto_eq_gt_atTop3 (c := fun S => inner_ (RFiltration.indic S) z) subLe fib
end GenEqAnd

end NSGenEqAnd
end ProjLine
end CoreLib
