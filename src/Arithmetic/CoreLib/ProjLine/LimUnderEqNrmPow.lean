module

public import Arithmetic.CoreLib.ProjLine.ConstEqEqEqInner
import Arithmetic.CoreLib.ProjLine.MulLeInnerTheoremImp
import Arithmetic.CoreLib.ProjLine.InnerFinLeInnerIndic
import Arithmetic.CoreLib.ProjLine.TendstoEqGtInnerInner

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

section NSAuxTruncLe
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 s3 : SatIsSaturatedNamespace M) (c c' : Struct21 M)
include hg
variable [Infinite K]
omit hg in
theorem Struct21.tendsto_onePoint_eq_gt5 :
    Tendsto (fun s : OnePoint K => inner_ (c.eq20 (pointOf s)) (c'.eq20 (pointOf s))) cofinite (𝓝 (c.limUnderCofiniteEq c')) :=
  c.limUnder_eq_mulSum c' ▸ c.tendsto_onePoint_eq_gt3 c'
omit hg in
theorem Struct21.limUnder_le_inner_ {p : K × K} (hp : p ≠ 0) : c.limUnderCofiniteEq c' ≤ inner_ (c.eq20 p) (c'.eq20 p) := by
  rw [c.limUnder_eq_mulSum, ← one_mul (c.mulSumEqGt c')]
  exact (monoMonotone_satIs_eq_gt hp).mul_mulSum_le_inner_ (fun _ => rfl) fun _ => rfl
omit hg in
theorem Struct21.limUnder_eq_nrm_pow {p : K × K} (hp : p ≠ 0) : c.limUnderCofiniteEq c = nrm (c.eq20 p) ^ 2 := by
  rw [c.limUnder_eq_mulSum, ← one_mul (c.mulSumEqGt c)]
  exact (monoMonotone_satIs_eq_gt hp).mul_mulSum_eq_nrm fun _ => rfl
theorem Struct21.mul_limUnder_le_inner_ (q : ℕ) : q * c.limUnderCofiniteEq c' ≤ inner_ (c.fn125 g hg q) (c'.fn125 g hg q) :=
  c.limUnder_eq_mulSum c' ▸ (monoMonotone_satIs_eq_gt2 hg q).mul_mulSum_le_inner_ (fun _ => rfl) fun _ => rfl
theorem Struct21.nrm_pow_eq_mul2 (q : ℕ) : nrm (c.fn125 g hg q) ^ 2 = q * c.limUnderCofiniteEq c :=
  c.limUnder_eq_mulSum c ▸ ((monoMonotone_satIs_eq_gt2 hg q).mul_mulSum_eq_nrm fun _ => rfl).symm
private theorem Struct21.nrm_eq_sqrt_mul (q : ℕ) : nrm (c.fn125 g hg q) = √q * √(c.limUnderCofiniteEq c) := by
  rw [← Real.sqrt_mul q.cast_nonneg, ← c.nrm_pow_eq_mul2 hg, Real.sqrt_sq (zero_le_nrm _)]
private theorem Struct21.dist_le_sqrt_mul_sqrtAdd (q : ℕ) : dist (c.fn125 g hg q) (c'.fn125 g hg q) ≤ √q * c.sqrtAddSub c' := by
  rw [Struct21.sqrtAddSub, ← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_pow_eq_pow_add, c.nrm_pow_eq_mul2 hg, c'.nrm_pow_eq_mul2 hg]
  linarith [Struct21.mul_limUnder_le_inner_ hg c c' q]
omit hg in
theorem Struct21.tendsto_onePoint_eq_gt_inner__pointOf_cofinite (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => inner_ z (c.eq20 (pointOf s))) cofinite (𝓝 r) := c.tendsto_onePoint_eq_gt z
theorem Struct21.eqEq_add_le_eqEq (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => inner_ z' (c.eq20 (pointOf s))) cofinite (𝓝 r)) :
    c.eqEq3 g z + r ≤ c.eqEq3 g (z ⊞₂ z') := by
  refine le_sub_iff_add_le'.1 (NS313.le94 (NS313.tendsto2 r) (c.tendsto_eq_gt_innerInner hg z _) fun q => ?_)
  have := inner__add_inner__inner_ (c.fn125 g hg q) (finEqGtAuxDef z q) (theoremImpStep fun _ => z')
  rw [Struct21.inner_Inner_, finEq_eq_finEq_theoremImp, inner__eq_inner_, inner__eq_inner_ (finEqGtAuxDef z q)]
  linarith [c.mul_le_inner__theoremImp hg hr q]
set_option linter.unusedSectionVars false in
theorem Struct21.eqEq_le_inner_ (z : M.F) : c.eqEq3 g z ≤ inner_ z (c.eq20 (subZeroOne g)) := by
  have hp : subZeroOne g ≠ 0 := fun h => hg (by
    rw [subZeroOne, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have const : ∀ S, (SatIsSaturatedNamespace.const S).eqEq3 g z = inner_ (RFiltration.indic ((SatIsSaturatedNamespace.const S).eq20 (subZeroOne g))) z := fun S => by
    rw [SatIsSaturatedNamespace.const_eqEq_eq_inner_ hg, SatIsSaturatedNamespace.const_eq]
  have bot : inner_ (RFiltration.indic ((SatIsSaturatedNamespace.const ⊥).eq20 (subZeroOne g))) z = 0 := by rw [SatIsSaturatedNamespace.const_eq, RFiltration.indic_bot_eq_zero, inner__zero_eq_zero4]
  rw [c.eqEq_eq_mulSum_eqEq (by rw [SatIsSaturatedNamespace.const_eqEq_eq_inner_ hg, RFiltration.inner__indic_top_eq_average]), inner__eq_inner_,
    (monoMonotone_satIs_eq_gt hp).inner__eq_mulSum_eq_gt_inner__indic (c := c) (fun _ => rfl)]
  exact c.mulSum_le_mulSum ((const _).trans bot) bot (const _) fun a => (c.step a).eqEq_le_inner_ hg z
theorem Struct21.eqEq_sub_eqEq_sub_eqEq_sub_eqEq (z z' : M.F) :
    (c.eqEq3 g z - c.eqEq3 g z') - (c'.eqEq3 g z - c'.eqEq3 g z') ≤ dist z z' * c.sqrtAddSub c' := by
  refine NS313.le94 (u := fun q => c.inner_Inner_ hg z' z q - c'.inner_Inner_ hg z' z q) ?_ (NS313.tendsto2 _) fun q => ?_
  · simpa only [sub_div] using (c.tendsto_eq_gt_innerInner hg z' z).sub (c'.tendsto_eq_gt_innerInner hg z' z)
  have := (inner__sub_inner__sub_inner__add_inner_ (finEqGtAuxDef z q) (finEqGtAuxDef z' q) _ _).trans
    (mul_le_mul_of_nonneg_left (Struct21.dist_le_sqrt_mul_sqrtAdd hg c c' q) dist_nonneg)
  rw [dist_finEq_eq_sqrt, NS313.sqrt_mul_sqrt_mul] at this
  rw [Struct21.inner_Inner_, Struct21.inner_Inner_]
  linarith
theorem Struct21.eqEq_sub_eqEq_le_dist_mul (z z' : M.F) : c.eqEq3 g z - c.eqEq3 g z' ≤ dist z z' * √(c.limUnderCofiniteEq c) := by
  refine NS313.le94 (c.tendsto_eq_gt_innerInner hg z' z) (NS313.tendsto2 _) fun q => ?_
  rw [Struct21.inner_Inner_, inner__eq_inner_, inner__eq_inner_ (finEqGtAuxDef z' q), ← NS313.sqrt_mul_sqrt_mul, ← dist_finEq_eq_sqrt, ← c.nrm_eq_sqrt_mul hg, mul_comm]
  exact inner__sub_inner__le_nrm_mul_dist _ _ _
set_option linter.unusedSectionVars false in
theorem Struct21.memIcc_eqEq : MemIccZeroOneSub (c.eqEq3 g) := fun z z' t ht => by
  refine le_of_tendsto_of_tendsto' (((c.tendsto_eq_gt14 hg z).const_mul _).add ((c.tendsto_eq_gt14 hg z').const_mul _))
    (c.tendsto_eq_gt14 hg _) fun q => ?_
  have := memIcc_inner_ (c.fn125 g hg q) (finEqGtAuxDef z q) (finEqGtAuxDef z' q) t ht
  simp only [← mul_div_assoc, ← add_div, finEq_geodPt_eq_geodPt z z' q ht, inner__eq_inner_ _ (c.fn125 g hg q)]
  exact div_le_div_of_nonneg_right (by linarith) q.cast_nonneg
theorem Struct21.dist4 (z z' : M.F) :
    c.limUnderCofiniteEq c' - √(dist z z' ^ 2 + c.limUnderCofiniteEq c - 2 * (c.eqEq3 g z' - c.eqEq3 g z)) * √(c'.limUnderCofiniteEq c') ≤
      c'.eqEq3 g z' - c'.eqEq3 g z := by
  refine le_of_tendsto_of_tendsto (((((c.tendsto_eq_gt_innerInner hg z z').const_mul 2).const_sub _).sqrt.mul_const _).const_sub _)
    (c'.tendsto_eq_gt_innerInner hg z z') ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  have fn201 := NS313.inner__inner__add_nrm (finEqGtAuxDef z q) (finEqGtAuxDef z' q) (c.fn125 g hg q) (c'.fn125 g hg q)
  have root : dist (finEqGtAuxDef z q) (finEqGtAuxDef z' q) ^ 2 + nrm (c.fn125 g hg q) ^ 2 - 2 * c.inner_Inner_ hg z z' q =
      q * (dist z z' ^ 2 + c.limUnderCofiniteEq c - 2 * (c.inner_Inner_ hg z z' q / q)) := by
    rw [dist_finEq_pow_eq, c.nrm_pow_eq_mul2 hg]
    field_simp
  rw [← Struct21.inner_Inner_, ← Struct21.inner_Inner_, root, Real.sqrt_mul pos.le, c'.nrm_eq_sqrt_mul hg, NS313.sqrt_mul_sqrt_mul] at fn201
  rw [le_div_iff₀' pos]
  linarith [Struct21.mul_limUnder_le_inner_ hg c c' q]
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem SatIsSaturatedNamespace.eqEq_sub_eqEq_le3 (h : 𝔟.BddAboveRangeEq) (h' : s3.BddAboveRangeEq) (z : M.F) :
    𝔟.eqEq3 g z - s3.eqEq3 g z ≤ nrm z * √(𝔟.fn262 + s3.fn262 - 2 * (𝔟.aux41 s3).fn262) := by
  refine NS313.le94 (u := fun q => 𝔟.inner_FinEqIndic g z q - s3.inner_FinEqIndic g z q) ?_ (NS313.tendsto2 _) fun q => ?_
  · simpa only [sub_div] using (𝔟.tendsto_eq_gt_innerFin hg z).sub (s3.tendsto_eq_gt_innerFin hg z)
  have imp2 : dist (RFiltration.indic (𝔟.fn125 g q)) (RFiltration.indic (s3.fn125 g q)) ≤ √q * √(𝔟.fn262 + s3.fn262 - 2 * (𝔟.aux41 s3).fn262) := by
    rw [← Real.sqrt_mul q.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_pow_eq_pow_add, RFiltration.nrm_indic_pow_eq, RFiltration.nrm_indic_pow_eq, RFiltration.inner__indic_eq, (monoMonotone_satIs_eq_gt2 hg q).val_eq,
      (monoMonotone_satIs_eq_gt2 hg q).val_eq]
    linarith [(monoMonotone_satIs_eq_gt2 hg q).aux_le8 𝔟 s3]
  have := (inner__sub_inner__sub_inner__add_inner_ (finEqGtAuxDef z q) (finEqGtAuxDef 0 q) _ _).trans (mul_le_mul_of_nonneg_left imp2 dist_nonneg)
  rw [dist_finEq_eq_sqrt, NS313.sqrt_mul_sqrt_mul] at this
  rw [SatIsSaturatedNamespace.inner_FinEqIndic, SatIsSaturatedNamespace.inner_FinEqIndic, nrm]
  linarith
theorem limUnder_cofinite_eq_gt (c : Struct21 M) (z : M.F) (R : ℕ) (hz : IntegralIn z R) :
    limUnder cofinite (fun s : K => inner_ z (c.eq20 (s, 1))) ≤ c.sub3 g z R ∧
      c.sub3 g z R ≤ inner_ z (c.eq20 (-g 0 1, g 0 0)) := by
  obtain ⟨r, hr⟩ := c.tendsto_onePoint_eq_gt_inner__pointOf_cofinite z
  have zero : c.eqEq3 g 0 = 0 := by simp [Struct21.eqEq3, SatIsSaturatedNamespace.eqEq_zero_eq_zero2 hg, RFiltration.zero_average_eq_zero]
  rw [← c.eqEq_eq_sub2 hg hz, (tendsto_eq_gt_one_cofinite (F := fun p => inner_ z (c.eq20 p)) hr).limUnder_eq]
  exact ⟨by simpa only [zero, zero_add, zero_eq10] using c.eqEq_add_le_eqEq hg 0 z hr, c.eqEq_le_inner_ hg z⟩
end NSAuxTruncLe
end ProjLine
end CoreLib
