module

public import Arithmetic.CoreLib.ProjLine.NrmEqNrm
public import Arithmetic.CoreLib.RFiltration.AuxMemIccZero

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity ModularVal
namespace ProjLine
variable {K : Type} [Field K] [Infinite K] {Λ : Struct34 K} {M : FinSystem.{0} K}

namespace NSAux20

theorem eqEq_bot_pred_eq_zero (s : OnePoint K) (z : M.F) : Pred36.eqEq3 s z (⊥ : Pred36 Λ M) = 0 := by
  rw [← Pred36.bot_sub_unit_eq, Pred36.eqEq_eq_inner_, RFiltration.indic_bot_eq_zero, inner__zero_eq_zero4]
theorem eqEq_top_pred_eq_average (s : OnePoint K) (z : M.F) : Pred36.eqEq3 s z (⊤ : Pred36 Λ M) = z.average := by
  rw [← Pred36.top_sub_unit_eq, Pred36.eqEq_eq_inner_, RFiltration.inner__indic_top_eq_average]
theorem eqEq_indic_eq (s : OnePoint K) (z : M.F) (x : Pred36 Λ M) : DefEqEq.eqEq3 s z (RFiltration.indic x) = Pred36.eqEq3 s z x :=
  RFiltration.integralIoi_indic_eq (eqEq_bot_pred_eq_zero s z) x
theorem eqEq_smul_eq_mul_eqEq (s : OnePoint K) (z : M.F) (a : ℝ≥0) (ξ : DefEqEq Λ M) : DefEqEq.eqEq3 s z (a • ξ) = a * DefEqEq.eqEq3 s z ξ :=
  RFiltration.integralIoi_smul_eq_mul (eqEq_bot_pred_eq_zero s z) a ξ

omit [Infinite K] in
def stepEqStep (c : Struct21 M) (a : ℝ) (ha : 0 < a) : Struct21 M where
  step b := c.step (b / a)
  fin := c.fin.subset (range_subset_iff.2 fun _ => mem_range_self _)
  deg _ := c.deg _
  anti _ _ h := c.anti (div_le_div_of_nonneg_right h ha.le)
  left b := by
    obtain ⟨ε, hε, h⟩ := c.left (b / a)
    refine ⟨ε * a, mul_pos hε ha, fun t ht => h _ ⟨?_, div_le_div_of_nonneg_right ht.2 ha.le⟩⟩
    rw [lt_div_iff₀ ha, sub_mul, div_mul_cancel₀ _ ha.ne']
    exact ht.1
  low := c.low.elim fun b h => ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', h]⟩
  high := c.high.elim fun b h => ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', h]⟩

theorem stepEq_projLine_eq_smul (c : Struct21 M) {a : ℝ≥0} (ha : 0 < a) (f : ℕ) :
    (stepEqStep c a ha).projLineCoreLib Λ f = a • c.projLineCoreLib Λ f :=
  RFiltration.ext (funext fun b => (RFiltration.smul_step_step ha.ne' (c.projLineCoreLib Λ f) b).symm)

omit [Infinite K] in
def stepEqLe (𝔟 : SatIsSaturatedNamespace M) (h : 𝔟.BddAboveRangeEq) : Struct21 M where
  step a := if a ≤ 0 then SatIsSaturatedNamespace.const ⊤ else if a ≤ 1 then 𝔟 else SatIsSaturatedNamespace.const ⊥
  fin := (toFinite {SatIsSaturatedNamespace.const ⊤, 𝔟, SatIsSaturatedNamespace.const ⊥}).subset (range_subset_iff.2 fun a => by split_ifs <;> simp)
  deg a := by split_ifs; exacts [(SatIsSaturatedNamespace.const_bddAbove_and_const _).1, h, (SatIsSaturatedNamespace.const_bddAbove_and_const _).1]
  anti a b hab := by
    have top : ∀ 𝔠 : SatIsSaturatedNamespace M, 𝔠 ≤ SatIsSaturatedNamespace.const ⊤ := fun 𝔠 e => le_top.trans (SatIsSaturatedNamespace.const_top_sub_unit e).ge
    have bot : ∀ 𝔠 : SatIsSaturatedNamespace M, SatIsSaturatedNamespace.const ⊥ ≤ 𝔠 := fun 𝔠 e => (SatIsSaturatedNamespace.const_bot_sub_unit e).le.trans bot_le
    dsimp only
    split_ifs <;> first | exact top _ | exact bot _ | exact le_rfl | linarith
  left a := by
    rcases le_or_gt a 0 with h₀ | h₀
    · exact ⟨1, one_pos, fun t ht => by rw [ite_eq_left h₀, ite_eq_left (ht.2.trans h₀)]⟩
    rcases le_or_gt a 1 with h₁ | h₁
    · refine ⟨a, h₀, fun t ht => ?_⟩
      rw [ite_eq_right h₀.not_ge, ite_eq_left h₁, ite_eq_right (by linarith [ht.1]), ite_eq_left (ht.2.trans h₁)]
    · refine ⟨a - 1, sub_pos.2 h₁, fun t ht => ?_⟩
      rw [ite_eq_right h₀.not_ge, ite_eq_right h₁.not_ge, ite_eq_right (by linarith [ht.1]),
        ite_eq_right (by linarith [ht.1])]
  low := ⟨0, ite_eq_left le_rfl⟩
  high := ⟨2, by rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]⟩

theorem stepEq_projLine_eq_indic (𝔟 : SatIsSaturatedNamespace M) (h : 𝔟.BddAboveRangeEq) (f : ℕ) :
    (stepEqLe 𝔟 h).projLineCoreLib Λ f = RFiltration.indic (Pred36.gen Λ f 𝔟 h) := by
  refine DefEqEq.eq454 _ _ fun s => RFiltration.ext (funext fun a => ?_)
  change SatIsSaturatedNamespace.eq20 (if a ≤ 0 then SatIsSaturatedNamespace.const ⊤ else if a ≤ 1 then 𝔟 else SatIsSaturatedNamespace.const ⊥) _ =
    ((RFiltration.indic (Pred36.gen Λ f 𝔟 h)).step a).1 s
  rw [RFiltration.indic_step_eq_le]
  split_ifs
  exacts [(SatIsSaturatedNamespace.const_eq ..).trans (Pred36.top_pred_one_eq s).symm, rfl, (SatIsSaturatedNamespace.const_eq ..).trans (Pred36.bot_pred_one_eq s).symm]

variable (c c' : Struct21 M) (f : ℕ) (s : OnePoint K) (z z' : M.F)

omit [Infinite K] in
private theorem ptMatrix_det_ne_zero : (ptMatrix s).det ≠ 0 := by rw [ptMatrix_det_eq_one]; exact one_ne_zero
omit [Infinite K] in
private theorem zero_lt26 : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.zero_lt26 f)

private theorem eqEq_eq10 : c.eqEq3 (ptMatrix (Λ.fn21 f s)) (Λ.Q f • z) = Λ.Q f * DefEqEq.eqEq3 s z (c.projLineCoreLib Λ f) := by
  rw [Struct21.eqEq_projLine_eq_eqEq, mul_div_cancel₀ _ (zero_lt26 f).ne']

private theorem sqrt_limUnder_eq_nrm : √(c.limUnderCofiniteEq c) = nrm (c.projLineCoreLib Λ f) := by
  rw [← Struct21.inner__projLine_eq_limUnder (Λ := Λ) c c f, inner__eq_nrm_pow2, Real.sqrt_sq (zero_le_nrm _)]

private theorem sqrtAdd_eq_dist_projLine : c.sqrtAddSub c' = dist (c.projLineCoreLib Λ f) (c'.projLineCoreLib Λ f) := by
  rw [Struct21.sqrtAddSub, ← Struct21.inner__projLine_eq_limUnder (Λ := Λ) c c f, ← Struct21.inner__projLine_eq_limUnder (Λ := Λ) c' c' f,
    ← Struct21.inner__projLine_eq_limUnder (Λ := Λ) c c' f, inner__eq_nrm_pow2, inner__eq_nrm_pow2, ← dist_pow_eq_pow_add, Real.sqrt_sq dist_nonneg]

private theorem subZero_ptMatrix_eq : c.eq20 (subZeroOne (ptMatrix (Λ.fn21 f s))) = (c.projLineCoreLib Λ f).eq20 s := by
  rw [Struct21.projLine_eq_pointOf]
  rcases subZero_ptMatrix_eq_pointOf (Λ.fn21 f s) with e | e
  · rw [e]
  · refine RFiltration.ext (funext fun a => ?_)
    rw [e, ← neg_one_smul K]
    exact (c.step a).smul_eq_smul38 _ (neg_ne_zero.2 one_ne_zero)

private theorem tendsto_onePoint_eq_gt4 :
    Tendsto (fun v : OnePoint K => inner_ z (c.eq20 (pointOf v))) cofinite (𝓝 (inner_ (DefEqEq.fn274 Λ z) (c.projLineCoreLib Λ f))) := by
  have := (DefEqEq.tendsto_eq_gt_inner__cofinite_inner_ (DefEqEq.fn274 Λ z) (c.projLineCoreLib Λ f)).comp
    (Function.LeftInverse.injective (Λ.eq192 f)).tendsto_cofinite
  simpa only [Function.comp_def, DefEqEq.eq556, Struct21.projLine_eq_pointOf, Λ.eq192] using this

theorem eqEq_projLine_add_inner_ : DefEqEq.eqEq3 s z (c.projLineCoreLib Λ f) + inner_ (DefEqEq.fn274 Λ z') (c.projLineCoreLib Λ f) ≤ DefEqEq.eqEq3 s (z ⊞₂ z') (c.projLineCoreLib Λ f) := by
  have := c.eqEq_add_le_eqEq (ptMatrix_det_ne_zero (Λ.fn21 f s)) (Λ.Q f • z) (Λ.Q f • z') (tendsto_onePoint_eq_gt4 (Λ := Λ) c f _)
  rw [← smul_eq_smul, eqEq_eq10, eqEq_eq10, DefEqEq.smul_eq_smul35, inner__smul_eq_mul_inner_, ← mul_add] at this
  exact le_of_mul_le_mul_left this (zero_lt26 f)

theorem eqEq_projLine_le_inner_ : DefEqEq.eqEq3 s z (c.projLineCoreLib Λ f) ≤ inner_ z ((c.projLineCoreLib Λ f).eq20 s) := by
  have := c.eqEq_le_inner_ (ptMatrix_det_ne_zero (Λ.fn21 f s)) (Λ.Q f • z)
  rw [eqEq_eq10, subZero_ptMatrix_eq, inner__smul_eq_mul_inner_] at this
  exact le_of_mul_le_mul_left this (zero_lt26 f)

theorem eqEq_projLine_sub_eqEq_projLine_sub_eqEq : (DefEqEq.eqEq3 s z (c.projLineCoreLib Λ f) - DefEqEq.eqEq3 s z' (c.projLineCoreLib Λ f)) -
    (DefEqEq.eqEq3 s z (c'.projLineCoreLib Λ f) - DefEqEq.eqEq3 s z' (c'.projLineCoreLib Λ f)) ≤ dist z z' * dist (c.projLineCoreLib Λ f) (c'.projLineCoreLib Λ f) := by
  have := c.eqEq_sub_eqEq_sub_eqEq_sub_eqEq (ptMatrix_det_ne_zero (Λ.fn21 f s)) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [eqEq_eq10, eqEq_eq10, eqEq_eq10, eqEq_eq10, MetricCone.dist_smul_eq_mul_dist, sqrtAdd_eq_dist_projLine (Λ := Λ) c c' f, ← mul_sub, ← mul_sub, ← mul_sub,
    mul_assoc] at this
  exact le_of_mul_le_mul_left this (zero_lt26 f)

theorem eqEq_projLine_sub_eqEq : DefEqEq.eqEq3 s z (c.projLineCoreLib Λ f) - DefEqEq.eqEq3 s z' (c.projLineCoreLib Λ f) ≤ dist z z' * nrm (c.projLineCoreLib Λ f) := by
  have := c.eqEq_sub_eqEq_le_dist_mul (ptMatrix_det_ne_zero (Λ.fn21 f s)) (Λ.Q f • z) (Λ.Q f • z')
  rw [eqEq_eq10, eqEq_eq10, MetricCone.dist_smul_eq_mul_dist, sqrt_limUnder_eq_nrm (Λ := Λ) c f, ← mul_sub, mul_assoc] at this
  exact le_of_mul_le_mul_left this (zero_lt26 f)

theorem memIcc_eq_gt_eqEq : MemIccZeroOneSub fun z => DefEqEq.eqEq3 s z (c.projLineCoreLib Λ f) := fun z z' t ht => by
  have := c.memIcc_eqEq (ptMatrix_det_ne_zero (Λ.fn21 f s)) (Λ.Q f • z) (Λ.Q f • z') t ht
  rw [← MetricCone.smul_geodPt_eq_geodPt_smul _ _ _ ht, eqEq_eq10, eqEq_eq10, eqEq_eq10, mul_left_comm, mul_left_comm t, ← mul_add] at this
  exact le_of_mul_le_mul_left this (zero_lt26 f)

theorem inner__projLine_sub_sqrt : inner_ (c.projLineCoreLib Λ f) (c'.projLineCoreLib Λ f) - √(dist z z' ^ 2 + nrm (c.projLineCoreLib Λ f) ^ 2 -
    2 * (DefEqEq.eqEq3 s z' (c.projLineCoreLib Λ f) - DefEqEq.eqEq3 s z (c.projLineCoreLib Λ f))) * nrm (c'.projLineCoreLib Λ f) ≤
      DefEqEq.eqEq3 s z' (c'.projLineCoreLib Λ f) - DefEqEq.eqEq3 s z (c'.projLineCoreLib Λ f) := by
  have := (stepEqStep c (Λ.Q f) (Λ.zero_lt26 f)).dist4 (ptMatrix_det_ne_zero (Λ.fn21 f s)) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [eqEq_eq10, eqEq_eq10, eqEq_eq10, eqEq_eq10, sqrt_limUnder_eq_nrm (Λ := Λ) c' f, ← Struct21.inner__projLine_eq_limUnder (Λ := Λ) _ _ f,
    ← Struct21.inner__projLine_eq_limUnder (Λ := Λ) _ _ f, stepEq_projLine_eq_smul c (Λ.zero_lt26 f), eqEq_smul_eq_mul_eqEq, eqEq_smul_eq_mul_eqEq, inner__eq_nrm_pow2, nrm_smul_eq_mul_nrm,
    inner__smul_eq_mul_inner_, MetricCone.dist_smul_eq_mul_dist] at this
  have root : ∀ d n u v : ℝ, √((Λ.Q f * d) ^ 2 + (Λ.Q f * n) ^ 2 - 2 * (Λ.Q f * (Λ.Q f * u) - Λ.Q f * (Λ.Q f * v))) =
      Λ.Q f * √(d ^ 2 + n ^ 2 - 2 * (u - v)) := fun d n u v => by
    rw [← Real.sqrt_sq (zero_lt26 (Λ := Λ) f).le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (zero_lt26 f).le]
    congr 1
    ring
  rw [root, mul_assoc, ← mul_sub, ← mul_sub] at this
  exact le_of_mul_le_mul_left this (zero_lt26 f)

end NSAux20
end ProjLine
end CoreLib
