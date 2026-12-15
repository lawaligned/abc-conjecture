module

public import Arithmetic.CoreLib.ProjLine.MonoMonotoneSatIsEqGt
public import Arithmetic.CoreLib.ProjLine.InnerFinEqIndic

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem NS313.step_eq_step2 {L : Type*} [ValLattice L] {x : RFiltration L} (hx : (Set.range x.step).Finite) (a : ℝ) :
    ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, x.step s = x.step a := by
  have fin : ((val '' Set.range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  obtain ⟨l, hl, imp2⟩ := (nhdsLT_basis a).eventually_iff.1
    ((x.tendsto_eq_gt_step_lt_step a).eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
  refine ⟨a - l, sub_pos.2 hl, fun s hs => ?_⟩
  rcases hs.2.eq_or_lt with rfl | lt
  · rfl
  have e : val (x.step s) = val (x.step a) := by
    by_contra ne
    exact imp2 ⟨by simpa using hs.1, lt⟩ ⟨Set.mem_image_of_mem _ (Set.mem_range_self s), ne⟩
  exact (ModularVal.eq179 (x.anti lt.le) e.le).symm

private theorem le44 {a b C : ℝ} (h : ∀ δ > 0, a ≤ b + C * δ) : a ≤ b := by
  have lim : Tendsto (fun δ : ℝ => b + C * δ) (𝓝[>] 0) (𝓝 (b + C * 0)) :=
    ((tendsto_id.const_mul C).const_add b).mono_left nhdsWithin_le_nhds
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono h)

namespace Struct21

def stepEqConst (y : M.F) (hy : (Set.range y.step).Finite) : Struct21 M where
  step a := SatIsSaturatedNamespace.const (y.step a)
  fin := (hy.image SatIsSaturatedNamespace.const).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  deg _ := (SatIsSaturatedNamespace.const_bddAbove_and_const _).1
  anti _ _ h _ := boxProd_le_boxProd fun _ => y.anti h
  left a := (NS313.step_eq_step2 hy a).imp fun _ h => ⟨h.1, fun s hs => congrArg _ (h.2 s hs)⟩
  low := (RFiltration.struct_step hy).low.imp fun _ => congrArg _
  high := (RFiltration.struct_step hy).high.imp fun _ => congrArg _

theorem stepEq_eq (y : M.F) (hy) (p : K × K) : (stepEqConst y hy).eq20 p = y :=
  RFiltration.ext (funext fun _ => SatIsSaturatedNamespace.const_eq _ p)

theorem stepEq_eq_theoremImp_eq (y : M.F) (hy) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (stepEqConst y hy).fn125 g hg q = theoremImpStep fun _ => y :=
  RFiltration.ext (funext fun _ => SatIsSaturatedNamespace.const_eq_boxProd_eq_gt _ hg q)

variable (c : Struct21 M)

theorem nrm_eq_sqrt_mulSum {p : K × K} (hp : p ≠ 0) : nrm (c.eq20 p) = √(c.mulSumEqGt c) := by
  rw [← one_mul (c.mulSumEqGt c), (monoMonotone_satIs_eq_gt hp).mul_mulSum_eq_nrm (x := c.eq20 p) fun _ => rfl, Real.sqrt_sq (zero_le_nrm _)]

theorem inner__pointOf_sub_inner_ (z z' : M.F) (s : OnePoint K) :
    inner_ z (c.eq20 (pointOf s)) - inner_ z' (c.eq20 (pointOf s)) ≤ √(c.mulSumEqGt c) * dist z z' := by
  rw [inner__eq_inner_ z, inner__eq_inner_ z', ← c.nrm_eq_sqrt_mulSum (ne_zero34 s)]
  exact inner__sub_inner__le_nrm_mul_dist _ z z'

variable [Infinite K]

theorem tendsto_onePoint_eq_gt2 (y : M.F) (hy) : Tendsto (fun s : OnePoint K => inner_ y (c.eq20 (pointOf s))) cofinite
    (𝓝 ((stepEqConst y hy).mulSumEqGt c)) := by
  simpa only [stepEq_eq] using (stepEqConst y hy).tendsto_onePoint_eq_gt3 c

theorem tendsto_onePoint_eq_gt (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => inner_ z (c.eq20 (pointOf s))) cofinite (𝓝 r) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε => ?_⟩)
  obtain ⟨y, hy, -, imp2⟩ := z.range_step_finite_and_step_eq_top (ε := ε / 4 / (√(c.mulSumEqGt c) + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at imp2
  refine ⟨Metric.ball ((stepEqConst y hy).mulSumEqGt c) (ε / 2), ?_, fun u hu v fn94 =>
    (dist_triangle_right u v _).trans_lt ((add_lt_add hu fn94).trans_eq (add_halves ε))⟩
  rw [mem_map]
  filter_upwards [Metric.tendsto_nhds.1 (c.tendsto_onePoint_eq_gt2 y hy) (ε / 4) (by positivity)] with s hs
  have h₁ := c.inner__pointOf_sub_inner_ z y s
  have h₂ := c.inner__pointOf_sub_inner_ y z s
  rw [dist_comm] at h₂
  rw [Real.dist_eq, abs_lt] at hs
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [dist_nonneg (x := z) (y := y)]

theorem mul_le_inner__theoremImp {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => inner_ z (c.eq20 (pointOf s))) cofinite (𝓝 r)) (q : ℕ) :
    q * r ≤ inner_ (c.fn125 g hg q) (theoremImpStep fun _ => z) := by
  refine le44 (C := q * √(c.mulSumEqGt c) + nrm (c.fn125 g hg q) * √q) fun δ hδ => ?_
  obtain ⟨y, hy, -, imp2⟩ := z.range_step_finite_and_step_eq_top hδ
  have h₁ : r - (stepEqConst y hy).mulSumEqGt c ≤ √(c.mulSumEqGt c) * δ :=
    le_of_tendsto' (hr.sub (c.tendsto_onePoint_eq_gt2 y hy)) fun s =>
      (c.inner__pointOf_sub_inner_ z y s).trans (mul_le_mul_of_nonneg_left imp2.le (Real.sqrt_nonneg _))
  have h₂ := (monoMonotone_satIs_eq_gt2 hg q).mul_mulSum_le_inner_ (c := stepEqConst y hy) (c' := c) (x := (stepEqConst y hy).fn125 g hg q)
    (y := c.fn125 g hg q) (fun _ => rfl) fun _ => rfl
  rw [stepEq_eq_theoremImp_eq, inner__eq_inner_] at h₂
  have sum : dist (theoremImpStep fun _ : Fin q => y) (theoremImpStep fun _ => z) ≤ √q * δ := by
    rw [← Real.sqrt_sq dist_nonneg, dist_theoremImp_pow_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg, dist_comm]
    exact mul_le_mul_of_nonneg_left imp2.le (Real.sqrt_nonneg _)
  have h₃ := (inner__sub_inner__le_nrm_mul_dist (c.fn125 g hg q) _ _).trans (mul_le_mul_of_nonneg_left sum (zero_le_nrm _))
  have h₄ := mul_le_mul_of_nonneg_left h₁ (q.cast_nonneg (α := ℝ))
  linarith

end Struct21
end ProjLine
end CoreLib
