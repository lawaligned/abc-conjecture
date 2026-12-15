module

public import Arithmetic.CoreLib.ProjLine.SumEqSumMemInner

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
namespace NSAddOneEq
variable {K : Type} [Field K] [Infinite K] {Λ : Struct34 K} {M : FinSystem.{0} K}

theorem eqEq_sub_eqEq_field (s : OnePoint K) (z z' : M.F) (ξ field47 : DefEqEq Λ M) :
    DefEqEq.eqEq3 s z ξ - DefEqEq.eqEq3 s z' field47 ≤ dist z z' * nrm ξ + nrm z' * dist ξ field47 := by
  linarith [DefEqEq.eqEq_sub_eqEq_le_dist_mul ξ s z z', DefEqEq.eqEq_sub_eqEq_le_nrm_mul_dist ξ field47 s z']

theorem tendsto_eq_gt14 {α : Type*} {l : Filter α} (s : OnePoint K) {z : α → M.F} {y : M.F} {ξ : α → DefEqEq Λ M}
    {η : DefEqEq Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i => DefEqEq.eqEq3 s (z i) (ξ i)) l (𝓝 (DefEqEq.eqEq3 s y η)) := by
  have up : Tendsto (fun i => DefEqEq.eqEq3 s y η + (dist (z i) y * nrm (ξ i) + nrm y * dist (ξ i) η)) l
      (𝓝 (DefEqEq.eqEq3 s y η + (dist y y * nrm η + nrm y * dist η η))) := by
    unfold nrm
    exact (((hz.dist tendsto_const_nhds).mul (hξ.dist tendsto_const_nhds)).add
      ((hξ.dist tendsto_const_nhds).const_mul _)).const_add _
  have low : Tendsto (fun i => DefEqEq.eqEq3 s y η - (dist y (z i) * nrm η + nrm (z i) * dist η (ξ i))) l
      (𝓝 (DefEqEq.eqEq3 s y η - (dist y y * nrm η + nrm y * dist η η))) := by
    unfold nrm
    exact (((tendsto_const_nhds.dist hz).mul_const _).add
      ((hz.dist tendsto_const_nhds).mul (tendsto_const_nhds.dist hξ))).const_sub _
  simp only [dist_self, zero_mul, mul_zero, add_zero, sub_zero] at up low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low up
    (fun i => by linarith [eqEq_sub_eqEq_field s y (z i) η (ξ i)]) fun i => by linarith [eqEq_sub_eqEq_field s (z i) y (ξ i) η]

theorem tendsto_eq_gt_inner__inner_ {α X : Type*} [MetricSpace X] [MetricCone X] {l : Filter α} {x y : α → X} {a b : X}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i => inner_ (x i) (y i)) l (𝓝 (inner_ a b)) := by
  unfold inner_ nrm
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2

variable {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → DefEqEq Λ M}

theorem cauchySeq4 (H : ∀ n, DefEqEq.LeInner_ N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  have sum : Tendsto (fun m : ℕ × ℕ => ∑ v ∈ N, dist (z m.1 v) (z m.2 v)) atTop (𝓝 (∑ v ∈ N, dist (y v) (y v))) :=
    tendsto_finsetSum N fun v fn94 =>
      ((hz v fn94).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_fst)).dist
        ((hz v fn94).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_snd))
  simp only [dist_self, Finset.sum_const_zero] at sum
  exact cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun m => (H m.1).dist_le4 (H m.2)) sum)

theorem leInner3 (H : ∀ n, DefEqEq.LeInner_ N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : DefEqEq Λ M} (hg : Tendsto h atTop (𝓝 g)) : DefEqEq.LeInner_ N y g := by
  have le : ∀ ξ : DefEqEq Λ M, ξ.NeDefDefEq → DefEqEq.sum3 N y ξ ≤ inner_ ξ g := fun ξ hξ =>
    le_of_tendsto_of_tendsto' ((tendsto_finsetSum N fun v fn94 =>
      tendsto_eq_gt14 v (hz v fn94) tendsto_const_nhds).sub_const ξ.fn179) (tendsto_eq_gt_inner__inner_ tendsto_const_nhds hg)
      fun n => (H n).le ξ hξ
  have dg : Tendsto (fun n => (h n).fn179) atTop (𝓝 (∑ v ∈ N, DefEqEq.eqEq3 v (y v) g - inner_ g g)) := by
    refine ((tendsto_finsetSum N fun v fn94 => tendsto_eq_gt14 v (hz v fn94) hg).sub (tendsto_eq_gt_inner__inner_ hg hg)).congr fun n => ?_
    have := (H n).eq
    rw [DefEqEq.sum3] at this
    rw [inner__eq_nrm_pow2]
    linarith
  have Dg : Tendsto (fun n => (h n).integralStepDef) atTop (𝓝 (ENNReal.ofReal (∑ v ∈ N, DefEqEq.eqEq3 v (y v) g - inner_ g g))) :=
    (ENNReal.tendsto_ofReal dg).congr fun n => ENNReal.ofReal_toReal (H n).fin
  have eq73 := (g.integralStep_le_liminf_eq h hg).trans_eq Dg.liminf_eq
  have fin : g.NeDefDefEq := ne_top_of_le_ne_top ENNReal.ofReal_ne_top eq73
  have le97 : g.fn179 ≤ ∑ v ∈ N, DefEqEq.eqEq3 v (y v) g - inner_ g g :=
    ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' dg fun n => ENNReal.toReal_nonneg) eq73
  refine ⟨fin, le, le_antisymm ((le g fin).trans_eq (inner__eq_nrm_pow2 g)) ?_⟩
  rw [DefEqEq.sum3, ← inner__eq_nrm_pow2]
  linarith

omit [Infinite K] in
theorem add_one_eq_one (f : ℕ) (s : OnePoint K) : Λ.up (f + 1) s = Λ.up f (Λ.up 1 s) := by
  cases s <;> rfl

omit [Infinite K] in
theorem zero_eq13 (s : OnePoint K) : Λ.up 0 s = s := by
  cases s <;> rfl

omit [Infinite K] in
theorem add_one_eq_mul (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by simp [Struct34.Q, pow_succ']

omit [Infinite K] in
theorem injective11 (f : ℕ) : Function.Injective (Λ.fn21 f) := Function.LeftInverse.injective (Λ.eq196 f)

theorem frobIter_pow_eq (f : ℕ) (ξ : DefEqEq Λ M) (s : OnePoint K) : (DefEqEq.frobIter^[f] ξ).eq20 s = ξ.eq20 (Λ.up f s) := by
  induction f generalizing s with
  | zero => rw [zero_eq13, Function.iterate_zero_apply]
  | succ f ih => rw [Function.iterate_succ_apply', DefEqEq.eq_one15, ih, add_one_eq_one f]

theorem inner__frobIter_pow_frobIter (f : ℕ) (ξ η : DefEqEq Λ M) (s : OnePoint K) (x : M.F) :
    inner_ (DefEqEq.frobIter^[f] ξ) (DefEqEq.frobIter^[f] η) = inner_ ξ η ∧ (DefEqEq.frobIter^[f] ξ).integralStepDef = Λ.Q f * ξ.integralStepDef ∧
      DefEqEq.eqEq3 s (Λ.Q f • x) (DefEqEq.frobIter^[f] ξ) = Λ.Q f * DefEqEq.eqEq3 (Λ.up f s) x ξ := by
  induction f generalizing s with
  | zero => simp [Struct34.Q, zero_eq13]
  | succ f ih =>
    obtain ⟨h₁, h₂, h₃⟩ := DefEqEq.inner__frobIter_eq_inner_ (DefEqEq.frobIter^[f] ξ) (DefEqEq.frobIter^[f] η) s (Λ.Q f • x)
    obtain ⟨k₁, k₂, k₃⟩ := ih (Λ.up 1 s)
    simp only [Function.iterate_succ_apply', add_one_eq_mul, mul_smul, add_one_eq_one f]
    rw [h₁, h₂, h₃, k₁, k₂, k₃]
    push_cast
    exact ⟨rfl, (mul_assoc ..).symm, (mul_assoc ..).symm⟩

variable [DecidableEq (OnePoint K)]

theorem sum_insert_eq_eqEq {s : OnePoint K} (hs : s ∉ N) {y' : OnePoint K → M.F} (e : ∀ v ∈ N, y' v = y v) (ξ : DefEqEq Λ M) :
    DefEqEq.sum3 (insert s N) y' ξ = DefEqEq.eqEq3 s (y' s) ξ + DefEqEq.sum3 N y ξ := by
  rw [DefEqEq.sum3, DefEqEq.sum3, Finset.sum_insert hs, Finset.sum_congr rfl fun v fn94 => congrArg (DefEqEq.eqEq3 v · ξ) (e v fn94),
    add_sub_assoc]

theorem sum_image_eq_gt (f : ℕ) (N : Finset (OnePoint K)) (y : OnePoint K → M.F) (ξ : DefEqEq Λ M) :
    DefEqEq.sum3 (N.image (Λ.fn21 f)) (fun v => Λ.Q f • y (Λ.up f v)) (DefEqEq.frobIter^[f] ξ) = Λ.Q f * DefEqEq.sum3 N y ξ := by
  have con := fun s x => (inner__frobIter_pow_frobIter f ξ ξ s x).2.2
  simp only [DefEqEq.sum3, DefEqEq.fn179, (inner__frobIter_pow_frobIter f ξ ξ OnePoint.infty 0).2.1, con, ENNReal.toReal_mul,
    ENNReal.coe_toReal, Finset.sum_image (injective11 f).injOn, Struct34.eq196, mul_sub, Finset.mul_sum]

theorem leInner2 (f : ℕ) {g : DefEqEq Λ M}
    (H : DefEqEq.LeInner_ (N.image (Λ.fn21 f)) (fun v => Λ.Q f • y (Λ.up f v)) (Λ.Q f • DefEqEq.frobIter^[f] g)) :
    DefEqEq.LeInner_ N y g := by
  have Q : (0 : ℝ) < Λ.Q f := Λ.zero_lt26 f
  have spec := fun ξ η : DefEqEq Λ M => inner__frobIter_pow_frobIter f ξ η OnePoint.infty 0
  have fin : ∀ ξ : DefEqEq Λ M, (DefEqEq.frobIter^[f] ξ).NeDefDefEq ↔ ξ.NeDefDefEq := fun ξ => by
    simp [DefEqEq.NeDefDefEq, (spec ξ ξ).2.1, ENNReal.mul_eq_top, (Λ.zero_lt26 f).ne']
  refine ⟨(fin g).1 ?_, fun ξ hξ => ?_, ?_⟩
  · simpa [← mul_smul, (Λ.zero_lt26 f).ne'] using H.fin.smul (Λ.Q f)⁻¹
  · have := H.le _ ((fin ξ).2 hξ)
    rw [sum_image_eq_gt, inner__smul_eq_mul_inner_2, (spec ξ g).1] at this
    exact le_of_mul_le_mul_left this Q
  · have := H.eq
    rw [DefEqEq.sum_smul_eq_mul, sum_image_eq_gt, ← inner__eq_nrm_pow2, inner__smul_eq_inner_, (spec g g).1, inner__eq_nrm_pow2, mul_assoc] at this
    exact mul_left_cancel₀ Q.ne' (mul_left_cancel₀ Q.ne' this)

end NSAddOneEq
end ProjLine
end CoreLib
