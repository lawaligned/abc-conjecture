module

public import Arithmetic.CoreLib.ProjLine.TendstoEqGtProjLine

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace ProjLine
namespace NSInjInjectiveMem
variable {K : Type} [Field K] {M : FinSystem.{0} K} {k : ℕ} (D : Data2 M k) (Λ : Struct34 K)
variable {nd : Fin k → OnePoint K}

theorem zero_eq_smul_ptMatrix {v : Fin k} {s : OnePoint K} (h : D.mulSum v (pointOf s) = 0) : ∃ c : K, D.g v 0 = c • ptMatrix s 0 := by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨D.g v 0 1, funext fun j => ?_⟩
    fin_cases j
    · simpa [Data2.mulSum, pointOf, ptMatrix] using h
    · simp [ptMatrix]
  | coe a =>
    refine ⟨D.g v 0 0, funext fun j => ?_⟩
    fin_cases j
    · simp [ptMatrix]
    · simpa [Data2.mulSum, pointOf, ptMatrix, eq_neg_iff_add_eq_zero, add_comm] using h

theorem injective3 (hg : ∀ v, D.mulSum v (pointOf (nd v)) = 0) : Function.Injective nd := fun v w e => by
  by_contra ne
  obtain ⟨c, hc⟩ := zero_eq_smul_ptMatrix D (hg v)
  obtain ⟨c', hc'⟩ := zero_eq_smul_ptMatrix D (hg w)
  refine D.field16 ne ?_
  rw [hc, hc', e]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem ptMatrix_one_eq_ptMatrix (s : OnePoint K) (a : Fin 2) : ptMatrix (Λ.up 1 s) 0 a = Λ.φ (ptMatrix s 0 a) := by
  induction s using OnePoint.rec <;> fin_cases a <;> simp [ptMatrix, Struct34.up]

def eqGtSmulEq (inj : Function.Injective nd) (f : ℕ) : Data2 M k :=
  eq42 ((injective11 Λ f).comp inj) (fun v => Λ.Q f • D.z v) (fun v => Λ.q ^ f * D.R v)
    fun v => (D.int v).smul (Λ.q ^ f)

variable [Infinite K] (inj : Function.Injective nd) (hg : ∀ v, D.mulSum v (pointOf (nd v)) = 0)

include hg in
theorem eqGt_inj_pointOf_eq (f : ℕ) (s : OnePoint K) :
    (eqGtSmulEq D Λ inj f).eqGtTheoremPred.eq20 (pointOf (Λ.fn21 f s)) = Λ.Q f • D.eqGtTheoremPred.eq20 (pointOf s) := by
  induction f with
  | zero =>
    have := smul_eq_aux_sum (eqGtSmulEq D Λ inj 0) D (Function.Embedding.refl _) 0
      (fun v => by simpa [eqGtSmulEq, eq42] using zero_eq_smul_ptMatrix D (hg v))
      (fun v => by simp [eqGtSmulEq, eq42, zero_eq_one3]) (fun w hw => absurd ⟨w, rfl⟩ hw) (pointOf s) 1 one_ne_zero
    simpa [zero_eq_one3] using this.symm
  | succ f ih =>
    rw [eq_ge_zero_smul_one Λ (eqGtSmulEq D Λ inj f) (eqGtSmulEq D Λ inj (f + 1))
      (fun v a => (congrArg (ptMatrix · 0 a) (Λ.one_add_one_eq f (nd v)).symm).trans (ptMatrix_one_eq_ptMatrix Λ _ a))
      (fun v => (congrArg (· • D.z v) (add_one_eq_mul Λ f)).trans (mul_smul _ _ _)) _ (ne_zero34 _),
      ← Λ.pointOf_one_eq_pointOf, Λ.one_add_one_eq, ih, add_one_eq_mul, mul_smul]

include hg in
theorem eqGt_inj_projLine_eq (f : ℕ) : (eqGtSmulEq D Λ inj f).eqGtTheoremPred.projLineCoreLib Λ f = Λ.Q f • D.eqGtTheoremPred.projLineCoreLib Λ 0 :=
  DefEqEq.eq454 _ _ fun s => by
    rw [Struct21.projLine_eq_pointOf, eqGt_inj_pointOf_eq D Λ inj hg, DefEqEq.smul_eq_smul38, Struct21.projLine_eq_pointOf, Λ.zero_eq4]

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F} (hN : InjInjectiveMem N nd) (hz : ∀ v, D.z v = z (nd v))
include hN hz

theorem sumMem_eq_eqGt_inj (f : ℕ) (c : Struct21 M) : sumMemEqEq Λ N z f c = (eqGtSmulEq D Λ hN.inj f).sum3 c / Λ.Q f := by
  rw [sumMemEqEq, hN.sum_eq_sum4, Data2.sum3, sub_div, Finset.sum_div]
  refine congrArg (· - _) (Finset.sum_congr rfl fun v _ => ?_)
  rw [Struct21.eqEq_projLine_eq_eqEq, ← hz, ← c.eqEq_eq_sub2 ((eqGtSmulEq D Λ hN.inj f).det v) ((eqGtSmulEq D Λ hN.inj f).int v)]
  rfl

include hg

theorem sumMem_le_inner__projLine (f : ℕ) (c : Struct21 M) : sumMemEqEq Λ N z f c ≤ inner_ (c.projLineCoreLib Λ f) (D.eqGtTheoremPred.projLineCoreLib Λ 0) := by
  rw [sumMem_eq_eqGt_inj D Λ hN hz, div_le_iff₀' (NNReal.coe_pos.2 (Λ.zero_lt26 f)), ← inner__smul_eq_mul_inner_2,
    ← eqGt_inj_projLine_eq D Λ hN.inj hg, Struct21.inner__projLine_eq_limUnder]
  exact Data2.le274 _ c

theorem sum_le_inner__projLine {ξ : DefEqEq Λ M} (h : ξ.NeDefDefEq) : DefEqEq.sum3 N z ξ ≤ inner_ ξ (D.eqGtTheoremPred.projLineCoreLib Λ 0) := by
  obtain ⟨f, c, low, lim, x2, le⟩ := tendsto_eq_gt_projLine N z h
  exact le_of_tendsto_of_tendsto' x2 ((continuous_eq_gt_inner__one.tendsto (ξ, _)).comp (lim.prodMk_nhds tendsto_const_nhds))
    fun n => (le n).trans (sumMem_le_inner__projLine D Λ hg hN hz _ _)

theorem nrm_projLine_zero_pow : nrm (D.eqGtTheoremPred.projLineCoreLib Λ 0) ^ 2 ≤ DefEqEq.sum3 N z (D.eqGtTheoremPred.projLineCoreLib Λ 0) := by
  have e : D.eqGtTheoremPred.projLineCoreLib Λ 0 = (eqGtSmulEq D Λ hN.inj 0).eqGtTheoremPred.projLineCoreLib Λ 0 := by
    rw [eqGt_inj_projLine_eq D Λ hN.inj hg, zero_eq_one3, one_smul]
  rw [e, ← inner__eq_nrm_pow2, Struct21.inner__projLine_eq_limUnder, ← Data2.sum_eqGt_eq_limUnder]
  simpa [sumMem_eq_eqGt_inj D Λ hN hz, zero_eq_one3] using sumMem_le_sum_projLine (Λ := Λ) N z 0 (eqGtSmulEq D Λ hN.inj 0).eqGtTheoremPred

end NSInjInjectiveMem
end ProjLine
end CoreLib
