module

public import Arithmetic.CoreLib.ProjLine.SumEqSumMemInner
public import Arithmetic.CoreLib.ModP.FrobLimitEqGtSmul
import Arithmetic.CoreLib.ModP.LeInnerEqGt

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity ProjLine
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev CurveReduction (M : FinSystem.{0} K) := DefEqEq (Struct34.frobIter K p) M
def zero7 (N : Finset (OnePoint K)) (z : OnePoint K → bool2 M) : CurveReduction p M :=
  haveI : Nonempty (CurveReduction p M) := ⟨0⟩
  limUnder atTop fun f => ((Struct34.frobIter K p).Q f)⁻¹ • (eqGtSmulEq (Struct34.frobIter K p) N z f).eqGtTheoremPred.projLineCoreLib (Struct34.frobIter K p) f
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → bool2 M)
omit [Infinite K] in
private theorem tendsto_atTop4 (v : OnePoint K) : Tendsto (NSAddOneEq.fn225 (Struct34.frobIter K p) · (z v)) atTop (𝓝 (z v)) :=
  NSAddOneEq.tendsto_atTop4 _ (Fact.out : p.Prime).one_lt _
theorem tendsto_eq_gt_frobIter : Tendsto (fun f => ((Struct34.frobIter K p).Q f)⁻¹ •
    (eqGtSmulEq (Struct34.frobIter K p) N z f).eqGtTheoremPred.projLineCoreLib (Struct34.frobIter K p) f) atTop (𝓝 (zero7 p N z)) :=
  haveI := RFiltration.completeSpace2 (L := Pred36 (Struct34.frobIter K p) M)
  haveI : Nonempty (CurveReduction p M) := ⟨0⟩
  (ProjLine.NSAddOneEq.cauchySeq4 (NSAddOneEq.leInner_eq_gt _ N z) fun v _ => tendsto_atTop4 p z v).tendsto_limUnder
theorem zero_eq_frobLimit (s : OnePoint K) : (zero7 p N z).eq20 s = frobLimit p N z s := by
  have subLe := RFiltration.lipschitzWith_one_pushforward (Pred36.ev (Λ := Struct34.frobIter K p) (M := M) s) (Pred36.eq66 s) (Pred36.top_pred_one_eq s)
  exact tendsto_nhds_unique (((subLe.continuous.tendsto _).comp (tendsto_eq_gt_frobIter p N z)).congr fun f =>
    NSAddOneEq.eq_invSmul _ N z f s) (tendsto_invSmul_frobIter_atTop p N z s)
theorem leInner_zero2 : DefEqEq.LeInner_ N z (zero7 p N z) :=
  ProjLine.NSAddOneEq.leInner3 (NSAddOneEq.leInner_eq_gt _ N z) (fun v _ => tendsto_atTop4 p z v) (tendsto_eq_gt_frobIter p N z)
theorem nrm_zero_eq_nrm (s : OnePoint K) : nrm (zero7 p N z) = nrm (frobLimit p N z s) := by rw [← zero_eq_frobLimit, DefEqEq.nrm_eq_nrm14]
theorem zero_eq14 [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) :
    zero7 p {a, b} z = DefEqEq.fn274 _ (z a ⊞₂ z b) :=
  DefEqEq.eq454 _ _ fun s => by rw [zero_eq_frobLimit, frobLimit_eq p z s h, DefEqEq.eq556]
theorem eqEq_add_eqEq_sub {a b : OnePoint K} (h : a ≠ b) (x y : bool2 M) {ξ : CurveReduction p M} (hξ : ξ.NeDefDefEq) :
    DefEqEq.eqEq3 a x ξ + DefEqEq.eqEq3 b y ξ - ξ.fn179 ≤ inner_ ξ (DefEqEq.fn274 _ (x ⊞₂ y)) := by
  classical
  have := (leInner_zero2 p {a, b} fun v => if v = a then x else y).le ξ hξ
  rw [zero_eq14 p _ h, DefEqEq.sum3, Finset.sum_pair h] at this
  simpa only [ite_true, h.symm, ite_false] using this
theorem zero_eq_gt_eq {M' : FinSystem.{0} K} (φ : M.toLatticeSystem.Hom M'.toLatticeSystem)
    (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := M') (φ.app Unit A) = FinSystem.dimOf A) :
    zero7 p N (fun v => FinSystem.fn101 φ hφ (z v)) = (zero7 p N z).hom φ hφ :=
  DefEqEq.eq454 _ _ fun s => by rw [zero_eq_frobLimit, frobLimit_eq_gt_eq2, DefEqEq.eq443, zero_eq_frobLimit]
theorem zero_eq_gt_smul {n n' : bool2 M} (hn : RFiltration.Opposite n n') (hk : ∀ v ∈ N, RFiltration.Pred64 n n' (z v)) (a : OnePoint K → ℝ≥0) :
    zero7 p N (fun v => z v ⊞₂ a v • n) = zero7 p N z ⊞₂ DefEqEq.fn274 _ ((∑ v ∈ N, a v) • n) := by
  set m := (∑ v ∈ N, a v) • n
  have const : ∀ s s', inner_ (frobLimit p N z s) m = inner_ (frobLimit p N z s') m := fun s s' => by
    have sum := nrm_frobLimit_eq_nrm_frobLimit p N (fun v => z v ⊞₂ a v • n) s s'
    rw [frobLimit_eq_gt_smul p N z s hn hk, frobLimit_eq_gt_smul p N z s' hn hk] at sum
    have := nrm_pow_eq_nrm_pow_add_nrm (frobLimit p N z s) m
    rw [sum, nrm_pow_eq_nrm_pow_add_nrm, nrm_frobLimit_eq_nrm_frobLimit p N z s s'] at this
    linarith
  refine DefEqEq.eq454 _ _ fun s => ?_
  have sumMul := (zero7 p N z).tendsto_eq_gt_inner__cofinite_inner_ (DefEqEq.fn274 _ m)
  simp only [zero_eq_frobLimit, DefEqEq.eq556, const _ s] at sumMul
  rw [DefEqEq.eq499, zero_eq_frobLimit, zero_eq_frobLimit, DefEqEq.eq556, frobLimit_eq_gt_smul p N z s hn hk]
  rw [zero_eq_frobLimit, DefEqEq.eq556]
  exact (tendsto_nhds_unique tendsto_const_nhds sumMul).le

theorem inner__zero_div_le (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (ξ : ℝ≥0) (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (η : CurveReduction p M) : inner_ (zero7 p N z) η / ξ ≤ DefEqEq.eqEq3 s (ξ⁻¹ • frobLimit p N z s) η :=
  NSAddOneEq.inner__div_le_eqEq _ N z (tendsto_eq_gt_frobIter p N z) h2 hs (tendsto_invSmul_frobIter_atTop p N z s) hξ h0 η
private theorem inner__zero_div_card (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (η : CurveReduction p M) :
    inner_ (zero7 p N z) η / ((N.card - 2 : ℕ) : ℝ≥0) ≤ DefEqEq.eqEq3 s (((N.card - 2 : ℕ) : ℝ≥0)⁻¹ • frobLimit p N z s) η :=
  inner__zero_div_le p N z (by omega) hs _ (by rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_two])
    (Nat.cast_ne_zero.2 (by omega)) η
theorem dist_zero_eq_gt {M' : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M M') :
    dist ((zero7 p N z).eq54 d) (zero7 p N fun v => d.unit2 (z v)) ^ 2 ≤
      nrm (zero7 p N fun v => d.unit2 (z v)) ^ 2 - nrm (zero7 p N z) ^ 2 := by
  have H := leInner_zero2 p N z
  obtain ⟨fin, deg⟩ := DefEqEq.neDef_and_sum_le_sum_eq_gt N z d H.fin
  have fn296 := (leInner_zero2 p N fun v => d.unit2 (z v)).fn296 fin
  rw [(DefEqEq.inner__le_inner__and _ (zero7 p N z) d).2] at fn296
  linarith [H.eq]
private theorem nrm_zero_pow_sub {M' : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M M') (h3 : 3 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) : nrm (zero7 p N z) ^ 2 - (N.card - 2) * (nrm (zero7 p N z) *
      (nrm (zero7 p N fun v => d.unit2 (z v)) - nrm (zero7 p N z))) ≤
        inner_ (d.unit2 (frobLimit p N z s)) (((zero7 p N z).eq54 d).eq20 s) := by
  classical
  have H := leInner_zero2 p N z
  have fn82 := inner__zero_div_card p N z h3 hs (zero7 p N z)
  set κ : ℝ≥0 := ((N.card - 2 : ℕ) : ℝ≥0)
  have hκ : (κ : ℝ) = N.card - 2 := by rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_two]
  have pos : (0 : ℝ) < κ := NNReal.coe_pos.2 (Nat.cast_pos.2 (by omega))
  obtain ⟨fin, deg⟩ := DefEqEq.neDef_and_sum_le_sum_eq_gt (insert s N) (Function.update z s (κ⁻¹ • frobLimit p N z s)) d H.fin
  have off : ∀ v ∈ N, Function.update z s (κ⁻¹ • frobLimit p N z s) v = z v := fun v fn94 =>
    Function.update_of_ne (ne_of_mem_of_not_mem fn94 hs) _ _
  rw [ProjLine.NSAddOneEq.sum_insert_eq_eqEq hs off, ProjLine.NSAddOneEq.sum_insert_eq_eqEq hs fun v fn94 => congrArg d.unit2 (off v fn94), Function.update_self,
    H.eq] at deg
  have le := ((leInner_zero2 p N fun v => d.unit2 (z v)).le _ fin).trans ((le_abs_self _).trans (abs_inner__abs_le_nrm_mul_nrm ..))
  have fib := ((zero7 p N z).eq54 d).eqEq_le_inner_ s (d.unit2 (κ⁻¹ • frobLimit p N z s))
  rw [(DefEqEq.inner__le_inner__and _ (zero7 p N z) d).2] at le
  rw [d.unit_smul_eq_smul_unit, inner__smul_eq_mul_inner_, NNReal.coe_inv, ← div_eq_inv_mul, ← d.unit_smul_eq_smul_unit] at fib
  rw [inner__eq_nrm_pow2] at fn82
  rw [← hκ, ← div_le_div_iff_of_pos_right pos, sub_div, mul_div_cancel_left₀ _ pos.ne']
  linarith
theorem aux431 {M' : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) :
    let S := nrm (frobLimit p N z s)
    let S' := nrm (frobLimit p N (fun v => d.unit2 (z v)) s)
    dist (d.unit2 (frobLimit p N z s)) (frobLimit p N (fun v => d.unit2 (z v)) s) ≤
      √(2 * (N.card - 2) * (S * (S' - S))) + √(S' ^ 2 - S ^ 2) := by
  intro S S'
  have key := nrm_zero_pow_sub p N z d h3 hs
  have aux46 := dist_zero_eq_gt p N z d
  rw [nrm_zero_eq_nrm p N z s, nrm_zero_eq_nrm p N _ s] at key aux46
  refine (dist_triangle _ (((zero7 p N z).eq54 d).eq20 s) _).trans
    (add_le_add (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_))
  · rw [dist_pow_eq_pow_add, d.nrm_unit_eq_nrm4, DefEqEq.nrm_eq_nrm14, (DefEqEq.inner__le_inner__and _ (zero7 p N z) d).2, nrm_zero_eq_nrm p N z s]
    linarith
  · rw [← zero_eq_frobLimit]
    exact (pow_le_pow_left₀ dist_nonneg (DefEqEq.dist2 ..) 2).trans aux46
theorem unit_frobLimit_eq_frobLimit {M' : FinSystem.{0} K} (d : FinSystem.FintypeSubImp M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N)
    (h : nrm (frobLimit p N (fun v => d.unit2 (z v)) s) ≤ nrm (frobLimit p N z s)) :
    d.unit2 (frobLimit p N z s) = frobLimit p N (fun v => d.unit2 (z v)) s := by
  have h₁ := aux431 p N z d h3 hs
  have h₂ := le_antisymm h (nrm_frobLimit_le_nrm_frobLimit_eq_gt p N z s d s)
  simp only [h₂, sub_self, mul_zero, Real.sqrt_zero, add_zero] at h₁
  exact dist_le_zero.1 h₁
end CoreLib.ModP
