import Arithmetic.ExplicitBounds.NSGlobalSystemDegree.SubLogMul
import Arithmetic.CoreLib.NSAbsFinEq.IntegralInPredAdd
import Arithmetic.CoreLib.ProjLine.IntegralInAdd
import Arithmetic.CoreLib.GlobalSystem.EqIntegralInclOfStep
import Arithmetic.CoreLib.RFiltration.AverageEqZero

open scoped NNReal
noncomputable section
namespace ExplicitBounds2.NSGlobalSystemDegree
open CoreLib CoreLib.GlobalSystem MetricCone

private theorem sum_mem_ioc_eq (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
    Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

private theorem sum_mem_ioc_add_eq_sum_mem (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

private theorem pred_ge_zero_step {A : GlobalSystem} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (NSAbsFinEq.zero2.Pred41 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [NSAbsFinEq.zero2.pred_step_eq_le]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

private theorem integral_step_eq_integral {A : GlobalSystem} {y : A.M.F} {R : ℕ}
    (hy : ProjLine.IntegralIn y R) (a : ℤ) (L : ℕ) (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ c, χ (y.step c) = (∫ c, χ ((NSAbsFinEq.zero2.Pred41 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
  set z := NSAbsFinEq.zero2.Pred41 (a : ℝ) (L : ℝ≥0) y
  set N := R + L + a.natAbs
  have hN : (N : ℤ) = R + L + |a| := by simp only [N, Nat.cast_add, Int.natCast_natAbs]
  have ha := abs_nonneg a
  have x2 := neg_abs_le a
  have hau := le_abs_self a
  rw [(hy.aux217 (by omega : R ≤ N)).integral_eq χ h₀ h₁,
    ((NSAbsFinEq.zero2.integralIn_pred_add a L hy).aux217 (by omega : R + L ≤ N)).integral_eq χ h₀ h₁, hN]
  set M : ℤ := R + L + |a|
  have high : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℝ) < j := by exact_mod_cast (show (R : ℤ) < j by grind)
      rw [hy.aux241.high _ hj, h₀]
  have below : ∑ i ∈ Finset.Ioc (-M) a, χ (z.step (i : ℝ)) =
      ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
    Finset.sum_congr rfl fun i hi => by simp [z, pred_ge_zero_step, (Finset.mem_Ioc.1 hi).2]
  have above : ∑ i ∈ Finset.Ioc a M, χ (z.step (i : ℝ)) =
      ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
    Finset.sum_congr rfl fun i hi => by
      simp [z, pred_ge_zero_step, not_le.2 (Finset.mem_Ioc.1 hi).1]
  have := sum_mem_ioc_add_eq_sum_mem (fun j => χ (y.step (j : ℝ))) a M L
  have := sum_mem_ioc_eq (fun i => χ (y.step (i : ℝ))) (by omega : -M ≤ a) (by omega : a ≤ M)
  have := sum_mem_ioc_eq (fun i => χ (y.step (i : ℝ))) (by omega : a ≤ a + L)
    (by omega : a + L ≤ M)
  have := sum_mem_ioc_eq (fun i => χ (y.step (i : ℝ))) (by omega : a + L ≤ M)
    (by omega : M ≤ M + L)
  have := sum_mem_ioc_eq (fun i => χ (z.step (i : ℝ))) (by omega : -M ≤ a) (by omega : a ≤ M)
  linarith

private theorem pred_const_eq_const {A : GlobalSystem} (a c : ℝ) (k : ℝ≥0) :
    NSAbsFinEq.zero2.Pred41 a k (RFiltration.const c : A.M.F) = RFiltration.const (max (min c a) (c - k)) := by
  ext1
  funext t
  simp only [NSAbsFinEq.zero2.pred_step_eq_le, RFiltration.const_rFiltration_step_eq_le_top_bot]
  have hk : (0 : ℝ) ≤ k := k.coe_nonneg
  split_ifs <;> grind

theorem globalSystem2 : GlobalSystemDegreeFnPrimes5 := by
  intro A d q n y R L a hn hfin x2 hL
  have x3 := integral_step_eq_integral x2 a L d.deg d.deg_bot_sub_eq_zero d.deg_top_sub_eq_zero
  have x4 := integral_step_eq_integral x2 a L (fun S => A.inclOfOneDef q S n)
    (inclOf_bot_sub_eq q n) (inclOf_top_sub_eq q hn)
  set z := NSAbsFinEq.zero2.Pred41 (a : ℝ) (L : ℝ≥0) y
  have hz : A.RangeStepFinite z := hfin.aux119 NSAbsFinEq.zero2.stepEq_pred
  have hm : CoreLib.totalOf (A.M.Sub Unit) = 1 := A.mass
  have field147 : ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨hz, NSAbsFinEq.zero2.integralIn_pred_add a L x2, ?_, ?_, fun P => ?_, ?_⟩
  · simp only [DegreeFn.D]
    linarith
  · have center : dist y (RFiltration.const (RFiltration.average y)) = nrm y.average2 := by
      have e := RFiltration.dist_const_pow_eq hm y (RFiltration.average y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (zero_le_nrm _) two_ne_zero).1 e
    calc nrm z.average2
        ≤ dist z (RFiltration.const (max (min (RFiltration.average y) (a : ℝ)) (RFiltration.average y - (L : ℝ≥0)))) :=
          RFiltration.nrm_average_le_dist hm _ _
      _ = dist z (NSAbsFinEq.zero2.Pred41 (a : ℝ) (L : ℝ≥0) (RFiltration.const (RFiltration.average y) : A.M.F)) := by
          rw [pred_const_eq_const]
      _ ≤ dist y (RFiltration.const (RFiltration.average y)) := NSAbsFinEq.zero2.dist_pred_le_dist _ _
      _ = nrm y.average2 := center
  · ext1
    funext c
    rw [GlobalSystem.pushforwardEq_step_eq_red, NSAbsFinEq.zero2.pred_step_eq_le, NSAbsFinEq.zero2.pred_step_eq_le]
    split_ifs <;> rfl
  · obtain ⟨c, hc, x5⟩ := (Finset.Ioc a (a + L)).exists_max_image
      (fun j : ℤ => def3 d q n (y.step (j : ℝ))) ⟨a + L, by simp [hL]⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have total := Finset.sum_le_card_nsmul _ _ _ x5
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at total
    simp only [def3, Finset.sum_add_distrib, ← Finset.mul_sum] at total
    simp only [subLogMul, def3, DegreeFn.D]
    rw [eq_integral_inclOf_step q hz.1 hn, eq_integral_inclOf_step q hfin.1 hn, x4, mul_add]
    linarith

end ExplicitBounds2.NSGlobalSystemDegree
