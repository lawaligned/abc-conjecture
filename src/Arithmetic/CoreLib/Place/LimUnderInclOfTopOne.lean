module

public import Arithmetic.CoreLib.Place.OfDistLe
public import Arithmetic.CoreLib.Closed.EqApp
public import Arithmetic.CoreLib.RFiltration.DistAuxEqAbs

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity

namespace Closed2
variable {T : Closed2} {A B n : T.Sub Unit}

theorem rel_ne5 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : T.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin A hA).1, (T.fin B hB).2⟩) (T.rel_le_rel_add_rel A _ B)

theorem eq178 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) (h : A ≤ B)
    (fn94 : T.toSubUnitFintype.fn269 B ≤ T.toSubUnitFintype.fn269 A) : A = B := by
  have le : (⟨A, hA⟩ : T.L Unit) ≤ ⟨B, hB⟩ := h
  exact congrArg Subtype.val (le.eq_or_lt.resolve_right fun lt => (T.strictMono_eq_gt_one Unit lt).not_ge fn94)

theorem le127 (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) : A ≤ B := by
  refine T.strict ((ENNReal.toReal_eq_zero_iff _).1 ?_ |>.resolve_right hfin)
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using h ε hε) ENNReal.toReal_nonneg

theorem rel_powerOf_sub_toReal_eq (hn : n ∈ T.L Unit) {ε : ℝ} (hε : 0 ≤ ε) : (T.rel (T.powerOf (-ε) n) n).toReal = ε := by
  have hC := T.fintypeLe _ hn
  have le : n ≤ T.powerOf (-ε) n := (powerOf_zero_eq2 hC).ge.trans (powerOf_le_powerOf2 (by linarith) hC)
  have := eq_sub4 (powerOf_mem (-ε) hn) hn
  rw [fn248, T.rel2 le, powerOf_eq_sub_mul _ hn] at this
  simpa using this

theorem le168 (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.powerOf (-ε) n) : A ≤ n := by
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.powerOf (-ε) n) n := fun ε hε =>
    (T.rel_le_rel_add_rel A _ n).trans (by rw [T.rel2 (h ε hε), zero_add])
  have fin := fun ε => rel_ne5 (powerOf_mem (-ε) hn) hn
  exact le127 (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε =>
    (ENNReal.toReal_mono (fin ε) (key ε hε)).trans (rel_powerOf_sub_toReal_eq hn hε.le).le

theorem Bounded2.powerOf {φ : ℝ} (h : T.Bounded2 n φ) (hn : n ∈ T.C Unit) (t : ℝ) : T.Bounded2 (T.powerOf t n) (φ + |t|) := by
  have ho := fun s => T.fintypeMemPowerOf s _ (mem_unit4 (T := T))
  constructor
  · refine (powerOf_le_powerOf2 (show t + φ ≤ _ by linarith [le_abs_self t]) mem_unit4).trans ?_
    rw [powerOf_add_powerOf _ _ mem_unit4]
    exact (powerOf_le_powerOf_iff t (ho _) hn).2 h.1
  · refine le_trans ?_ (powerOf_le_powerOf2 (show _ ≤ t + -φ by linarith [neg_abs_le t]) mem_unit4)
    rw [powerOf_add_powerOf _ _ mem_unit4]
    exact (powerOf_le_powerOf_iff t hn (ho _)).2 h.2
end Closed2

namespace Place2
variable {𝔏 : Type} [ValLattice 𝔏] (v : Place2 𝔏) {y : RFiltration 𝔏} {R φ δ : ℝ}

theorem rFiltration_one_le (hy : y.Eq5 R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.powerOf (-β) (v.inclOf (y.step β)) ≤ n) : (v.rFiltrationImp y).pt.1 ≤ n := by
  refine Closed2.le127 (Closed2.rel_ne5 (v.rFiltrationImp y).pt.2 hn) fun δ hδ => ?_
  have le : (v.rFiltrationImp (y.aux26 δ 0 hδ)).pt.1 ≤ n := by
    refine (v.rFiltrationRangeStep _ (hy.range_aux_zero_step_finite hδ)).2 ?_
    rintro _ ⟨β, rfl⟩
    exact ((Closed2.powerOf_le_powerOf_iff _ (v.pure _).1 (v.pure _).1).2 (v.inclOf.mono (RFiltration.aux_zero_step_le_step y hδ β))).trans (h β)
  have h₁ : v.T.rel (v.rFiltrationImp y).pt.1 n ≤ v.T.rel (v.rFiltrationImp y).pt.1 (v.rFiltrationImp (y.aux26 δ 0 hδ)).pt.1 :=
    (v.T.rel_le_rel_add_rel _ _ n).trans (by rw [v.T.rel2 le, add_zero])
  have h₂ := v.lipschitzWith_one_rFiltration.dist_le_mul y (y.aux26 δ 0 hδ)
  have h₃ := RFiltration.dist_aux_le_mul_sqrt_totalOf (θ := 0) hδ y
  rw [v.totalOf_eq_one, Real.sqrt_one, mul_one] at h₃
  rw [NNReal.coe_one, one_mul] at h₂
  exact (ENNReal.toReal_mono (Closed2.rel_ne5 (v.rFiltrationImp y).pt.2 (v.rFiltrationImp _).pt.2) h₁).trans
    ((Closed2.rel_one_toReal_le_dist _ _).trans (h₂.trans h₃))

theorem aux336 (y y' : RFiltration 𝔏) {n} (h0 : v.fn269 n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n PosPath.o := by
  have h := (v.of_dist_le y y').2.2.2.2 n PosPath.o h0 v.eq_zero109
  rw [v.eq_zero91, v.eq_zero91, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (RFiltration.dist_average_le_mul v.totalOf_eq_one y y') dist_nonneg)

theorem aux235 (y : RFiltration 𝔏) {n n'} (h0 : v.fn269 n = 0) (h6 : v.fn269 n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * nrm y * dist n n' := by
  have zero : ∀ n, v.b 0 n = 0 := fun n => by simpa using v.smulEq 0 0 0 n
  have h := (v.of_dist_le y 0).2.2.2.2 n n' h0 h6
  rw [zero, zero, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (RFiltration.dist_average_le_mul v.totalOf_eq_one y 0) dist_nonneg)

theorem limUnder_inclOf_bot_one (n : v.T.toSubUnitFintype.X) : v.T.limUnderAtTopEqGtPow (v.inclOf ⊥) n.pt.1 = 0 := by
  rw [v.inclOf_bot_eq_bot, Closed2.limUnder_bot_sub_eq n.pt.2]

theorem limUnder_inclOf_top_one {n : v.T.toSubUnitFintype.X} (h0 : v.fn269 n = 0) : v.T.limUnderAtTopEqGtPow (v.inclOf ⊤) n.pt.1 = 0 := by
  have := Closed2.limUnder_pow_eq_card (ι := Unit) n.pt.2
  rw [Closed2.pow_unit_eq2] at this
  rw [v.inclOf_top_eq, this]
  exact mul_eq_zero_of_right _ h0

theorem aux419 {n : v.T.toSubUnitFintype.X} (hb : v.T.Bounded2 n.pt.1 φ) {S S' : 𝔏} (h : S ≤ S') :
    |v.T.limUnderAtTopEqGtPow (v.inclOf S') n.pt.1 - v.T.limUnderAtTopEqGtPow (v.inclOf S) n.pt.1| ≤ φ * (val S' - val S) := by
  rw [← v.inclOfEq, ← v.inclOfEq]
  exact Closed2.abs_limUnder_sub_limUnder (v.pure S) (v.pure S') (v.inclOf.mono h) n.pt.2 hb

theorem aux272 (hy : y.Eq5 R) (hδ : 0 < δ) (hφ : 0 ≤ φ) {n : v.T.toSubUnitFintype.X} (h0 : v.fn269 n = 0)
    (hb : v.T.Bounded2 n.pt.1 φ) {C : ℤ → 𝔏} (low : ∀ i : ℤ, y.step ((i + 1 : ℤ) * δ) ≤ C i)
    (high : ∀ i : ℤ, C i ≤ y.step (i * δ)) {K : ℕ} (hK : R + δ ≤ K * δ) :
    |v.b y n - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limUnderAtTopEqGtPow (v.inclOf (C i)) n.pt.1| ≤
      δ * (2 * dist n PosPath.o + φ) := by
  have h₁ := v.aux336 y (y.aux26 δ 0 hδ) h0
  have h₂ := RFiltration.dist_aux_le_mul_sqrt_totalOf (θ := 0) hδ y
  rw [v.totalOf_eq_one, Real.sqrt_one, mul_one] at h₂
  rw [v.eq_integral_limUnder_inclOf _ (hy.range_aux_zero_step_finite hδ) n h0, hy.integral_aux_zero_step hδ (fun S => v.T.limUnderAtTopEqGtPow (v.inclOf S) n.pt.1)
    (v.limUnder_inclOf_bot_one n) (v.limUnder_inclOf_top_one h0) hK] at h₁
  have h₃ : |∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limUnderAtTopEqGtPow (v.inclOf (y.step (i * δ))) n.pt.1 -
      ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limUnderAtTopEqGtPow (v.inclOf (C i)) n.pt.1| ≤ φ := by
    have h6 := sum_mem_ioc_add_sub_add_one (fun i => val (y.step (i * δ))) (-K) (2 * K)
    rw [show -(K : ℤ) + (2 * K : ℕ) = K by push_cast; ring] at h6
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, φ * (val (y.step (i * δ)) - val (y.step ((i + 1 : ℤ) * δ))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ =>
            (v.aux419 hb (high i)).trans <|
              mul_le_mul_of_nonneg_left (sub_le_sub_left (ModularVal.le79 (low i)) _) hφ
      _ ≤ φ := by
          rw [← Finset.mul_sum, h6]
          refine mul_le_of_le_one_right hφ ?_
          linarith [ValLattice.le_totalOf2 (y.step ((-K + 1 : ℤ) * δ)), ValLattice.zero_le28 (y.step ((K + 1 : ℤ) * δ)),
            v.totalOf_eq_one]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hδ.le
  rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, mul_sub] at h₄
  have h₅ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := n) (y := PosPath.o))
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₄).trans ?_)
  linarith
end Place2

end CoreLib
