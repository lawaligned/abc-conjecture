module

public import Arithmetic.CoreLib.NSAbsFinEq.DefEqGtPushforwardEq
import Arithmetic.CoreLib.NSAbsFinEq.ZModPowEqZMod
import Arithmetic.CoreLib.NSAbsFinEq.AbsOneDivLam

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace CoreLib.NSAbsFinEq.NSStruct3
variable {R : UltrafilterFilterLeAtTopImp} {S : ImpImp5 R} {k : ℕ} {x z : S.X} {u h w : S.Pred55} {δ μ : ℕ × Nat.Primes → ℝ} {r3 m : ℝ}

private theorem mul_nrm_pow_sub (hk : 0 < k) (hx : S.Def3 x u) (hz : S.Def3 z w)
    (imp2 : ∀ᶠ p in R.comapEqGtOneDef, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.comapEqGtOneDef (𝓝 (k * r3)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.comapEqGtOneDef (𝓝 m))
    (norm : ∀ᶠ p in R.comapEqGtOneDef, MetricCone.nrm (h p) ≤ k * MetricCone.nrm (w p)) {ε : ℝ}
    (c2 : ∀ᶠ p in R.comapEqGtOneDef, k * MetricCone.nrm (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ MetricCone.inner_ (h p) (w p)) :
    k * nrm z ^ 2 - (m + ε) - k * r3 * nrm z ≤ inner_ x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ r3 + √(2 * (m + ε) / k) := by
  have h6 : ∀ᶠ p in R.comapEqGtOneDef, (0 : ℝ) < S.lam p.1 ∧
      k * MetricCone.nrm (w p) ^ 2 - (μ p + ε * (S.lam p.1 : ℝ) ^ 2) - δ p * MetricCone.nrm (w p) ≤ MetricCone.inner_ (u p) (w p) ∧
      dist ((k : ℝ≥0)⁻¹ • u p) (w p) ≤ δ p / k + √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) := by
    filter_upwards [imp2, norm, c2, R.tendsto_comapEq_filter.eventually (NSAbsDivLam.one_le_lam S)] with p imp2 norm c2 one
    exact ⟨by linarith, mul_pow_sub_mul_le_inner__and hk norm rfl (by rwa [← sub_sub]) imp2⟩
  constructor
  · refine le_of_tendsto_of_tendsto ((((hz.tendsto_eq_gt_nrm2.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub
      (hδ.mul hz.tendsto_eq_gt_nrm2)) (hx.tendsto_eq_gt_inner__inner_ hz) (h6.mono fun p ⟨pos, prod, _⟩ => ?_)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right prod (sq_nonneg _))
    field_simp
  · have bound := (hδ.div_const k).add (((hμ.add_const ε).const_mul 2).div_const k).sqrt
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hk.ne')] at bound
    refine le_of_tendsto_of_tendsto ((hx.smul _).tendsto_eq_gt_dist2 hz) bound (h6.mono fun p ⟨pos, _, field32⟩ => ?_)
    refine (div_le_div_of_nonneg_right field32 pos.le).trans (le_of_eq ?_)
    have root : 2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k =
        2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k / (S.lam p.1 : ℝ) ^ 2 := by field_simp
    simp only [root]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq pos.le, add_div, div_right_comm]

theorem aux339 (hk : 0 < k) (hx : S.Def3 x u) (hz : S.Def3 z w) (imp2 : ∀ᶠ p in R.comapEqGtOneDef, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.comapEqGtOneDef (𝓝 (k * r3)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.comapEqGtOneDef (𝓝 m))
    (norm : ∀ᶠ p in R.comapEqGtOneDef, MetricCone.nrm (h p) ≤ k * MetricCone.nrm (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.comapEqGtOneDef,
      k * MetricCone.nrm (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ MetricCone.inner_ (h p) (w p)) :
    k * nrm z ^ 2 - m - k * r3 * nrm z ≤ inner_ x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ r3 + √(2 * m / k) := by
  have all := fun ε hε => mul_nrm_pow_sub hk hx hz imp2 hδ hμ norm (c2 ε hε)
  refine ⟨le_of_forall_pos_le_add fun ε hε => by linarith [(all ε hε).1], ?_⟩
  have cont : Tendsto (fun ε : ℝ => r3 + √(2 * (m + ε) / k)) (𝓝 0) (𝓝 (r3 + √(2 * m / k))) :=
    (by fun_prop : Continuous fun ε : ℝ => r3 + √(2 * (m + ε) / k)).tendsto' 0 _ (by rw [add_zero])
  exact ge_of_tendsto (cont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun ε hε => (all ε hε).2)

theorem tendsto_eq_gt_totalOf (S : ImpImp5 R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => totalOf R.n (S.imp4 p.1) a / (S.lam p.1 : ℝ) ^ 2) R.comapEqGtOneDef (𝓝 (totalOf R.n S.κ a)) := by
  simp only [totalOf, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum _ fun j _ => (S.tendstoEqGtImpDiv.comp R.tendsto_comapEq_filter).const_mul _

end CoreLib.NSAbsFinEq.NSStruct3
