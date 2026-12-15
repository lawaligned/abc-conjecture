module

public import Arithmetic.CoreLib.ModP.InnerZeroEqInner
public import Arithmetic.CoreLib.ModP.Eqv2
import Arithmetic.CoreLib.RFiltration.AverageEqAverageAddAverage

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSAnd3
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {X : VecImpCovec a} {ε : ℝ} (Φ : Imp2 X ε)
variable {a' : SysAction (GLfin p) N} (c : FintypeSubApp (a.comp (theoremGLfinOne p succSucc_injectiveTheorem)) a') (b' : N.F)

def fn3 (v : Vec p) : N.F := c.toFintypeSubImp.unit2 (Φ.H v) ⊞₂ b'
variable {c b'}
theorem unit_eq_one (hb' : ∀ g, a'.unit2 g b' = b') (g : GLfin p) {v : Vec p} (fn94 : v ≠ 0) :
    a'.unit2 g (fn3 Φ c b' v) = fn3 Φ c b' (g.1 v) := by
  rw [fn3, unit_eq_unit11, hb', fn3, ← Φ.gLfinImpUnit g v fn94]
  exact congrArg (· ⊞₂ b') (c.unit_eq_unit16 g _).symm
theorem inner__absInfty_eq_inner_ (hb' : ∀ g, a'.unit2 g b' = b') {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    inner_ (fn3 Φ c b' (absInftyEqGtOne s)) (fn3 Φ c b' (absInftyEqGtOne t)) = inner_ (fn3 Φ c b' (e p 0)) (fn3 Φ c b' (e p 1)) := by
  obtain ⟨g, hg₀, hg₁⟩ := one_zero_eq_absInfty_and_one_eq h
  rw [← inner__unit_eq_inner_6 a' g (fn3 Φ c b' (e p 0)), unit_eq_one Φ hb' g (ne_zero12 0), unit_eq_one Φ hb' g (ne_zero12 1), hg₀, hg₁]

variable (hc : FinSystem.OppositeInner_Eq c.toFintypeSubImp Φ.b b')
include hc
theorem unit_eq_unit19 (v : Vec p) : fn3 Φ c b' v ⊞₂ c.toFintypeSubImp.unit2 Φ.b = c.toFintypeSubImp.unit2 (Φ.H v) :=
  hc.opposite2.symm.eq528 (hc.pred5 _).symm
theorem pred_unit6 (v : Vec p) : RFiltration.Pred64 (c.toFintypeSubImp.unit2 Φ.b) b' (fn3 Φ c b' v) :=
  hc.opposite2.pred83 (hc.pred5 _) hc.opposite2.pred81
theorem inner__unit_eq_inner__unit_sub_inner_ (z : M.F) (v : Vec p) :
    inner_ (c.toFintypeSubImp.unit2 z) (fn3 Φ c b' v) = inner_ (c.toFintypeSubImp.unit2 z) (c.toFintypeSubImp.unit2 (Φ.H v)) - inner_ z Φ.b := by
  have h₁ := hc.opposite2.symm.inner__add_inner__inner_ (hc.pred5 (Φ.H v)).symm (hc.pred5 z).symm
  rw [hc.opposite2.inner__eq_sub_inner_ (hc.pred5 z), hc.inner__eq] at h₁
  exact h₁
theorem inner__unit_eq_zero {v : Vec p} (fn94 : v ≠ 0) : inner_ (fn3 Φ c b' v) (c.toFintypeSubImp.unit2 Φ.b) = 0 := by
  rw [inner__eq_inner_, inner__unit_eq_inner__unit_sub_inner_ Φ hc, inner__eq_inner_, inner__eq_nrm_pow2]
  exact sub_eq_zero.2 ((hc.inner__eq _).trans (inner__eq_nrm_pow3 Φ fn94))
theorem nrm_pow_eq_nrm_pow_sub_nrm {v : Vec p} (fn94 : v ≠ 0) : nrm (fn3 Φ c b' v) ^ 2 = nrm Φ.H₀ ^ 2 - nrm Φ.b ^ 2 := by
  have h₁ := nrm_pow_eq_nrm_pow_add_nrm (fn3 Φ c b' v) (c.toFintypeSubImp.unit2 Φ.b)
  rw [unit_eq_unit19 Φ hc, inner__unit_eq_zero Φ hc fn94, nrm_unit_eq_nrm3, nrm_unit_eq_nrm3, nrm_eq_nrm6 Φ fn94] at h₁
  linarith
theorem zero_average_eq_zero2 : (fn3 Φ c b' (e p 0)).average = 0 := by
  have h₁ := RFiltration.average_eq_average_add_average (fn3 Φ c b' (e p 0)) (c.toFintypeSubImp.unit2 Φ.b)
  rw [unit_eq_unit19 Φ hc, unit_average_eq_average4, unit_average_eq_average4, average_eq_average] at h₁
  linarith
theorem inner__zero_le_zero (hb' : ∀ g, a'.unit2 g b' = b') {ξ : N.F} (hξ : ∀ᶠ n in atTop, a'.unit2 (theoremAtSwapTheorem p 0 n) ξ = ξ) :
    inner_ (fn3 Φ c b' (e p 0)) ξ ≤ 0 := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 hξ
  obtain ⟨ex, h6⟩ := Φ.aux65.existsImp_comp_and_comp (addRightEmbedding m)
  have hc' : FinSystem.OppositeInner_Eq c.toFintypeSubImp (eq16 ((fun n => Φ.H (e p n)) ∘ addRightEmbedding m)) b' := by rwa [h6]
  have bound := fun n => (ex.nrm_absZero_eq_gt_unit_pow_le hc' n).trans_eq (mul_comm _ _)
  refine le_zero9 (ξ := ξ) bound fun i => ?_
  rw [← inner__unit_eq_inner_6 a' (theoremAtSwapTheorem p 0 (i + m)), hm _ (Nat.le_add_left m i), unit_eq_one Φ hb' _ (ne_zero12 0), theoremAt_one_eq_swap,
    Equiv.swap_apply_left]
  rfl
theorem inner__zero_one_le (hb' : ∀ g, a'.unit2 g b' = b') : inner_ (fn3 Φ c b' (e p 0)) (fn3 Φ c b' (e p 1)) ≤ 0 := by
  refine inner__zero_le_zero Φ hc hb' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [unit_eq_one Φ hb' _ (ne_zero12 1), theoremAt_one_eq_swap, Equiv.swap_apply_of_ne_of_ne one_ne_zero hn.ne]
theorem pred_unit_and_inner__unit_eq_inner_ {x x' : M.F} (ho : RFiltration.Opposite x x') (hb : RFiltration.Pred64 x x' Φ.b) {v : Vec p}
    (hH : RFiltration.Pred64 x x' (Φ.H v)) : RFiltration.Pred64 (c.toFintypeSubImp.unit2 x) (c.toFintypeSubImp.unit2 x') (fn3 Φ c b' v) ∧
      inner_ (fn3 Φ c b' v) (c.toFintypeSubImp.unit2 x) = inner_ (Φ.H v) x - inner_ Φ.b x := by
  obtain ⟨o, -, k⟩ := opposite_unit_and_pred_unit_and_pred hc ho hb
  obtain ⟨k', e, -⟩ := pred_unit_and_inner_ c.toFintypeSubImp o hH
  refine ⟨o.pred83 k' k, ?_⟩
  rw [inner__eq_inner_, inner__unit_eq_inner__unit_sub_inner_ Φ hc, inner__eq_inner_, inner__eq_inner_ x]
  exact congrArg (· - _) e

theorem eq_gt_absInfty_zero [IsAlgClosed K] (hM : M.totalOf = 1) (hl : X.PredDefEqv 0 Φ.H₀) (t : ℝ≥0) :
    fn233 (fun s => Φ.H (absInftyEqGtOne s) ⊞₂ t • X.h 0) ^ 2 ≤ fn233 (fun s => fn3 Φ c b' (absInftyEqGtOne s)) ^ 2 +
      (p + 1) ^ 2 * (nrm Φ.b ^ 2 + t ^ 2 * nrm (X.f 0) ^ 2 - 2 * t * inner_ Φ.b (X.f 0)) := by
  have l := (opposite9 X 0).symm
  have lb := (predDef_zero6 Φ hl).symm
  have mulAddPowMulMulLogSub := fun s : OnePoint (ZMod p) => (predDef_zero5 Φ hl (absInfty_ne_zero2 s)).symm
  obtain ⟨o, h6, kb'⟩ := opposite_unit_and_pred_unit_and_pred hc l lb
  have h8 := fun s => pred_unit_and_inner__unit_eq_inner_ Φ hc l lb (mulAddPowMulMulLogSub s)
  have h9 := o.smul t
  have label : ∀ s, c.toFintypeSubImp.unit2 (Φ.H (absInftyEqGtOne s) ⊞₂ t • X.h 0) =
      fn3 Φ c b' (absInftyEqGtOne s) ⊞₂ (c.toFintypeSubImp.unit2 Φ.b ⊞₂ t • c.toFintypeSubImp.unit2 (X.h 0)) := fun s => by
    rw [← h9.eq463 (o.pred_smul7 (h8 s).1 t) (o.pred_smul7 h6 t), unit_eq_unit19 Φ hc, unit_eq_unit14,
      unit_smul_eq_smul3]
    rw [unit_smul_eq_smul3, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, (pred_unit_and_inner_ c.toFintypeSubImp o (mulAddPowMulMulLogSub s)).2.1]
  have neImpImp : ∀ s, inner_ (fn3 Φ c b' (absInftyEqGtOne s)) (c.toFintypeSubImp.unit2 Φ.b ⊞₂ t • c.toFintypeSubImp.unit2 (X.h 0)) = 0 := fun s => by
    have h₁ : inner_ Φ.H₀ (X.h 0) = inner_ Φ.b (X.h 0) := by
      rw [l.symm.inner__eq_sub_inner_ hl, l.symm.inner__eq_sub_inner_ lb.symm, inner__zero_eq_inner_ Φ hl]
    rw [o.inner__smul_eq_inner__add_mul_inner_ h6 (h8 s).1 t, inner__unit_eq_zero Φ hc (absInfty_ne_zero2 s), (h8 s).2,
      inner__eq_inner_8 Φ (unit_theoremG_succSucc_zero3 X) (absInfty_ne_zero2 s), h₁, sub_self, mul_zero, add_zero]
  have level : nrm (c.toFintypeSubImp.unit2 Φ.b ⊞₂ t • c.toFintypeSubImp.unit2 (X.h 0)) ^ 2 =
      nrm Φ.b ^ 2 + t ^ 2 * nrm (X.f 0) ^ 2 - 2 * t * inner_ Φ.b (X.f 0) := by
    rw [nrm_pow_eq_nrm_pow_add_nrm, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_2, nrm_unit_eq_nrm3, nrm_unit_eq_nrm3, l.symm.nrm_eq_nrm,
      (pred_unit_and_inner_ c.toFintypeSubImp o lb).2.1, l.symm.inner__eq_sub_inner_ lb.symm]
    ring
  have split := eq_gt_pow_eq_pow_add_one ((totalOf_eq_totalOf2 c.toFintypeSubImp).trans hM) (fun s => fn3 Φ c b' (absInftyEqGtOne s))
    (h9.box hc.opposite2 (o.pred_smul7 h6 t) (o.pred_smul7 kb' t))
    (fun s => h9.pred70 hc.opposite2 (o.pred_smul7 h6 t) (o.pred_smul7 kb' t) (o.pred_smul7 (h8 s).1 t)
      (pred_unit6 Φ hc _)) (Finset.sum_eq_zero fun s _ => neImpImp s)
  have up := le_eq_gt_unit hM c.toFintypeSubImp fun s => Φ.H (absInftyEqGtOne s) ⊞₂ t • X.h 0
  rw [← level]
  refine (pow_le_pow_left₀ (zero_le_nrm _) up 2).trans_eq (Eq.trans ?_ split)
  exact congrArg (fun z => fn233 z ^ 2) (funext label)

end CoreLib.ModP.NSAnd3
