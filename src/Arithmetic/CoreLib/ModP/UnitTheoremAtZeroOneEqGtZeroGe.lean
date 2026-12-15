module

public import Arithmetic.CoreLib.ModP.MapPtEmbEq
import Arithmetic.CoreLib.ModP.ElimSuccSuccInfty
import Arithmetic.CoreLib.ModP.InnerLeInnerUnit
import Arithmetic.CoreLib.RFiltration.TendstoEqGtDistAuxAtTopZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
open ProjLine
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}
open VecImpCovec NSInvEqAnd
variable [IsAlgClosed K] (hM : M.totalOf = 1) (X : VecImpCovec a)
include hM
theorem eq_eqGt_and_pred {ε : ℝ} (hε : 0 < ε) : ∃ j₀ x3, ∀ j ≥ j₀, ∀ ϱ ≥ x3, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : Imp2 X ε, Φ.H = X.eqGtZeroModP j θ ϱ ∧ (∀ Z, Φ.Pred63 0 Z) ∧ (∀ Y, Φ.VarT ε Y) ∧ Φ.Pred 0 := by
  have hS := zero_le_nrm X.fieldEqGt
  obtain ⟨η, h6, x2, hη⟩ := ((le101 (E := fun η => 4 * (p + 1) * η * nrm X.fieldEqGt)
    (by fun_prop) (by simp) hε).and ((le101 (E := fun η =>
      (p + 1) * (2 * η * nrm X.fieldEqGt) + p * (2 * η * nrm (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * nrm X.fieldEqGt + p * nrm (X.f 0)) + ((2 * p + 1) * η) ^ 2)
    (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have h8 : 2 * η * nrm X.fieldEqGt ≤ ε := by nlinarith [mul_nonneg hη.le hS, Nat.cast_nonneg (α := ℝ) p]
  have fn130 : Tendsto (fun j : ℕ => 2 / (p : ℝ) ^ j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j₀, h9⟩ := eventually_atTop.1 (fn130.eventually (eventually_le_nhds (half_pos hη)))
  obtain ⟨x3, h10⟩ :=
    eventually_atTop.1 ((RFiltration.tendsto_eq_gt_dist_aux_atTop_zero (X.f 0)).eventually (eventually_le_nhds (half_pos hη)))
  refine ⟨j₀, x3, fun j hj ϱ x4 θ hθ => ?_⟩
  have ofCoords := zero_mulPow_opposite_dist hM X j hθ ϱ
  have le : dist (X.f 0) ((X.f 0).aux11 ϱ) + 2 / p ^ j ≤ η := by linarith [h9 j hj, h10 ϱ x4]
  have h : Zero6 X j (mulPowDefOppositePairSub p X.opposite2 j θ ϱ) η := ⟨ofCoords.inv, ofCoords.pred5, ofCoords.imp2.trans le, ofCoords.distFrobIterInv.trans le⟩
  refine ⟨{ H := eqGtAbsEq X j (mulPowDefOppositePairSub p X.opposite2 j θ ϱ)
            gLfinImpUnit := fun g _ => h.unit_theoremG_succSucc_eqGt g
            zModNeZeroImpSmul2 := fun _ v hr => eqGt_smul_eq_eqGt X j _ hr v
            tail := fun A => by rw [dist_eqGt_zero_eqGt]; linarith
            norm := by rw [nrm_eqGt_zero_eq, sub_self, abs_zero]; exact hε.le
            mean := by rw [eqGt_zero_average_eq, abs_zero]; exact hε.le
            aux25 := fun i hi => (h.aux25 i hi).trans h8
            absInner_Zero := h.abs_inner__zero_add_inner_.trans h8
            aux38 := h.aux38.trans (add_le_add le_rfl x2) }, rfl, fun Z eqGt5 => ?_, fun Y hY => ?_,
    fun N φ hφ n n' hn hk => ?_⟩
  · simpa using h.aux9 eqGt5
  · refine (h.aux45 hY).trans (add_le_add le_rfl (h6.trans ?_))
    exact le_mul_of_one_le_right hε.le (one_le_pow₀ (le_add_of_nonneg_right (zero_le_nrm _)))
  · simpa using sum_inner__absInfty_le X j θ ϱ φ (hφ Unit) hn hk
theorem eqGt_zero_ge_zero (j θ ϱ) : X.eqGtZeroModP j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V' =
    (mapPtEmbEq X.fn203).fn275 j (0 : K) (mulPowDefOppositePairSub p X.opposite2 j θ ϱ) := by
  have keep := mapPt_eq_gt_smul_add_one_mul j (0 : K) X.opposite7 (fun s => (X.zeroAnd13.pred_and_pred_absInfty s).1)
    (pred_mulPow (p := p) X.opposite2 j θ ϱ (predDef_zero8 X)) (pred_mulPow X.opposite2 j θ ϱ (predDef_zero7 X)) (1 / 2)
  simp only [(X.one_div_ge_zero_smul_eq2 _).1, mul_one_div] at keep
  rw [eqGtZeroModP, absEq_zero_eq_absInfty, keep]
theorem unit_theoremAt_zero_one_eqGt_zero_ge (h : RFiltration.Opposite (X.h 1) (X.f 1)) (j θ ϱ) :
    a.unit2 (theoremAtSwapTheorem p 0 1) (X.aux44.eqGtZeroModP j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.aux44.V') =
      (mapPtEmbEq X.fn203).fn275 j (0 : K) (mulPowDefOppositePairSub p h j θ ϱ) := by
  obtain ⟨γ, h₁, h₂⟩ := smul_infty_onePoint_eq (p := p) (neg_ne_zero.2 one_ne_zero)
  have opposite2 := (opposite10 (a.hom (theoremAtSwapTheorem p 0 1)) (a.dimOf _ Unit)).2 X.aux44.opposite2
  have cells := mulPow_eq_mulPow_and (p := p) X.aux44.opposite2 j θ ϱ _ _ opposite2
  have hf : a.unit2 (theoremAtSwapTheorem p 0 1) (X.aux44.f 0) = X.h 1 := by rw [eq487, unit_theoremAt_eq, Equiv.swap_apply_left]
  have hh : a.unit2 (theoremAtSwapTheorem p 0 1) (X.aux44.h 0) = X.f 1 := by rw [eq478, unit_theoremAt_eq2, Equiv.swap_apply_left]
  rw [mulPow_eq_mulPow (p := p) opposite2 h hf hh] at cells
  have fn206 : (fun s => FinSystem.fn101 (a.hom (theoremAtSwapTheorem p 0 1)) (a.dimOf _ Unit) (X.aux44.fn203 s)) = fun s => X.fn203 (γ • s) :=
    funext (unit_theoremAt_zero_one_eq_smul X h₁ h₂)
  rw [eqGt_zero_ge_zero hM, SysAction.unit2, mapPt_eq_mapPt_eq _ _ _ _ _ _ _ cells.1 cells.2, fn206, ← ptEmb_eq_zero_zMod_eq_zero (p := p), mapPt_eq_gt_smul_ptEmb_eq_mapPt,
    h₂, mul_zero]
theorem Imp2.aux448 {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ (Φ : Imp2 X η) (c : ProjLine.OppositePair M),
    (∀ g, a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) c.z = c.z ∧ a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) c.z' = c.z') →
    (∀ i ≤ 1, RFiltration.Pred64 c.z c.z' (X.f i) ∧ RFiltration.Pred64 c.z c.z' (X.h i)) →
    ∃ Φ' : Imp2 X ε, (∀ v, Φ'.H v = c.eq54.unit2 (Φ.H v)) ∧ ∀ δ, Φ.Pred δ → Φ'.Pred δ := by
  obtain ⟨η, h6, x2, hη⟩ := ((le101 (E := fun η => 3 * η) (by fun_prop) (by simp) hε).and
    ((le101 (E := fun η => η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (nrm X.fieldEqGt + η + nrm (X.f 0))))
      (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have le : η ≤ ε := by linarith
  refine ⟨η, hη, fun Φ c inv pred5 => ?_⟩
  have h : InvEqAnd X c := ⟨inv, pred5⟩
  have tail (A : ℝ≥0) : dist (c.eq54.unit2 Φ.H₀) ((c.eq54.unit2 Φ.H₀).aux11 A) = dist Φ.H₀ (Φ.H₀.aux11 A) := by
    rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, RFiltration.dist_aux_pow_eq_integral_max_abs, RFiltration.dist_aux_pow_eq_integral_max_abs, unit_lawOn_eq_lawOn]
  refine ⟨{ H := fun v => c.eq54.unit2 (Φ.H v)
            gLfinImpUnit := fun g v fn94 => by rw [h.unit_theoremG_succSucc_unit, Φ.gLfinImpUnit g v fn94]
            zModNeZeroImpSmul2 := fun r v hr => by rw [Φ.zModNeZeroImpSmul2 r v hr]
            tail := fun A => (tail A).trans_le ((Φ.tail A).trans (add_le_add le_rfl le))
            norm := by rw [nrm_unit_eq_nrm3]; exact Φ.norm.trans le
            mean := by rw [unit_average_eq_average4]; exact Φ.mean.trans le
            aux25 := fun i hi => (h.aux25 Φ i hi).trans le
            absInner_Zero := (h.abs_inner__zero_add_inner_ Φ).trans h6
            aux38 := (h.aux38 Φ hM).trans (add_le_add le_rfl x2) }, fun _ => rfl,
    fun δ predPred N φ hφ n n' hn hk => ?_⟩
  exact (predPred N φ hφ n n' hn hk).trans (inner__le_inner__unit c φ (hφ Unit) hn hk _)

end CoreLib.ModP
