module

public import Arithmetic.CoreLib.Networks.OneOneEqExpSubAddPowMul
public import Arithmetic.CoreLib.Networks.RelEqRel
public import Arithmetic.CoreLib.GaussianRealRealIciEq
import Arithmetic.CoreLib.Networks.HeightFnRealIciEq
import Arithmetic.CoreLib.NSAbsOneMem.TendstoEqGtReal

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.Networks.NSAddTrivObj

theorem integral_one_mul_gaussianReal (p q s : ℝ) : ∫ z, z.1 * z.2 ∂gaussianRealZeroOneProdGaussianReal p q s = p * q := by
  have sq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have one : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable one_le_two
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have form : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + s * z.2) = p * q * z.1 ^ 2 + p * s * (z.1 * z.2) := fun z => by ring
  rw [integral_gaussianReal_eq_integral_mul_one_mul p q s (f := fun z => z.1 * z.2) (by fun_prop)]
  simp only [form]
  rw [integral_add ((sq.comp_fst _).const_mul _) ((one.mul_prod one).const_mul _), integral_const_mul,
    integral_const_mul, integral_prod_mul (fun t : ℝ => t) fun t : ℝ => t, integral_fun_fst fun t : ℝ => t ^ 2, second]
  simp

variable {C R J : Type} {r : FintypeImpTagNamespace C R} {ρ : ZeroImpSubUnitImp r} {c₀ : C} {r₀ : R}

theorem le_zero12 (ρ : ZeroImpSubUnitImp r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) : ρ.K k₀ ≤ ρ.zero3 k₀ γ c b :=
  (ρ.isGLB_abs_exists_ge_zero_eq_sub k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right

theorem zero_le20 (ρ : ZeroImpSubUnitImp r) (k₀ : Tag R) {γ : ℝ → C} (h : γ 0 = c₀) (c b : ℝ) :
    ρ.zero3 k₀ γ c b ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.isGLB_abs_exists_ge_zero_eq_sub k₀ γ c b).1 ⟨0, le_rfl, by rw [zero_mul, sub_zero, h]⟩

variable {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : field4 r pc pr G)
  (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀)
include h hc hr

theorem rel_zero_eq_one (ρ : ZeroImpSubUnitImp r) (j : J) : ρ.M.rel (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) = 1 := by
  have one := h.oneOne_eq2 hc hr j le_rfl 0 0
  rw [hc] at one
  simp [ρ.M.rel_eq_rel8, ρ.rel_eq2, one]

variable (W : Zero3 ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩))

theorem totalOf_eq_one3 (j : J) : W.N.totalOf = 1 := by
  rw [← FinSystem.totalOf_eq, NSAntiAntitoneEq.totalOf_sub_unit_eq W le_sup_right, rel_zero_eq_one h hc hr ρ j, ENNReal.toReal_one]

theorem antiAntitone_eq_gt (j : J) : AntiAntitoneStep fun b => W.read Unit (ρ.zero3 ⟨r₀, 0⟩ (pc j) 0 b) := by
  refine NSAbsOneMem.antiAntitone5 (fun _ _ hb => (W.read Unit).mono (ρ.zero_le_zero8 _ _ le_rfl hb))
    ((gaussianReal 0 1).map fun z => √(G j j) * z) ?_ (fun b => ?_) ?_
  · exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2 ((memLp_id_gaussianReal 2).const_mul _)
  · rw [NSAntiAntitoneEq.read_unit_eq_rel W (le_zero12 ρ _ _ _ _) (zero_le20 ρ _ (hc j) _ _), h.rel_zero_eq_ofReal_exp_mul_gaussianReal hc hr, Real.exp_zero, one_mul,
      map_measureReal_apply (by fun_prop) measurableSet_Ici]
    exact ENNReal.toReal_ofReal measureReal_nonneg
  · rw [FinSystem.totalOf_eq, totalOf_eq_one3 h hc hr W j, probReal_univ]

variable {j j' : J} {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j') (hs : q ^ 2 + s ^ 2 = G j' j')
include hp hq hs

theorem dimOf_eq_read_unit (a b : ℝ) : FinSystem.dimOf (M := W.N) (W.read Unit (ρ.zero3 ⟨r₀, 0⟩ (pc j) 0 a) ⊓
    W.read Unit (ρ.zero3 ⟨r₀, 0⟩ (pc j') 0 b)) = gaussianRealZeroOne p q s a b := by
  rw [← NSAntiAntitoneEq.field130 W (le_zero12 ρ _ _ _ _) (zero_le20 ρ _ (hc j) _ _) (le_zero12 ρ _ _ _ _) (zero_le20 ρ _ (hc j') _ _),
    ← FinSystem.eq_dimOf, NSAntiAntitoneEq.read_unit_eq_rel W (le_inf (le_zero12 ρ _ _ _ _) (le_zero12 ρ _ _ _ _))
      (inf_le_left.trans (zero_le20 ρ _ (hc j) _ _)), h.rel_zero_eq_ofReal_gaussianReal hc hr ρ j j' hp hq hs]
  exact ENNReal.toReal_ofReal measureReal_nonneg

theorem inner__eq6 {x y : W.N.F} (hx : ∀ b, x.step b = W.read Unit (ρ.zero3 ⟨r₀, 0⟩ (pc j) 0 b))
    (hy : ∀ b, y.step b = W.read Unit (ρ.zero3 ⟨r₀, 0⟩ (pc j') 0 b)) : MetricCone.inner_ x y = G j j' := by
  have law : RFiltration.joint x y = gaussianRealZeroOneProdGaussianReal p q s := RFiltration.joint_eq x y fun a b => by
    rw [gaussianReal_real_ici_eq, hx, hy, FinSystem.eq_dimOf, dimOf_eq_read_unit h hc hr W hp hq hs]
  rw [RFiltration.inner__eq, law, integral_one_mul_gaussianReal, hq]

end CoreLib.Networks.NSAddTrivObj
