import Arithmetic.ExplicitBounds.NSEqGtImp.GlobalSystemDegreeFnFinsetPrimes
import Arithmetic.CoreLib.MetricCone.InnerSubInnerLeNrmMulDist
import Arithmetic.CoreLib.RFiltration.LawOnEqJointMap
import Arithmetic.CoreLib.RFiltration.CompStepEqStep
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul
import Arithmetic.CoreLib.FieldSystem.FieldSystem
import Arithmetic.ExplicitBounds.NSEqGtExists.GlobalSystem2

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSEqGtImp
open CoreLib CoreLib.NSAbsFinEq MetricCone

private theorem pushforward_comp_eq_comp {L L' : Type*} [ValLattice L] [ValLattice L'] (f : L →o L') (fn94) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : RFiltration.Struct34 φ) (hc : Continuous φ) (x : RFiltration L) :
    RFiltration.pushforward f fn94 ht (RFiltration.comp φ h x) = RFiltration.comp φ h (RFiltration.pushforward f fn94 ht x) := by
  ext a
  rw [RFiltration.pushforward_step_eq_step]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [RFiltration.NSAuxAverageEq.comp_step_eq_top h _ h1, RFiltration.NSAuxAverageEq.comp_step_eq_top h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [RFiltration.NSAuxAverageEq.comp_step_eq_bot h _ h2,
      RFiltration.NSAuxAverageEq.comp_step_eq_bot h _ h2, RFiltration.bot_eq_bot4 f fn94]
  push Not at h1 h2
  obtain ⟨b₀, hb₀⟩ := h1
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨b₀, fun b hb =>
    le_of_not_gt fun hlt => (hb.trans (h.mono hlt.le)).not_gt hb₀⟩
  have hmem : a ≤ φ (sInf {b | a ≤ φ b}) :=
    (isClosed_le continuous_const hc).csInf_mem h2 hbdd
  have hiff : ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [RFiltration.NSAuxAverageEq.comp_step_eq_step h _ hiff, RFiltration.NSAuxAverageEq.comp_step_eq_step h _ hiff]
  rfl

theorem globalSystem7 (hV : FintypeImpAndFintypeImp) : GlobalSystemDegreeFnFinsetPrimes32 := by
  intro A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP h6 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ B.card + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  rw [Finset.mem_union, not_or] at h6
  obtain ⟨hs, hc⟩ := hM P hP h6.2
  have h8 := hH _ F E p Z (Φ P) hE hs hc
  refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP h6.1 _ h8⟩
  rw [hw P hP _ g h8.1]
  congr 1
  funext β ω
  exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)

theorem globalSystem5 (hR : NSEqGtExists.GlobalSystemAndGlobalSystem2) : GlobalSystemDegreeFnFinsetPrimes29 := by
  intro A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP h6 E hE => ?_⟩
  · calc ((B ∪ B' ∪ C).card : ℝ) ≤ B.card + B'.card + C.card := by
          exact_mod_cast (Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ m + m' + S.mulThresholdAdd := by gcongr
  simp only [Finset.mem_union, not_or] at h6
  obtain ⟨⟨hP₁, hP₂⟩, hP₃⟩ := h6
  obtain ⟨u, hu, d₁⟩ := hw P hP hP₁ E hE
  obtain ⟨u', hu', d₂⟩ := hw' P hP hP₂ E hE
  refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
  · change (A.res P).eqEq9 g (u ⊞₂ u') = u ⊞₂ u'
    rw [FieldSystem.eqEq_eq_eqEq11]
    exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
  · have t := (hc P hP hP₃).2.1
    have addAdd := CoreLib.MetricCone.dist_dist2 (A.pushforwardEqRes P y) (A.pushforwardEqRes P y') u u'
    have fn103 := dist_triangle (A.pushforwardEqRes P (y ⊞₂ y')) (A.pushforwardEqRes P y ⊞₂ A.pushforwardEqRes P y') (u ⊞₂ u')
    linarith

theorem globalSystem17 : GlobalSystemDegreeFnFinsetPrimes28 := by
  intro A d n S σ _ _ F y e p m ξ ⟨B, hB, hw⟩
  refine ⟨B, hB, fun P hP h6 E hE => ?_⟩
  obtain ⟨u, hu, hd⟩ := hw P hP h6 E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · change (A.res P).eqEq9 g (ξ • u) = ξ • u
    rw [FieldSystem.eqEq_smul_eq_smul]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [GlobalSystem.pushforwardEq_smul_eq_smul, CoreLib.MetricCone.dist_smul_eq_mul_dist]
    exact mul_le_mul_of_nonneg_left hd ξ.coe_nonneg

theorem globalSystem34 : GlobalSystemDegreeFnFinsetPrimes10 := by
  intro A d n S σ _ _ F y y' e e' p m ⟨B, hB, hw⟩ hd
  refine ⟨B, hB, fun P hP h6 E hE => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hw P hP h6 E hE
  refine ⟨u, hu, ?_⟩
  have subLe : dist (A.pushforwardEqRes P y') (A.pushforwardEqRes P y) ≤ dist y' y := by
    simpa using (CoreLib.GlobalSystem.pushforwardEq (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.pushforwardEqRes P y') (A.pushforwardEqRes P y) u]

theorem globalSystem29 : GlobalSystemDegreeFnFinsetPrimes37 := by
  intro A d n S σ _ _ F y e p m φ hφ hL ⟨B, hB, hw⟩
  refine ⟨B, hB, fun P hP h6 E hE => ?_⟩
  obtain ⟨u, hu, hd⟩ := hw P hP h6 E hE
  refine ⟨RFiltration.comp φ hφ u, fun g hg => ?_, ?_⟩
  · exact (pushforward_comp_eq_comp ⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩
      ((A.res P).fintypeSubDimOf g Unit) (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous
      u).trans (congrArg (RFiltration.comp φ hφ) (hu g hg))
  · have h8 : A.pushforwardEqRes P (RFiltration.comp φ hφ y) = RFiltration.comp φ hφ (A.pushforwardEqRes P y) :=
      pushforward_comp_eq_comp (A.red P (ι := Unit)) (A.fintypeSubDimOfEq P) (A.red_top_sub_unit P) hφ hL.continuous y
    rw [h8]
    simpa using ((RFiltration.lipschitzWith_comp_rFiltration_imp_rFiltration hφ hL).dist_le_mul _ _).trans (by simpa using hd)

end ExplicitBounds2.NSEqGtImp
