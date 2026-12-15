module

public import Arithmetic.CoreLib.ModP.AddOneDefBoxOmega
public import Arithmetic.CoreLib.ModP.InjectiveCompEqSmulOne

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.Pred28
open MetricCone NSAbsAverageAbs

section Field
variable {K : Type} [Field K] {M : FinSystem.{0} K} {k m : ℕ}

def oneSubAdd (i : Fin (m + 1)) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -((i : ℕ) + 1); 0, 1]

theorem ptMatrix_addOne_onePoint_eq (i : Fin (m + 1)) : ProjLine.ptMatrix (addOneDefBoxOmega K i : OnePoint K) = castMat K (oneSubAdd i) := by
  rw [ptMatrix_onePoint_eq_one]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [oneSubAdd, addOneDefBoxOmega]

theorem supEq_oneSub_le_add (i : Fin (m + 1)) : supEqGtOneNatAbs (oneSubAdd i) ≤ m + 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  have := i.2
  fin_cases a <;> fin_cases b <;> simp [oneSubAdd]
  omega

theorem eqPt_pred_one {c : Fin k → K} (h : Function.Injective c) (U : Fin k → M.Sub Unit) {x : K}
    (hx : ∀ v, x ≠ c v) : (eqPtMatrixOnePoint c h U).Pred49 (x, 1) :=
  ⟨ne_zero34 x, fun v => by simpa [ProjLine.Data2.mulSum, eqPtMatrixOnePoint, ptMatrix_onePoint_eq_one, ← sub_eq_add_neg, sub_eq_zero] using hx v⟩

theorem injectiveComp_eq_smul_eqPt [Infinite K] (hM : M.totalOf = 1) {ι : Type} {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {z : ι → M.F}
    {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) {x : K} (hx : ∀ v, x ≠ ν (σ v)) :
    injectiveCompSmul hM ν ϑ r z σ x = (ϑ • (eqPtMatrixOnePoint _ h (fn225 ϑ r z σ)).eq20 (x, 1)).aux30 (-(r * ϑ)) := by
  rw [injectiveComp_eq_smul_one hM h, ← ProjLine.Data2.eq502 _ (eqPt_pred_one h _ hx)]

theorem indic_smul_step_eq {W : FieldSystem K} (g : Ren) (z : W.M.F) (a : ℝ) :
    RFiltration.indic ((g • z).step a) = g • (RFiltration.indic (z.step a) : W.M.F) :=
  (RFiltration.pushforward_indic_eq_indic _ (W.fintypeSubDimOf g Unit) ((W.act.hom g).app Unit).map_top' _).symm
end Field

variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {k m : ℕ}

theorem tov999155_eq_eqPt_and {σ : Fin k → Fin (m + 1)} (h : Function.Injective (addOneDefBoxOmega ℚ ∘ σ)) {U : Fin k → A.M.Sub Unit}
    (hU : ∀ v, A.RangeStepFinite (RFiltration.indic (U v))) :
    ∃ E : GlobalSystem.Data2FinImpMatrixFin A k, E.toData2 = eqPtMatrixOnePoint _ h U ∧ E.H = m + 1 ∧ ∀ v, E.field40 v = oneSubAdd (σ v) :=
  ⟨{ toData2 := eqPtMatrixOnePoint _ h U
     field40 := fun v => oneSubAdd (σ v)
     cast := fun v => ptMatrix_addOne_onePoint_eq (σ v)
     one := fun v => by simp [oneSubAdd]
     fin := hU
     H := m + 1
     bound := fun v => supEq_oneSub_le_add (σ v) }, rfl, rfl, fun _ => rfl⟩

variable {ϑ : ℝ≥0} {r : ℕ} {z₀ : A.M.F} (g : Fin (m + 1) → Ren) {σ : Fin (2 * r) → Fin (m + 1)}

theorem rangeStep_indic_eq_gt (hA : Struct65 d C) (h6 : 0 < ϑ) (fin : A.RangeStepFinite z₀) (fn130 : StepEqStepMulDiv z₀ ϑ (r * ϑ)) :
    (∀ v, A.RangeStepFinite (RFiltration.indic (fn225 ϑ r (fun i => g i • z₀) σ v))) ∧
      ϑ * ∑ v, d.D (RFiltration.indic (fn225 ϑ r (fun i => g i • z₀) σ v)) = d.D z₀ := by
  obtain ⟨h₁, h₂⟩ := rangeStep_indic_step_and hA fin (show (0 : ℝ) < ϑ from h6) fn130
  simp only [fn225, stepAddOne, indic_smul_step_eq]
  exact ⟨fun v => (h₁ _).eqEq9 _, by rw [← h₂]; congr 1; exact Finset.sum_congr rfl fun v _ => d.eqEq_eq5 _ (h₁ _)⟩

theorem rangeStep_injectiveComp_mass_addOne (hA : Struct65 d C) (h6 : 0 < ϑ) (fin : A.RangeStepFinite z₀) (fn130 : StepEqStepMulDiv z₀ ϑ (r * ϑ))
    (h : Function.Injective (addOneDefBoxOmega ℚ ∘ σ)) :
    A.RangeStepFinite (injectiveCompSmul A.mass (addOneDefBoxOmega ℚ) ϑ r (fun i => g i • z₀) σ 0) ∧
      d.D (injectiveCompSmul A.mass (addOneDefBoxOmega ℚ) ϑ r (fun i => g i • z₀) σ 0) ≤
        d.D z₀ + ϑ * (C * (2 * r) ^ 2 * Real.log (2 * (m + 1) * (2 * r))) := by
  obtain ⟨h₁, h₂⟩ := rangeStep_indic_eq_gt g (σ := σ) hA h6 fin fn130
  obtain ⟨E, hE, hH, -⟩ := tov999155_eq_eqPt_and h h₁
  have off : ∀ v, (0 : ℚ) ≠ addOneDefBoxOmega ℚ (σ v) := fun v => (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)).symm
  have point : oneNamespaceGlobalSystem (0, 1) = (0, 1) := by simp [oneNamespaceGlobalSystem]
  have eq_add : E.eq_add = 2 * r := by simp [hE, ProjLine.Data2.eq_add, eqPtMatrixOnePoint]
  have h8 := hA.dataFin E (0, 1) isCoprime_one_right (by rw [point, hE]; exact eqPt_pred_one h _ off)
  rw [injectiveComp_eq_smul_eqPt A.mass h off, d.smul_eq_mul2]
  refine ⟨((GlobalSystem.rangeStep2 _ h₁ _).smul _).aux30 _, ?_⟩
  rw [point, eq_add, hH, hE] at h8
  rw [← h₂, ← mul_add]
  refine mul_le_mul_of_nonneg_left (h8.trans_eq ?_) ϑ.2
  simp [ht, eqPtMatrixOnePoint]

theorem dist_pushforwardEq_injectiveComp_mass (P : Nat.Primes) (h : Function.Injective (addOneDefBoxOmega ℚ ∘ σ))
    (h' : Function.Injective (addOneDefBoxOmega (AlgebraicClosureZModOne P) ∘ σ)) {E : GlobalSystem.Data2FinImpMatrixFin A (2 * r)}
    (hE : E.toData2 = eqPtMatrixOnePoint _ h (fn225 ϑ r (fun i => g i • z₀) σ)) (hg : ∀ v, E.field40 v = oneSubAdd (σ v)) {δ : ℝ}
    (hδ : ∀ E' : ProjLine.Data2 (A.res P).M (2 * r), E.EqCastMatAnd P E' → ∀ x : ℤ × ℤ, E'.Pred49 (x.1, x.2) →
      dist (A.pushforwardEqRes P (E.eq20 (oneNamespaceGlobalSystem x))) (E'.eq20 (x.1, x.2)) ≤ δ) (x : ℕ) (hx : ∀ v, (x : AlgebraicClosureZModOne P) ≠ addOneDefBoxOmega _ (σ v)) :
    dist (A.pushforwardEqRes P (injectiveCompSmul A.mass (addOneDefBoxOmega ℚ) ϑ r (fun i => g i • z₀) σ x))
      (injectiveCompSmul (A.res P).mass (addOneDefBoxOmega _) ϑ r (fun i => g i • A.pushforwardEqRes P z₀) σ x) ≤ ϑ * δ := by
  have off : ∀ v, (x : ℚ) ≠ addOneDefBoxOmega ℚ (σ v) := fun v e => hx v (congrArg _ (Nat.cast_injective e))
  have red : E.EqCastMatAnd P (eqPtMatrixOnePoint _ h' (fn225 ϑ r (fun i => g i • A.pushforwardEqRes P z₀) σ)) := by
    refine ⟨fun v => (hg v).symm ▸ ptMatrix_addOne_onePoint_eq (σ v), fun v => ?_, by rw [hE]; rfl⟩
    rw [hE]
    simp only [eqPtMatrixOnePoint, fn225, stepAddOne, GlobalSystem.pushforwardEq_indic_eq_indic, ← pushforwardEq_smul_eq_smul_pushforwardEq, GlobalSystem.pushforwardEq_step_eq_red]
  have key := hδ _ red (x, 1) (by simpa using eqPt_pred_one h' _ hx)
  rw [injectiveComp_eq_smul_eqPt _ h off, injectiveComp_eq_smul_eqPt _ h' hx, GlobalSystem.pushforwardEq_aux_eq_pushforwardEq, GlobalSystem.pushforwardEq_smul_eq_smul, RFiltration.dist_aux_eq_dist2,
    MetricCone.dist_smul_eq_mul_dist]
  refine mul_le_mul_of_nonneg_left ?_ ϑ.2
  simpa [oneNamespaceGlobalSystem, hE] using key

end CoreLib.ModP.Pred28
