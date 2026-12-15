module

public import Arithmetic.CoreLib.ModP.InjectiveCompSmul
public import Arithmetic.CoreLib.ModP.InnerEqSubMulAverageAddMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSAbsAverageAbs
open MetricCone

variable {K : Type} [Field K] {M : FinSystem.{0} K}

theorem ne_zero34 (s : K) : ((s, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

theorem zero_le47 (𝔟 : ProjLine.SatIsSaturatedNamespace M) (h : 𝔟.BddAboveRangeEq) : 0 ≤ 𝔟.fn179 := by
  refine le_ciSup_of_le h 0 ?_
  have top : FinSystem.dimOf (⊤ : M.Sub (Fin 0)) = 0 := by simp [FinSystem.dimOf_top_sub_eq]
  have := FinSystem.strictMono_dimOf_sub_imp.monotone (le_top : 𝔟.b 0 ≤ ⊤)
  simp only [Nat.cast_zero, zero_mul]
  linarith

theorem zero_le55 (c : ProjLine.Struct21 M) : 0 ≤ c.fn179 := integral_nonneg fun a => zero_le47 _ (c.deg a)

theorem integralIn_zero : ProjLine.IntegralIn (0 : M.F) 0 := by
  refine ⟨fun a => ?_, RFiltration.const_rFiltration_step_eq_top (by norm_num), RFiltration.const_rFiltration_step_eq (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  simp only [RFiltration.zero_rFiltration_step_zero, h₀]

variable [Infinite K] (hM : M.totalOf = 1) {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit)

theorem sum_eq_limUnder_and (D : ProjLine.Data2 M k) : D.sum3 (D.h hM) = (D.h hM).limUnderCofiniteEq (D.h hM) ∧ ∀ p ≠ 0,
    ProjLine.IntegralIn ((D.h hM).eq20 p) D.eq_add ∧ ((D.h hM).eq20 p).average = ∑ v, (D.z v).average ∧
      nrm ((D.h hM).eq20 p) ^ 2 = (D.h hM).limUnderCofiniteEq (D.h hM) :=
  ⟨D.sum_eqGt_eq_limUnder, fun _ hp => ⟨D.integralIn13 hp, D.average_eq_sum_average hp, (D.eqGtTheoremPred.limUnder_eq_nrm_pow hp).symm⟩⟩

abbrev fn238 : ProjLine.Struct21 M := (eqPtMatrixOnePoint c hc U).h hM

theorem one_average_eq_sum (s : K) : ((fn238 hM hc U).eq20 (s, 1)).average = ∑ v, val (U v) := by
  refine (((sum_eq_limUnder_and hM (eqPtMatrixOnePoint c hc U)).2 _ (ne_zero34 s)).2.1).trans ?_
  exact Finset.sum_congr rfl fun v _ => RFiltration.indic_average_eq (U v)

theorem nrm_one_pow_eq_limUnder (s : K) : nrm ((fn238 hM hc U).eq20 (s, 1)) ^ 2 = (fn238 hM hc U).limUnderCofiniteEq (fn238 hM hc U) :=
  ((sum_eq_limUnder_and hM (eqPtMatrixOnePoint c hc U)).2 _ (ne_zero34 s)).2.2

theorem one_step_zero_eq (s : K) : ((fn238 hM hc U).eq20 (s, 1)).step 0 = ⊤ := by
  let D₀ : ProjLine.Data2 M k := { eqPtMatrixOnePoint c hc U with z := fun _ => 0, R := fun _ => 0, int := fun _ => integralIn_zero }
  have top : ((D₀.h hM).eq20 (s, 1)).step (-(D₀.eq_add : ℝ)) = ⊤ :=
    ((sum_eq_limUnder_and hM D₀).2 _ (ne_zero34 s)).1.2.1
  have eq_add : D₀.eq_add = 0 := Finset.sum_const_zero
  rw [eq_add, Nat.cast_zero, neg_zero] at top
  rw [eq_top_iff, ← top]
  refine ProjLine.SatIsSaturatedNamespace.le244 (ProjLine.step_le_step8 D₀ (eqPtMatrixOnePoint c hc U) rfl (fun v a => ?_) 0) _
  change (0 : M.F).step a ≤ (RFiltration.indic (U v)).step a
  rw [RFiltration.zero_rFiltration_step_zero, RFiltration.indic_step_eq_le]
  split_ifs <;> simp

theorem one_step_eq_bot (s : K) {a : ℝ} (ha : (k : ℝ) < a) : ((fn238 hM hc U).eq20 (s, 1)).step a = ⊥ := by
  have fn225 : ProjLine.IntegralIn ((fn238 hM hc U).eq20 (s, 1)) (eqPtMatrixOnePoint c hc U).eq_add :=
    ((sum_eq_limUnder_and hM (eqPtMatrixOnePoint c hc U)).2 _ (ne_zero34 s)).1
  have eq_add : (eqPtMatrixOnePoint c hc U).eq_add = k := by simp [ProjLine.Data2.eq_add, eqPtMatrixOnePoint]
  rw [eq_add] at fn225
  rw [fn225.1, eq_bot_iff, ← fn225.2.2]
  refine RFiltration.anti _ ?_
  have : (k : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact_mod_cast this

theorem nrm_one_pow_add (s : K) : nrm ((fn238 hM hc U).eq20 (s, 1)) ^ 2 + (fn238 hM hc U).fn179 ≤
    ∑ v, inner_ (RFiltration.indic (U v)) ((fn238 hM hc U).eq20 (c v, 1)) := by
  have deg : (eqPtMatrixOnePoint c hc U).sum3 (fn238 hM hc U) = (fn238 hM hc U).limUnderCofiniteEq (fn238 hM hc U) :=
    (sum_eq_limUnder_and hM (eqPtMatrixOnePoint c hc U)).1
  rw [nrm_one_pow_eq_limUnder, ← deg, ProjLine.Data2.sum3, sub_add_cancel]
  refine Finset.sum_le_sum fun v _ => ?_
  simpa [eqPtMatrixOnePoint, ptMatrix_onePoint_eq_one] using
    (ProjLine.limUnder_cofinite_eq_gt (ptMatrix_onePoint_det_ne (c v)) (fn238 hM hc U) (RFiltration.indic (U v)) 1 (integralIn_indic_one (U v))).2

theorem dist_one_update_bot (v : Fin k) (s : K) :
    dist ((fn238 hM hc U).eq20 (s, 1)) ((fn238 hM hc (Function.update U v ⊥)).eq20 (s, 1)) ≤ 1 := by
  refine (ProjLine.dist_le_sum_dist4 (eqPtMatrixOnePoint c hc U) (eqPtMatrixOnePoint c hc (Function.update U v ⊥)) rfl _ (ne_zero34 s)).trans ?_
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [eqPtMatrixOnePoint, Function.update_of_ne hw]) (by simp)]
  simpa [eqPtMatrixOnePoint, RFiltration.indic_bot_eq_zero, nrm] using nrm_indic_le_one (L := M.Sub Unit) hM (U v)

theorem update_bot_one_eq {k : ℕ} {c : Fin (k + 1) → K} (hc : Function.Injective c) (U : Fin (k + 1) → M.Sub Unit)
    (v : Fin (k + 1)) (s : K) : (fn238 hM hc (Function.update U v ⊥)).eq20 (s, 1) =
      (fn238 hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).eq20 (s, 1) := by
  have := ProjLine.smul_eq_aux_sum (eqPtMatrixOnePoint _ (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove))
    (eqPtMatrixOnePoint c hc (Function.update U v ⊥)) v.succAboveEmb 0 (fun w => ⟨1, (one_smul _ _).symm⟩)
    (fun w => by simp [eqPtMatrixOnePoint]) (fun w hw => ?_) (s, 1) 1 one_ne_zero
  · simpa using this
  · obtain rfl : w = v := by simpa using hw
    simp [eqPtMatrixOnePoint, RFiltration.indic_bot_eq_zero]

theorem dist_one_le {c' : Fin k → K} (hc' : Function.Injective c') (U' : Fin k → M.Sub Unit) (v : Fin k)
    (h : ∀ w ≠ v, c w = c' w ∧ U w = U' w) (s : K) :
    dist ((fn238 hM hc U).eq20 (s, 1)) ((fn238 hM hc' U').eq20 (s, 1)) ≤ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := v.pos; omega⟩
  have h₁ := dist_one_update_bot hM hc U v s
  have h₂ := dist_one_update_bot hM hc' U' v s
  have fieldMulEq : c' ∘ v.succAbove = c ∘ v.succAbove := funext fun w => (h _ (v.succAbove_ne w)).1.symm
  have h6 : U' ∘ v.succAbove = U ∘ v.succAbove := funext fun w => (h _ (v.succAbove_ne w)).2.symm
  rw [update_bot_one_eq] at h₁ h₂
  simp only [fieldMulEq, h6] at h₂
  linarith [dist_triangle_right ((fn238 hM hc U).eq20 (s, 1)) ((fn238 hM hc' U').eq20 (s, 1))
    ((fn238 hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).eq20 (s, 1))]

end CoreLib.ModP.NSAbsAverageAbs
