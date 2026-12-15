module

public import Arithmetic.CoreLib.FinSystem.AbsExistsMemEqVariable
public import Arithmetic.CoreLib.RFiltration.StepLeStepAdd
public import Arithmetic.CoreLib.EqGtLeAddCardMulAverage

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u
open LatticeSystem LatticeSystem.Sub MetricCone

namespace FinSystem
variable {R : Type} [CommRing R] {M : FinSystem.{u} R} {ι : Type} [Fintype ι]
namespace FinAddOne
variable (C : M.FinAddOne)

theorem dimOf_eq_sum_dimOf_sub_dimOf_low (S : Fin C.n → M.Sub ι) :
    dimOf (M := C.eq53) (C.eq5 S) = ∑ j, (dimOf (S j ⊓ C.up ι j) - dimOf (S j ⊓ C.low ι j)) := by
  simp only [dimOf_eq_sum_dimOf2, dimOf_eq]

theorem dimOf_eq_sub_dimOf {S S' : Fin C.n → M.Sub ι} (h : ∀ j, S' j ≤ S j) :
    dimOf (M := C.eq53) (C.eq5 S) - dimOf (M := C.eq53) (C.eq5 S') ≤ ∑ j, (dimOf (S j) - dimOf (S' j)) := by
  rw [dimOf_eq_sum_dimOf_sub_dimOf_low, dimOf_eq_sum_dimOf_sub_dimOf_low, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h₁ := ModularVal.sub_le_sub4 (C.up ι j) (h j)
  have h₂ := dimOf_le_dimOf2 (inf_le_inf_right (C.low ι j) (h j))
  simp only [eq_dimOf, inf_comm (C.up ι j)] at h₁
  linarith

theorem antiAntitone_eq_sub_unit_eq_gt_eq (c : Fin C.n → ℝ) (y : M.F) :
    AntiAntitoneStep (L := C.eq53.Sub Unit) fun a => C.eq5 fun j => y.step (a + c j) := by
  refine RFiltration.antiAntitone3 (fun j => y.aux30 (-c j))
    (fun a b h => C.le249 fun j => C.le174 j (y.anti (by linarith)))
    (fun a b h => ?_) (fun a => ?_) fun a => ?_
  · simpa [eq_dimOf] using C.dimOf_eq_sub_dimOf fun j => y.anti (by linarith : a + c j ≤ b + c j)
  · simpa [eq_dimOf, C.eq_bot7, dimOf_bot_sub_eq] using
      C.dimOf_eq_sub_dimOf (S := fun j => y.step (a + c j)) (S' := fun _ => ⊥) fun j => bot_le
  · simpa [eq_dimOf, C.eq_top10, CoreLib.totalOf] using
      C.dimOf_eq_sub_dimOf (S' := fun j => y.step (a + c j)) (S := fun _ => ⊤) fun j => le_top

def fn210 (c : Fin C.n → ℝ) (y : M.F) : C.eq53.F := RFiltration.ofData _ (C.antiAntitone_eq_sub_unit_eq_gt_eq c y)
theorem step_eq_gt_step (c : Fin C.n → ℝ) (y : M.F) (a : ℝ) : (C.fn210 c y).step a = C.eq5 fun j => y.step (a + c j) := rfl
theorem step_eq_defFin_unit (y : M.F) (a : ℝ) : (C.fn239 y).step a = C.defFinAddEq Unit (y.step a) := rfl
theorem zero8 (y : M.F) : C.fn210 0 y = C.fn239 y := by
  ext1
  funext a
  simp [step_eq_gt_step, step_eq_defFin_unit, defFin_eq_gt]
theorem smul_eq_smul44 (t : ℝ≥0) (y : M.F) : C.fn239 (t • y) = t • C.fn239 y := RFiltration.pushforward_smul_eq_smul _ _ _ t y
theorem average_eq_average3 (y : M.F) : (C.fn239 y).average = y.average := RFiltration.pushforward_average_eq_average _ _ _ y
theorem lawOn_eq_lawOn5 (y : M.F) : (C.fn239 y).lawOn = y.lawOn := RFiltration.pushforward_lawOn_eq_lawOn _ _ _ y
theorem nrm_eq_nrm5 (y : M.F) : nrm (C.fn239 y) = nrm y := (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ y y).2
theorem dist_le_dist4 (y y' : M.F) : dist (C.fn239 y) (C.fn239 y') ≤ dist y y' := by
  simpa [fn239] using (RFiltration.lipschitzWith_one_pushforward _ _ _).dist_le_mul y y'

def heightFn (c : Fin C.n → ℝ) : ℝ := ∑ j, c j * (dimOf (C.up Unit j) - dimOf (C.low Unit j))

private theorem average_eq_sum_inner_ (c : Fin C.n → ℝ) (y : M.F) : (C.fn210 c y).average =
    ∑ j, (inner_ (RFiltration.indic (C.up Unit j)) y - inner_ (RFiltration.indic (C.low Unit j)) y) - C.heightFn c := by
  have hm : CoreLib.totalOf (C.eq53.Sub Unit) = ∑ j, (dimOf (C.up Unit j) - dimOf (C.low Unit j)) := by
    rw [CoreLib.totalOf, ← C.eq_top10 (S := fun _ => ⊤) fun _ => le_top, eq_dimOf, dimOf_eq_sum_dimOf_sub_dimOf_low]
    simp only [top_inf_eq]
  have int := fun (S : M.Sub Unit) j => RFiltration.integrable_eq_gt_step_sub_le_zero2 S (y.aux30 (-c j))
  have e : ∀ a, val ((C.fn210 c y).step a) - (if a ≤ 0 then CoreLib.totalOf (C.eq53.Sub Unit) else 0) =
      ∑ j, ((val (C.up Unit j ⊓ (y.aux30 (-c j)).step a) - if a ≤ 0 then val (C.up Unit j) else 0) -
        (val (C.low Unit j ⊓ (y.aux30 (-c j)).step a) - if a ≤ 0 then val (C.low Unit j) else 0)) := fun a => by
    rw [step_eq_gt_step, eq_dimOf, dimOf_eq_sum_dimOf_sub_dimOf_low, hm]
    simp only [eq_dimOf, RFiltration.aux_step_eq_step_sub, sub_neg_eq_add, inf_comm (y.step _)]
    split_ifs
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [sub_zero]
  rw [RFiltration.average_eq_integral_step_sub_le_zero]
  simp only [e]
  rw [integral_finsetSum _ fun j _ => by exact (int _ j).sub (int _ j), heightFn, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sub (int _ j) (int _ j), ← RFiltration.inner__indic_eq_integral_step_sub_le, ← RFiltration.inner__indic_eq_integral_step_sub_le, RFiltration.inner__aux_eq_inner__add_mul_average,
    RFiltration.inner__aux_eq_inner__add_mul_average, RFiltration.indic_average_eq, RFiltration.indic_average_eq, eq_dimOf, eq_dimOf]
  ring

theorem average_eq_average_sub (c : Fin C.n → ℝ) (y : M.F) : (C.fn210 c y).average = y.average - C.heightFn c := by
  have h := C.average_eq_sum_inner_ 0 y
  rw [zero8, average_eq_average3] at h
  rw [average_eq_sum_inner_, h]
  simp [heightFn]

theorem eq508 (c c' : Fin C.n → ℝ) {y z : M.F}
    (h : ∀ j a b, C.fn237 j (y.step a) ⊓ C.fn237 j (z.step b) ≤ C.fn237 j (y.step a ⊓ z.step b)) :
    C.fn210 c y ⊞₂ C.fn210 c' z = C.fn210 (c + c') (y ⊞₂ z) := by
  refine RFiltration.eq259 (fun a b => ?_) (le_of_eq ?_)
  · rw [step_eq_gt_step, step_eq_gt_step, step_eq_gt_step, eq_gt12, ← C.eq_gt_eq10 fun j => (y ⊞₂ z).step _]
    refine C.le249 fun j => C.le174 j ((h j _ _).trans (C.le174 j ?_))
    rw [show a + b + (c + c') j = a + c j + (b + c' j) by rw [Pi.add_apply]; ring]
    exact RFiltration.step_le_step_add y z _ _
  · simp only [average_eq_average_sub, RFiltration.average_eq_average_add_average, heightFn, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

theorem zero_eq_add (c c' : Fin C.n → ℝ) (y : M.F) : C.fn210 c 0 ⊞₂ C.fn210 c' y = C.fn210 (c + c') y := by
  rw [C.eq508 c c', zero_eq10]
  intro j a b
  rw [RFiltration.zero_rFiltration_step_zero]
  split_ifs
  · rw [top_inf_eq]; exact inf_le_right
  · rw [bot_inf_eq]; exact inf_le_left

theorem dist_le_dist5 (c : Fin C.n → ℝ) (y y' : M.F) : dist (C.fn210 c y) (C.fn210 c y') ≤ dist y y' := by
  have e : ∀ y, C.fn210 c y = C.fn210 c 0 ⊞₂ C.fn239 y := fun y => by rw [← zero8, zero_eq_add, add_zero]
  rw [e y, e y']
  exact (dist_dist2 _ _ _ _).trans (by simpa using C.dist_le_dist4 y y')

theorem eq_zero93 {c : Fin C.n → ℝ} {z : M.F} (h : ∀ j a, a ≤ c j → C.c j.castSucc ≤ z.step a)
    (h' : ∀ j a, c j < a → z.step a ≤ C.c j.succ) : C.fn210 c z = 0 := by
  ext1
  funext a
  rw [step_eq_gt_step, RFiltration.zero_rFiltration_step_zero]
  split_ifs with ha
  · exact C.eq_top10 fun j => (pow_unit_eq2 _).trans_le (h j _ (by linarith))
  · exact C.eq_bot7 fun j => (h' j _ (by linarith [not_le.1 ha])).trans_eq (pow_unit_eq2 _).symm

end FinAddOne

theorem eq_top_or_eq_bot_or_exists (V : M.F) {η : ℝ} (hη : 0 < η) : ∃ (C : M.FinAddOne) (c : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ nrm (C.fn210 c V) ≤ η := by
  obtain ⟨n, hn⟩ := ((RFiltration.tendsto_eq_gt_dist_aux_atTop_zero V).eventually_lt_const (half_pos hη)).exists
  have hm : 0 < √(CoreLib.totalOf (M.Sub Unit)) + 1 := by positivity
  set δ := η / 2 / (√(CoreLib.totalOf (M.Sub Unit)) + 1) with h6
  have hδ : 0 < δ := by positivity
  set Z := (V.aux11 n).aux26 δ 0 hδ with eqGt5
  have imp2 : dist V Z ≤ η := by
    have h₁ := dist_triangle V (V.aux11 n) Z
    have h₂ := RFiltration.dist_aux_le_mul_sqrt_totalOf (θ := 0) hδ (V.aux11 n)
    have h₃ : δ * √(CoreLib.totalOf (M.Sub Unit)) ≤ η / 2 := by
      rw [h6, div_mul_eq_mul_div, div_le_iff₀ hm]
      exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
    linarith
  have step : ∀ a, Z.step a = (V.aux11 n).step (δ * ⌈a / δ⌉) := fun a => by simp [eqGt5]
  have fn167 : ∀ k : ℤ, Z.step (δ * k) = (V.aux11 n).step (δ * k) := fun k => by
    rw [step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  obtain ⟨r, hr⟩ := exists_nat_ge ((n : ℝ) / δ)
  rw [div_le_iff₀ hδ] at hr
  let C : M.FinAddOne :=
    { n := 2 * r + 1
      c j := Z.step (δ * ((j : ℤ) - r : ℤ))
      anti i j h := Z.anti (by have : (i : ℕ) ≤ j := h; gcongr)
      first := by
        rw [fn167]
        exact (RFiltration.aux323 V n).low _ (by simp; linarith)
      last := by
        rw [fn167]
        exact (RFiltration.aux323 V n).high _ (by simp; linarith) }
  refine ⟨C, fun j => δ * ((j : ℤ) - r : ℤ), fun j => ?_, ?_⟩
  · change Z.step _ = ⊤ ∨ Z.step _ = ⊥ ∨ ∃ a, Z.step _ = V.step a
    rw [fn167, RFiltration.aux_step_eq_le]
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  · rw [nrm, ← C.eq_zero93 (z := Z) (fun j a ha => Z.anti ha) fun j a ha => ?_]
    · exact (C.dist_le_dist5 _ _ _).trans imp2
    · change Z.step a ≤ Z.step (δ * (((j : ℕ) + 1 : ℕ) - r : ℤ))
      rw [fn167, step]
      refine (V.aux11 n).anti (mul_le_mul_of_nonneg_left (Int.cast_le.2 ?_) hδ.le)
      have : ((j : ℤ) - r : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by rwa [lt_div_iff₀' hδ])
      push_cast
      omega

end FinSystem
end CoreLib
