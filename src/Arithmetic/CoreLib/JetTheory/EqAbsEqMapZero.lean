module

public import Arithmetic.CoreLib.NSAbsFinEq.DistUpdatePowLe
public import Arithmetic.CoreLib.JetTheory.ListTermConstraint
public import Arithmetic.CoreLib.NSAbsFinEq.Lemmas
import Arithmetic.CoreLib.NSAbsFinEq.LocAnd
import Arithmetic.CoreLib.NSAbsFinEq.OneLeLog

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace CoreLib.JetTheory.NSAbsEq
open NSAbsFinEq NSAbsFinEq.UltrafilterFilterLeAtTopImp

section Frames
variable {n : ℕ}

theorem absEq_zero_wittPt_impTheorem (Z : bool n → impOmegaImp) : absEqGt (0 : WittPt impTheoremOmega) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [absEqGt]

def absFalseEqGtMem (s : Finset (Struct4 n)) (y : WittPt impTheoremOmega) (Z : bool n → impOmegaImp) : bool n → impOmegaImp
  | (β, false) => if β ∈ s then Z (β, false) + y β.eq38 • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem absFalse_empty_eq (y : WittPt impTheoremOmega) (Z : bool n → impOmegaImp) : absFalseEqGtMem ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [absFalseEqGtMem]

theorem absFalse_univ_eq_absEq (y : WittPt impTheoremOmega) (Z : bool n → impOmegaImp) : absFalseEqGtMem Finset.univ y Z = absEqGt y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [absFalseEqGtMem, absEqGt]

theorem absFalse_insert_eq_eqGt {s : Finset (Struct4 n)} {β : Struct4 n} (hβ : β ∉ s) (y : WittPt impTheoremOmega) (Z : bool n → impOmegaImp) :
    absFalseEqGtMem (insert β s) y Z = NSPred9.eq_gt (β, false) (β, true) (y β.eq38) (absFalseEqGtMem s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [absFalseEqGtMem, NSPred9.eq_gt, hγ, hβ]
    · simp [absFalseEqGtMem, NSPred9.eq_gt, hγ]
  · simp [absFalseEqGtMem, NSPred9.eq_gt]

theorem absEq {P : (bool n → impOmegaImp) → Prop} {y : WittPt impTheoremOmega} {Z : bool n → impOmegaImp} (base : P Z)
    (step : ∀ V β, P V → P (NSPred9.eq_gt (β, false) (β, true) (y β.eq38) V)) : P (absEqGt y Z) := by
  rw [← absFalse_univ_eq_absEq]
  induction (Finset.univ : Finset (Struct4 n)) using Finset.induction_on with
  | empty => rwa [absFalse_empty_eq]
  | insert β s hβ ih => exact absFalse_insert_eq_eqGt hβ y Z ▸ step _ β ih

def eqAbsEqMap_zero' {A : Type} [CommRing A] (y : WittPt A) : (bool n → A) →+ (bool n → A) where
  toFun := absEqGt y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [absEqGt]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [absEqGt, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem surjective_eqAbs_eq {A : Type} [CommRing A] (y : WittPt A) : Function.Surjective (eqAbsEqMap_zero' (n := n) y) := fun v =>
  ⟨absEqGt (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [eqAbsEqMap_zero', absEqGt]⟩

end Frames

section Weights
variable {n : ℕ}

theorem eq_iff_eq_none {β : Struct4 n} : β.eq38 = 6 ↔ β = none := by
  rcases β with _ | ⟨l, j⟩
  · simp [Struct4.eq38]
  · simpa [Struct4.eq38] using (Fin.castSucc_lt_last l).ne

theorem lt10 (hn : 0 < n) (β : Struct4 n) : β.eq40 < n := by
  rcases β with _ | ⟨l, j⟩
  exacts [hn, j.2]

def fn66 (hn : 0 < n) (β : Struct4 n) : Fin n := ⟨β.eq40, lt10 hn β⟩

def zero4 (s t : Struct4 n → ℝ≥0) (α : bool n) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem eq_eqZero_eq_gt (hn : 0 < n) (s t : Struct4 n → ℝ≥0) : wt s t = eqZeroOneNamespace (fun α => fn66 hn α.1) (zero4 s t) := by
  funext q
  simp [wt, eqZeroOneNamespace, eqZeroDef, fn66, zero4, Fin.ext_iff]

theorem false_eq_eqZero (hn : 0 < n) (s t : Struct4 n → ℝ≥0) (β : Struct4 n) (j : Fin n) :
    wt s t ((β, false), j) = eqZeroDef (fn66 hn β) (s β) j := by
  simp [eq_eqZero_eq_gt hn, eqZeroOneNamespace, zero4]

theorem true_eq_eqZero (hn : 0 < n) (s t : Struct4 n → ℝ≥0) (β : Struct4 n) (j : Fin n) :
    wt s t ((β, true), j) = eqZeroDef (fn66 hn β) (t β) j := by
  simp [eq_eqZero_eq_gt hn, eqZeroOneNamespace, zero4]

theorem add_add2 (s s' t t' : Struct4 n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem smul_eq_smul2 (ξ : ℝ≥0) (s t : Struct4 n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem eq_zero_iff_eq (hn : 0 < n) {s t : Struct4 n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [false_eq_eqZero hn, eqZeroDef] using congrFun h ((β, false), fn66 hn β)
  · simpa [true_eq_eqZero hn, eqZeroDef] using congrFun h ((β, true), fn66 hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

theorem zero_eq_gt_one (hn : 0 < n) {s : Struct4 n → ℝ≥0} (hs : ∀ β, s β = if Struct4.eq38 β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then eqZeroDef (fn66 hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = none <;> simp [false_eq_eqZero hn, hs, eq_iff_eq_none, hβ, eqZeroDef]
  · simp [wt]

end Weights

theorem eq_zero57 {R : UltrafilterFilterLeAtTopImp} (W : ConeActMulAction R) {σ : Type} [Fintype σ] {Z : σ → impOmegaImp} (h : ConeActMulAction.fn2 R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  have sum := W.inner__eq_sum_fin h a a
  rw [e, MetricSpaceZeroMulAction.inner__zero_eq_zero2, eq_comm] at sum
  have κ := W.zeroLt7
  funext ⟨α, j⟩
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 sum α (Finset.mem_univ _)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₁ j (Finset.mem_univ _)
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₂ j (Finset.mem_univ _)
  have h₄ := (mul_eq_zero.1 h₃).resolve_right (by positivity)
  simpa using h₄

variable {R : UltrafilterFilterLeAtTopImp}

theorem tendsto_eq_gt_logPow : Tendsto (fun i => R.logPowAbbrev i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendsto_filter_atTop

theorem tendsto_eq_gt_mul_div_filter (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_filter_atTop.eventually_gt_atTop 0] with i tendstoAtTop
  rw [mul_div_cancel_right₀ _ tendstoAtTop.ne']

theorem filterLe_logPow_and_logPow : R.FilterLeAnd R.logPowAbbrev ∧ R.fn65 R.logPowAbbrev = 0 :=
  filterLe_and_eq (Eventually.of_forall fun _ => le_rfl) two_pos tendsto_eq_gt_logPow

theorem filterLe_eq_gt_mul {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.FilterLeAnd (fun i => t * R.J i) ∧ R.fn65 (fun i => t * R.J i) = t := by
  refine filterLe_and_eq ?_ h2 (tendsto_eq_gt_mul_div_filter t)
  filter_upwards [tendsto_eq_gt_logPow.eventually_le_const h0, tendsto_filter_atTop.eventually_gt_atTop 0] with i hi tendstoAtTop
  rwa [div_le_iff₀ tendstoAtTop] at hi

theorem tendsto_eq_gt_log_max_one_abs {u : impTheoremOmega} (h : R.Exists2 u) : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.fn65 fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  have e : ∀ i, Real.log (max 1 |(u i : ℝ)|) = Real.log ((u i).natAbs : ℕ) := fun i => by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rcases (u i).natAbs.eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [max_eq_right (by exact_mod_cast h0)]
  simp only [e]
  obtain ⟨C, hC⟩ := h
  exact (Exists2.tendsto_eq_gt_log_eq ⟨C, hC.mono fun i hi => by simpa using hi⟩).1

theorem tendsto_eq_gt_log2 (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_filter_atTop

theorem mul_abs_mul_exp {u : impTheoremOmega} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r)) (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.logPowAbbrev i) ≤ Real.exp (t * R.J i) := by
  have lim := (NSAux24.tendsto_eq_gt_log_div_filter_zero.add h).add tendsto_eq_gt_logPow
  rw [zero_add, add_zero] at lim
  filter_upwards [lim.eventually_le_const ht, tendsto_filter_atTop.eventually_gt_atTop 0] with i hi tendstoAtTop
  rw [← add_div, ← add_div, div_le_iff₀ tendstoAtTop] at hi
  refine le_trans ?_ (Real.exp_le_exp.2 hi)
  rw [Real.exp_add, Real.exp_add, Real.exp_log tendstoAtTop, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  gcongr
  exact le_max_right _ _

theorem pred_impTheorem_smul {X : impOmegaImp} (h : R.Pred45 X R.logPowAbbrev) (c : ℤ) : R.Pred11 ((c : impTheoremOmega) • X) := fun ε hε => by
  refine NSPred9.pred_smul h.fn45 _ ?_
  filter_upwards [mul_abs_mul_exp (u := c) (tendsto_eq_gt_log2 c) hε, tendsto_filter_atTop.eventually_ge_atTop 1] with i hi tendstoAtTop
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) tendstoAtTop

theorem eqFilter_eq_gt_iSup {σ : Type} [Fintype σ] {Z : σ → impOmegaImp} {z} (h : R.LocAndFilterLe Z z) {α γ : σ} (h6 : γ ≠ α)
    (u : impTheoremOmega) : R.EqFilterEq fun i => iSupSetAbs (eqGt12.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((eqGt12.map (Z α i)).prod (eqGt12.map ((u • Z γ) i))) :=
  NSLocExpFilter.eqFilter_eq_gt_eq_gt (V := fun _ : Unit => u • Z γ) (h.1 α) (fun _ i => (h.1 γ i).comp (u i * ·))
    ((h.eqFilter_comp α (fun _ : Unit => γ) fun _ => h6).comp (h.1 α) (fun _ => h.1 γ) fun _ i x => u i * x ()) ()

end CoreLib.JetTheory.NSAbsEq
