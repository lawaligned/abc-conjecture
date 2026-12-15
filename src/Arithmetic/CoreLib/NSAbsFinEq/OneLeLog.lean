module

public import Arithmetic.CoreLib.NSAbsFinEq.ISupMapEqGtEqGtInl

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq.NSAux24
open UltrafilterFilterLeAtTopImp NSPred7

variable {R : UltrafilterFilterLeAtTopImp} {σ κ τ : Type} [Fintype σ] [Fintype κ] [Fintype τ]

theorem tendsto_eq_gt_log_div_filter_zero : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_filter_atTop

theorem one_le_log2 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Real.log (R.J i) :=
  (Real.tendsto_log_atTop.comp tendsto_filter_atTop).eventually_ge_atTop 1

theorem le_exp3 {z : ℕ → ℝ} (hz : R.FilterLeAnd z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i ≤ Real.exp (z i) := by
  filter_upwards [hz.1, one_le_log2, zero_lt7] with i h₁ h₂ tendstoAtTop
  rw [← Real.log_le_iff_le_exp tendstoAtTop]
  rw [logPowAbbrev] at h₁
  nlinarith

theorem eqFilter_eq_gt_eq_gt {x y : ℕ → ℝ} {a c : ℕ → ℕ} (hx : R.FilterLeAnd x) (h : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ c i ∧ R.J i * c i ≤ Real.exp (y i) ∧ R.J i * (a i * Real.exp (y i)) ≤ c i * Real.exp (x i)) :
    R.EqFilterEq fun i => 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) + 2 * c i / Real.exp (y i) +
      2 * c i / Real.exp (x i + Real.log (c i)) := by
  refine EqFilterEq.add (EqFilterEq.add ?_ (eqFilter_eq_gt_mul (h.mono fun _ h => h.2.1))) (eqFilter_eq_gt_mul ?_)
  · refine eq170 (eqFilter_eq_gt_div 4) (fun i => by positivity) ?_
    filter_upwards [h, le_exp3 hx, zero_lt7] with i h hx tendstoAtTop
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    have h₁ : R.J i * (a i * Real.exp (y i) / c i) ≤ Real.exp (x i) := by
      rw [← mul_div_assoc, div_le_iff₀' hc]
      exact h.2.2
    rw [div_le_div_iff₀ (Real.exp_pos _) tendstoAtTop]
    linarith
  · filter_upwards [h, le_exp3 hx] with i h hx
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    rw [Real.exp_add, Real.exp_log hc]
    gcongr

theorem map_eq_gt_eq_prod (μ : σ → Measure ℤ) [∀ α, IsProbabilityMeasure (μ α)] {α γ : σ} (h6 : α ≠ γ) :
    (Measure.pi μ).map (fun v => (v α, v γ)) = (μ α).prod (μ γ) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun h6
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply α).aemeasurable
    (measurable_pi_apply γ).aemeasurable).1 h, (measurePreserving_eval μ α).map_eq, (measurePreserving_eval μ γ).map_eq]

theorem pred_smul_add_smul {Z : σ → impOmegaImp} {z : σ → ℕ → ℝ} (h : R.LocAndFilterLe Z z) {α γ : σ} (h6 : α ≠ γ) {a c : ℕ → ℕ}
    (hac : ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (a i) (c i))
    (hc : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ c i ∧ R.J i * c i ≤ Real.exp (z γ i) ∧
      R.J i * (a i * Real.exp (z γ i)) ≤ c i * Real.exp (z α i))
    (hs : R.FilterLeAnd fun i => z α i + Real.log (c i)) :
    R.Pred45 (fn274 c • Z α + fn274 a • Z γ) fun i => z α i + Real.log (c i) := by
  refine pred30 (fun i => ((h.1 α i).paired (h.1 γ i)).comp fun v => c i * v.1 + a i * v.2) hs ?_
  refine ((h.eqFilter_eq_gt_iSup_map_eq_gt fun i v => (c i : ℤ) * v α + a i * v γ).add (eqFilter_eq_gt_eq_gt (h.2.1 α) hc)).mono'
    (Eventually.of_forall fun _ => zero_le_iSup3 _ _) ?_
  filter_upwards [hac, hc] with i hac hc
  refine (iSup_le_iSup_add _ _ _).trans (add_le_add le_rfl ?_)
  have := iSup_prod_map_eq_gt_mul_one (z α i) (z γ i) hc.1 hac
  rwa [← map_eq_gt_eq_prod (fun α => fn34 (z α i)) h6, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    at this

theorem eqFilter_eq_gt_iSup2 {z : ℕ → ℝ} {t : ℝ} (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) {Q : ℕ → ℕ}
    (h1 : ∀ i, 1 ≤ Q i) (hE : R.Exists2 (fn274 Q)) (hQ : Q = 1 ∨ R.fn65 (fun i => Real.log (Q i)) < t) :
    R.EqFilterEq fun i => iSupSetAbs ((fn34 (z i)).map fun x => x % (Q i : ℤ)) (uniformOnIcoZero (Q i)) := by
  rcases hQ with hQ | hQ
  · simp only [hQ, Pi.one_apply, Nat.cast_one, map_eq_gt_mod, iSup_eq_zero2]
    exact eqFilter_eq_gt_zero
  refine (eqFilter_eq_gt_mul ?_).mono (fun _ => zero_le_iSup3 _ _) fun i => iSup_map_eq_gt_mod_uniformOn_le _ (h1 i)
  have h₁ := tendsto_eq_gt_log_div_filter_zero.add hE.tendsto_eq_gt_log_eq.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz hQ, zero_lt7] with i hi tendstoAtTop
  have h8 : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right tendstoAtTop, ← Real.log_mul tendstoAtTop.ne' h8.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos tendstoAtTop h8)).1 hi).le

theorem impOne_elim_eq_gt {X Y : κ → impOmegaImp} {W : τ → impOmegaImp} {x y : ℕ → ℝ} {w : τ → ℕ → ℝ} {u : ℕ → ℕ}
    (h : R.LocAndFilterLe (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w)))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (y i) ∧
      R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i)) {t t' : ℝ}
    (ht : Tendsto (fun i => (x i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (ht' : Tendsto (fun i => (y i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t')) :
    R.ImpOneLe (Sum.elim (fun k => fn274 u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => t) (Sum.elim (fun _ => t') fun β => R.fn65 (w β))) := by
  intro Q h1 hE hQ
  have h8 : ∀ s i, (1 : ℤ) ≤ Q s i := fun s i => by exact_mod_cast h1 s i
  let φ : ℕ → κ → ℤ × ℤ → ℤ × ℤ := fun i k v => ((u i * v.1 + v.2) % Q (.inl k) i, v.1 % Q (.inr (.inl k)) i)
  let ψ : ℕ → τ → ℤ → ℤ := fun i β v => v % Q (.inr (.inr β)) i
  have h9 : ∀ k, R.EqFilterEq fun i => iSupSetAbs (((fn34 (x i)).prod (fn34 (y i))).map (φ i k))
      ((uniformOnIcoZero (Q (.inl k) i)).prod (uniformOnIcoZero (Q (.inr (.inl k)) i))) := fun k => by
    have hx : R.FilterLeAnd x := h.2.1 (.inl k)
    refine ((eqFilter_eq_gt_eq_gt (a := fun _ => 1) hx hu).add ((eqFilter_eq_gt_iSup2 ht (h1 (.inl k)) (hE _) (hQ _)).add
      (eqFilter_eq_gt_iSup2 ht' (h1 (.inr (.inl k))) (hE _) (hQ _)))).mono' (Eventually.of_forall fun _ => zero_le_iSup3 _ _) ?_
    filter_upwards [hu] with i hu using iSup_prod_map_eq3 _ _ hu.1 (h8 _ _) (h8 _ _)
  have hW : ∀ β, R.EqFilterEq fun i => iSupSetAbs ((fn34 (w β i)).map (ψ i β)) (uniformOnIcoZero (Q (.inr (.inr β)) i)) := fun β =>
    have hw : R.FilterLeAnd (w β) := h.2.1 (.inr (.inr β))
    eqFilter_eq_gt_iSup2 hw.tendsto6 (h1 _) (hE _) (hQ (.inr (.inr β)))
  have x2 := h.eqFilter_eq_gt_iSup_map_eq_gt fun i v =>
    fn43 (fun k => φ i k (v (.inl k), v (.inr (.inl k))), fun β => ψ i β (v (.inr (.inr β))))
  refine (x2.add ((EqFilterEq.aux16 h9).add (EqFilterEq.aux16 hW))).mono (fun _ => zero_le_iSup3 _ _) fun i => ?_
  have := fun s => isProbabilityMeasure_uniformOn2 (h8 s i)
  have h10 := iSup_map_eq_gt_eq_gt_inl (fun s => fn34 (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) s i))
    (fun s => uniformOnIcoZero (Q s i)) (φ i) (ψ i)
  simp only [Sum.elim_inl, Sum.elim_inr] at h10
  refine (iSup_le_iSup_add _ _ _).trans (add_le_add (le_of_eq ?_) h10)
  refine congrArg (fun F => iSupSetAbs (eqGt12.map F) _) (funext fun ω => funext fun s => ?_)
  rcases s with k | k | β <;> rfl

end CoreLib.NSAbsFinEq.NSAux24
