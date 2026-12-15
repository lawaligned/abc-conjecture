module

public import Arithmetic.CoreLib.NSAbsFinEq.InnerEqSumFin

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace CoreLib.NSAbsFinEq.NSLocExpFilter
open UltrafilterFilterLeAtTopImp

variable {R : UltrafilterFilterLeAtTopImp} {τ : Type} [Fintype τ]

theorem pred_smul {Y : impOmegaImp} {N N' : ℕ → ℝ} (h : R.Pred2 Y N) {u : impTheoremOmega}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.Pred2 (u • Y) N' := by
  refine EqFilterEq.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hu.mono fun i hi => ?_)
  refine measureReal_mono fun ω hω => ?_
  by_contra hle
  have hY : |(Y i ω : ℝ)| ≤ N i := not_lt.1 hle
  have hlt : N' i < |((u i * Y i ω : ℤ) : ℝ)| := hω
  rw [Int.cast_mul, abs_mul] at hlt
  exact absurd ((mul_le_mul_of_nonneg_left hY (abs_nonneg _)).trans hi) (not_le.2 hlt)

theorem eqFilter_eq_gt_eq_gt {Z : impOmegaImp} {V : τ → impOmegaImp} (l : ∀ i, Loc (Z i)) (l' : ∀ β i, Loc (V β i)) (h : R.EqFilterEqGt Z V)
    (β : τ) : R.EqFilterEq fun i => iSupSetAbs (eqGt12.map fun ω => (Z i ω, V β i ω)) ((eqGt12.map (Z i)).prod (eqGt12.map (V β i))) := by
  refine EqFilterEq.mono h (fun _ => zero_le_iSup3 _ _) fun i => ?_
  have := iSup_map_le_iSup (eqGt12.map fun ω => (Z i ω, fun α => V α i ω)) ((eqGt12.map (Z i)).prod (eqGt12.map fun ω α => V α i ω))
    (Prod.map id fun x => x β)
  rwa [Measure.map_map Measurable.of_discrete ((measurable2 (l i)).prodMk (measurable_eq_gt2 (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_eq_gt2 (l' · i))] at this

theorem pred_add_smul_and {Z : impOmegaImp} {z} {V : τ → impOmegaImp} (h : R.Pred45 Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.EqFilterEqGt Z V) (u : impTheoremOmega) (β : τ) (hb : R.Pred2 (u • V β) fun i => Real.exp (z i) / R.J i) :
    R.Pred45 (Z + u • V β) z ∧ R.EqFilterEqGt (Z + u • V β) V :=
  pred_eq_gt_add_eq_gt_and h l hi (fun i x => u i * x β) ⟨1, by simp only [one_mul]; exact hb⟩

theorem pred72 {Z Z' : impOmegaImp} {z} (h : R.Pred45 Z z) (l : ∀ i, Loc (Z' i)) (e : R.EqFilterEqGtRealAbs Z Z') :
    R.Pred45 Z' z :=
  LocAndFilterLe.aux445 h (fun _ => l) (eqGt37 h.1 (fun _ => l) fun _ => e)

theorem eqFilter_add (V : impOmegaImp) {Z Z' : impOmegaImp} (e : R.EqFilterEqGtRealAbs Z Z') : R.EqFilterEqGtRealAbs (V + Z) (V + Z') :=
  EqFilterEq.mono e (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (V i ω + ·) hc)

theorem locAnd5 {X Y : impOmegaImp} {x y} (h : R.LocAndFilterLe ![X, Y] ![x, y]) : R.LocAndFilterLe ![Y, X] ![y, x] := by
  have := h.comp ⟨![1, 0], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

theorem locAnd6 {Z : impOmegaImp} {z} {V : τ → impOmegaImp} (h : R.Pred45 Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.EqFilterEqGt Z V) (β : τ) {v} (fn94 : R.Pred45 (V β) v) : R.LocAndFilterLe ![Z, V β] ![z, v] :=
  NSPred7.locAnd4 h fn94 (hi.comp (h.1 ()) l fun _ _ x => x β)

theorem pow_mul_exp_le_exp {u : impTheoremOmega} (hu : ∀ i, 0 ≤ u i) {z : ℕ → ℕ → ℝ} {r : ℕ}
    (h : ∀ α < r, ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)) :
    ∀ᶠ i in (R.U : Filter ℕ), |((u ^ r) i : ℝ)| * Real.exp (z r i) ≤ Real.exp (z 0 i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    filter_upwards [ih fun α hα => h α (by omega), h r r.lt_succ_self, tendsto_filter_atTop.eventually_ge_atTop 1]
      with i h₁ h₂ tendstoAtTop
    have h0 : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
    have h₃ : u i * Real.exp (z (r + 1) i) ≤ Real.exp (z r i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) tendstoAtTop
    rw [Pi.pow_apply, Int.cast_pow, abs_of_nonneg (by positivity)] at h₁ ⊢
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁

theorem zero_le51 (𝔭 : fn3) (i : ℕ) : 0 ≤ 𝔭.eq6 i := by
  cases 𝔭 <;> simp [fn3.eq6]

noncomputable abbrev eq4 (R : UltrafilterFilterLeAtTopImp) (i : ℕ) : ℝ := Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem one_le16 {i : ℕ} (tendstoAtTop : 1 ≤ R.J i) : (1 : ℝ) ≤ R.P₀ i := (one_le_pow₀ tendstoAtTop).trans (Nat.le_ceil _)

theorem one_le_mul_pow_mul {i : ℕ} (tendstoAtTop : 1 ≤ R.J i) : 1 ≤ 2 * R.J i ^ 2 * R.P₀ i :=
  one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le16 tendstoAtTop)

theorem exp_eq_mul_pow {i : ℕ} (tendstoAtTop : 1 ≤ R.J i) : Real.exp (eq4 R i) = 2 * R.J i ^ 2 * R.P₀ i :=
  Real.exp_log (zero_lt_one.trans_le (one_le_mul_pow_mul tendstoAtTop))

theorem tendsto_eq_gt_div_filter_zero : Tendsto (fun i => eq4 R i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have h6 : Tendsto (fun i => 14 * (Real.log (R.J i) / R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_filter_atTop (R := R))).const_mul 14
  refine squeeze_zero' ?_ ?_ h6
  · filter_upwards [tendsto_filter_atTop.eventually_ge_atTop 1] with i tendstoAtTop
    exact div_nonneg (Real.log_nonneg (one_le_mul_pow_mul tendstoAtTop)) (zero_le_one.trans tendstoAtTop)
  · filter_upwards [tendsto_filter_atTop.eventually_ge_atTop 2] with i tendstoAtTop
    have hJ1 : 1 ≤ R.J i := one_le_two.trans tendstoAtTop
    have hP : (R.P₀ i : ℝ) ≤ 2 * R.J i ^ 10 := by
      have := Nat.ceil_lt_add_one (zero_le_one.trans (one_le_pow₀ (n := 10) hJ1))
      have h1 := one_le_pow₀ (n := 10) hJ1
      rw [P₀]
      linarith
    have hle : 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i ^ 14 :=
      calc 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i * R.J i ^ 2 * (R.J i * R.J i ^ 10) := by
            gcongr
            exact hP.trans (by gcongr)
        _ = R.J i ^ 14 := by ring
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans hJ1)
    refine (Real.log_le_log (zero_lt_one.trans_le (one_le_mul_pow_mul hJ1)) hle).trans_eq ?_
    rw [Real.log_pow]
    norm_num

theorem filterLe_eq_gt_add_mul {z : ℕ → ℝ} (h : R.FilterLeAnd z) (k : ℕ) : R.FilterLeAnd fun i => z i + k * eq4 R i := by
  refine (filterLe_and_eq ?_ h.zero_le_and_lt3.2 ?_).1
  · filter_upwards [h.1, tendsto_filter_atTop.eventually_ge_atTop 1] with i hi tendstoAtTop
    exact hi.trans (le_add_of_nonneg_right (mul_nonneg k.cast_nonneg (Real.log_nonneg (one_le_mul_pow_mul tendstoAtTop))))
  · simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using h.tendsto6.add (tendsto_eq_gt_div_filter_zero.const_mul (k : ℝ))

variable {P : ℕ → ℕ}

theorem fin_isValid2 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.window i) : (fn3.fin P).IsValid R := by
  refine ⟨?_, ⟨11, ?_⟩, fun u hu => by cases hu⟩
  · filter_upwards [hP, tendsto_filter_atTop.eventually_ge_atTop 1] with i hi tendstoAtTop using (R.aux384 hi tendstoAtTop).1.two_le
  · filter_upwards [hP, tendsto_filter_atTop.eventually_ge_atTop 2] with i hi tendstoAtTop
    have h8 : R.J i ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
    calc |((fn274 (fn3.fin P).u i : ℤ) : ℝ)| = P i := by simp [fn3.u]
      _ ≤ 2 * R.J i ^ 10 := (R.aux384 hi (one_le_two.trans     tendstoAtTop)).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by        gcongr; exact tendstoAtTop.trans h8
      _ = Real.exp (11 * R.J i) := by rw [← pow_succ',          ← Real.exp_nat_mul]; norm_num

theorem one_le_pow_and (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.window i) {z : ℕ → ℝ} (hz : R.FilterLeAnd z) (r : ℕ) :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ P i ^ r ∧ R.J i * (P i ^ r : ℕ) ≤ Real.exp (z i) := by
  filter_upwards [hP, hz.1, tendsto_filter_atTop.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_filter_atTop).eventually_ge_atTop ((11 * r + 1 : ℕ) : ℝ)] with i hi hz tendstoAtTop h6
  obtain ⟨hprime, -, h8, -⟩ := R.aux384 hi (one_le_two.trans tendstoAtTop)
  have hpos : 0 < R.J i := two_pos.trans_le tendstoAtTop
  refine ⟨Nat.one_le_pow _ _ hprime.pos, ?_⟩
  calc R.J i * (P i ^ r : ℕ) = R.J i * (P i : ℝ) ^ r := by rw [Nat.cast_pow]
    _ ≤ R.J i * (R.J i * R.J i ^ 10) ^ r := by gcongr; exact h8.trans (by gcongr)
    _ = R.J i ^ (11 * r + 1) := by ring
    _ = Real.exp ((11 * r + 1 : ℕ) * Real.log (R.J i)) := by rw [Real.exp_nat_mul, Real.exp_log hpos]
    _ ≤ Real.exp (Real.log (R.J i) ^ 2) := by
      rw [sq]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h6 (Real.log_nonneg (one_le_two.trans tendstoAtTop)))
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 hz

def fn147 (Q : ℕ → ℕ) (X X₂ : impOmegaImp) : impOmegaImp := fun i ω => (X₂ i ω - X i ω) / Q i

theorem loc15 (Q : ℕ → ℕ) {X X₂ : impOmegaImp} (l : ∀ i, Loc (X i)) (l₂ : ∀ i, Loc (X₂ i)) (i : ℕ) :
    Loc (fn147 Q X X₂ i) :=
  ((l i).paired (l₂ i)).comp fun c => (c.2 - c.1) / (Q i : ℤ)

theorem eqFilter_add_smul {Q : ℕ → ℕ} {X X₂ : impOmegaImp} (h : R.Struct Q X X₂) : R.EqFilterEqGtRealAbs X₂ (X + fn274 Q • fn147 Q X X₂) := by
  refine EqFilterEq.mono h (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω hc => hω ?_
  change X₂ i ω = X i ω + Q i * ((X₂ i ω - X i ω) / Q i)
  rw [Int.mul_ediv_cancel' hc.dvd, add_sub_cancel]

theorem pred36 (Q : ℕ → ℕ) {X X₂ : impOmegaImp} {z} (h : R.Pred45 X z) (h₂ : R.Pred45 X₂ z) {N : ℕ → ℝ}
    (hN : ∀ᶠ i in (R.U : Filter ℕ), 2 * Real.exp (z i) ≤ N i) : R.Pred2 (fn147 Q X X₂) N := by
  refine EqFilterEq.mono' (EqFilterEq.add h.fn45 h₂.fn45) (Eventually.of_forall fun _ => measureReal_nonneg)
    (hN.mono fun i hi => ?_)
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
  have hq : |(fn147 Q X X₂ i ω : ℝ)| ≤ |(X₂ i ω : ℝ) - X i ω| := by
    exact_mod_cast Int.abs_ediv_le_abs (X₂ i ω - X i ω) (Q i)
  have hlt : N i < |(fn147 Q X X₂ i ω : ℝ)| := hω
  linarith [abs_sub (X₂ i ω : ℝ) (X i ω), hc.1, hc.2]

end CoreLib.NSAbsFinEq.NSLocExpFilter
