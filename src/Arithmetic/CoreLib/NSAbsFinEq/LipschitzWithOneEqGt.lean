module

public import Arithmetic.CoreLib.NSAbsFinEq.TendstoEqGtDiv2
import Arithmetic.CoreLib.NSAbsFinEq.IntegralInAux
import Arithmetic.CoreLib.NSAbsFinEq.AbsOneDivLam
import Arithmetic.CoreLib.RFiltration.IffConstSubRFiltration

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal
noncomputable section

namespace CoreLib.NSAbsFinEq.NSEq9
open NSAbsDivLam
variable {R : UltrafilterFilterLeAtTopImp} {S : ImpImp5 R} {x x' : S.eqEq23} {y y' : ℕ → S.A.M.F}

theorem struct_and_le2 (h : S.Struct41 y x) (fin : ∀ i, S.A.RangeStepFinite (y' i)) {ρ : ℕ → ℕ} (fn225 : ∀ i, ProjLine.IntegralIn (y' i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (imp2 : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) {c : ℝ}
    (height : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ c + ε) :
    S.Struct41 y' x ∧ S.ht y' ≤ c := by
  have diff : (fun i => (y i).average - (y' i).average) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (RFiltration.abs_average_sub_average (totalOf_eq_one S.A) _ _).trans (le_abs_self _))
  have mean : (fun i => (y' i).average) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
    simpa using h.1.mean.sub (diff.trans_isLittleO (eq_filter_eq_gt S imp2))
  have bound : (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine .of_bound (c + 1) ?_
    filter_upwards [height 1 one_pos, zero_lt_lam_mul S] with i hi pos
    rwa [Real.norm_of_nonneg (S.d.zero_le2 (fin i)), Real.norm_of_nonneg pos.le, ← div_le_iff₀ pos]
  have adm : S.And2 y' := ⟨fin, ⟨ρ, fn225, hρ⟩, mean, bound⟩
  exact ⟨h.aux474 adm imp2,
    le_of_forall_pos_le_add fun ε hε => le_of_tendsto (ImpImp5.And2.tendsto_eq_gt_div7 adm).1 (height ε hε)⟩

theorem eq198 (h : S.Struct41 y x) (h' : S.Struct41 y x') : x = x' :=
  eq_of_dist_eq_zero (tendsto_nhds_unique (h.tendsto_eq_gt_dist2 h') (by simpa only [dist_self, zero_div] using
    tendsto_const_nhds))

theorem tendsto_eq_gt2 (h : S.Struct41 y x) {n : ℕ → ℕ}
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.Pred23 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    Tendsto (fun i => dist (y i) ((y i).aux11 (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun ε hε => .of_forall fun i => hε.trans_le (by positivity), fun ε hε => ?_⟩
  obtain ⟨a, x', ⟨b, rep, fn225⟩, close, range⟩ := approx (ε / 2) (half_pos hε)
  filter_upwards [fn225, range, (h.tendsto_eq_gt_dist2 rep).eventually_lt_const close] with i hb hn hi
  have tail := RFiltration.dist_aux_le_mul_dist (x := y i) (R := n i) (hb.aux217 hn).aux241
  have := div_le_div_of_nonneg_right tail (Nat.cast_nonneg (S.lam i))
  rw [mul_div_assoc] at this
  linarith

theorem struct_and_le_and_integralIn (h : S.Struct41 y x) {n : ℕ → ℕ}
    (hn : (fun i => (n i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.Pred23 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    ∃ y', S.Struct41 y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, ProjLine.IntegralIn (y' i) (n i) := by
  obtain ⟨ρ, fn225, -⟩ := h.1.range
  have elimEqGtElimEq := fun i => integralIn_aux (fn225 i) (n i)
  have main := struct_and_le2 h (fun i => (h.1.fin i).aux11 (n i)) elimEqGtElimEq hn (tendsto_eq_gt2 h approx) (c := S.ht y)
    fun ε hε => by
      filter_upwards [(ImpImp5.And2.tendsto_eq_gt_div7 h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), zero_lt_lam_mul S]
        with i hi pos
      exact (div_le_div_of_nonneg_right (S.d.aux_le2 (h.1.fin i) _) pos.le).trans hi
  exact ⟨_, main.1, main.2, elimEqGtElimEq⟩

variable (S) in
theorem eq_gt_lam_pow :
    (fun i => ((S.lam i ^ 2 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.atTopLamLe, one_le11 R] with i hi tendstoAtTop
  have square : R.J i ^ (1 / 10 : ℝ) = (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.norm_natCast, square, Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_abs_self _)

theorem struct_and_le_and (hx : x ∈ S.Struct8) (h : S.Struct41 y x) :
    ∃ y', S.Struct41 y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, ProjLine.IntegralIn (y' i) (S.lam i ^ 2) := by
  refine struct_and_le_and_integralIn h (eq_gt_lam_pow S) fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 hx.2 ε hε
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  refine ⟨a, x', ha, close, ((tendstoLamAtTop S).eventually_ge_atTop a).mono fun i hi => Nat.ceil_le.2 ?_⟩
  rw [Nat.cast_pow, sq]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)

theorem struct_and_le (h : S.Struct41 y x) {c : ℝ}
    (approx : ∀ ε > 0, ∃ x' ∈ S.Struct8, ∃ y', S.Struct41 y' x' ∧ dist x x' < ε ∧ S.ht y' < c + ε) :
    ∃ y', S.Struct41 y' x ∧ S.ht y' ≤ c := by
  have step : ∀ k : ℕ, ∃ w : ℕ → S.A.M.F, (∀ i, S.A.RangeStepFinite (w i) ∧ ProjLine.IntegralIn (w i) (S.lam i ^ 2)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (w i) / S.lam i < 1 / ((k : ℝ) + 1) ∧
        S.d.D (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨x', struct2, y', rep, close, low⟩ := approx _ (Nat.one_div_pos_of_nat (n := k))
    obtain ⟨w, h6, le, fn225⟩ := struct_and_le_and struct2 rep
    exact ⟨w, fun i => ⟨h6.1.fin i, fn225 i⟩, ((h.tendsto_eq_gt_dist2 h6).eventually_lt_const close).and
      ((ImpImp5.And2.tendsto_eq_gt_div7 h6.1).1.eventually_lt_const (le.trans_lt low))⟩
  choose w good small using step
  obtain ⟨m, hm, diag⟩ := of_exists8 R.U R.hU _ small
  have h8 : Tendsto (fun i => 1 / ((m i : ℝ) + 1)) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  refine ⟨fun i => w (m i) i, struct_and_le2 h (fun i => (good _ i).1) (fun i => (good _ i).2) (eq_gt_lam_pow S)
    (squeeze_zero' (.of_forall fun i => by positivity) (diag.mono fun i hi => (hi _ le_rfl).1.le) h8)
    fun ε hε => ?_⟩
  filter_upwards [diag, h8.eventually_le_const hε] with i hi small
  linarith [(hi _ le_rfl).2]

variable (S) in
theorem lipschitzWith_one_eqGt2 (a : ℝ≥0) : LipschitzWith 1 (S.eqGtAux a) :=
  (separationQuotientBddExistsNamespace.eq491 _ 1 (S.lipschitzWith_one_aux a) (S.aux484 a)).choose_spec.1

theorem eqGt_eq4 {a : ℝ≥0} (h : S.Struct41 y x)
    (keep : ∀ᶠ i in (R.U : Filter ℕ), (y i).aux11 (a * S.lam i) = y i) : S.eqGtAux a x = x := by
  obtain ⟨y', rep, -, close, -⟩ := h.aux11 a
  refine eq198 rep (h.aux474 rep.1 ?_)
  have bound := h.tendsto_eq_gt_nrm2.2.2.add (tendsto_eq_gt_div_lam_filter_zero S (f := fun _ => 3) (.of_forall fun _ => le_rfl))
  rw [add_zero] at bound
  refine squeeze_zero' (.of_forall fun i => by positivity) (keep.mono fun i hi => ?_) bound
  have := close i
  rw [hi] at this
  rw [← add_div]
  exact div_le_div_of_nonneg_right ((dist_triangle_right _ _ (y i).average2).trans (by linarith)) (Nat.cast_nonneg _)

theorem eqGt_eq8 {a a' : ℝ≥0} (h : x ∈ S.Pred23 a) (ha : a + 1 ≤ a') : S.eqGtAux a' x = x := by
  obtain ⟨y, rep, fn225⟩ := h
  refine eqGt_eq4 rep ?_
  filter_upwards [fn225, one_le_lam S] with i hi h₁
  refine RFiltration.Eq5.aux_eq4 (hi.aux241.mono ?_)
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ha) (Nat.cast_nonneg (S.lam i))
  push_cast at h₃ ⊢
  linarith

end CoreLib.NSAbsFinEq.NSEq9
