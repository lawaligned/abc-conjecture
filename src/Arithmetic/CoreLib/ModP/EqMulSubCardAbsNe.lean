module

public import Arithmetic.CoreLib.ModP.SingleZeroAdd
public import Arithmetic.CoreLib.ModP.MulSubToNNReal

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSLineZeroEq
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {D : ImpGeZeroImpOmega W} {η l : ℝ} {G : OmegaImpZMod W j}

abbrev addOne2 (G : OmegaImpZMod W j) (G' : OmegaImpZMod W (j + 1)) (α : ℝ≥0) : OmegaImpZMod W (j + 1) := fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E

omit [Fact p.Prime] in
private theorem eq_zero_or_mul (h : Struct39 p η l) {α : ℝ≥0} (hα : α ≤ 1) {k : ℕ} (hk : 2 * Real.exp (logRatio η) ≤ k * α)
    {γ : ℝ → ℝ≥0} (e : ∀ μ, (γ μ : ℝ) = lo η l * α * windowInd η l μ) (μ : ℝ) :
    (γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) ∧
      (mulSubToNNReal k γ μ : ℝ) = (k * α * lo η l - μ) * windowInd η l μ ∧ (absNeZero γ μ : ℝ) = μ * windowInd η l μ := by
  have h6 := zero_lt12 h
  by_cases hw : μ ∈ window η l
  · have e₁ : (γ μ : ℝ) = lo η l * α := by simpa [windowInd_eq_one hw] using e μ
    have two : 2 * μ ≤ k * (γ μ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk h6.le
      have := hw.2.trans_eq (upperEnd_eq_mul_exp h)
      rw [e₁]
      linarith
    obtain ⟨a, b⟩ := mulSub_eq_mul_sub (h6.trans hw.1) two
    refine ⟨.inr ⟨two, e₁ ▸ (mul_le_of_le_one_right h6.le hα).trans hw.1.le⟩, ?_, ?_⟩
    · rw [a, e₁, windowInd_eq_one hw, NNReal.coe_one]
      ring
    · rw [b, windowInd_eq_one hw, NNReal.coe_one,    mul_one]
  · have e₀ : γ μ = 0 := by simpa [windowInd_eq_zero hw] using e μ
    simp [e₀, mulSub_eq_zero_and (k     := k) e₀, windowInd_eq_zero hw]

private theorem aux446 (h : Struct39 p η l) {k : ℝ} (hk : 0 < k) (μ : ℝ) :
    |(μ / (k * lo η l) - k⁻¹) * windowInd η l μ| ≤ η / k * windowInd η l μ := by
  by_cases hw : μ ∈ window η l
  · have h6 := zero_lt12 h
    have up : μ ≤ lo η l * (1 + η) := (hw.2.trans_eq (upperEnd_eq_mul_exp h)).le.trans (by gcongr; exact h.logRatio_le.2.2)
    have e : μ / (k * lo η l) - k⁻¹ = (μ - lo η l) / lo η l / k := by field_simp
    rw [windowInd_eq_one hw, NNReal.coe_one, mul_one, mul_one, e,
      abs_of_nonneg (div_nonneg (div_nonneg (sub_nonneg.2 hw.1.le) h6.le) hk.le)]
    gcongr
    rw [div_le_iff₀ h6]
    linarith
  · simp [windowInd_eq_zero hw]

private def absMulLe (η l : ℝ) (k : ℕ) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (fn235 η l μ : ℝ)}.indicator (fn235 η l)
private theorem admissibleWt_absMul (k : ℕ) : AdmissibleWt p (absMulLe η l k) := (admissibleWt3 η l).indicator2 (measurableSet_le
  (measurable_id.const_mul 2) ((measurable_coe_nnreal_real.comp (admissibleWt3 (p := p) η l).1).const_mul _))
private theorem absMul_eq_zero_or (h : Struct39 p η l) (k : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (absMulLe η l k μ = 0 ∨ 2 * μ ≤ k * (absMulLe η l k μ : ℝ) ∧ (absMulLe η l k μ : ℝ) ≤ μ) ∧
      |(k * fn235 η l μ : ℝ) - k * absMulLe η l k μ| ≤ 2 * upperEnd η l * windowInd η l μ ∧
      |(mulSubToNNReal k (absMulLe η l k) μ : ℝ) - k * absMulLe η l k μ| ≤ upperEnd η l * windowInd η l μ ∧
      |(absNeZero (absMulLe η l k) μ : ℝ) - 0| ≤ upperEnd η l * windowInd η l μ := by
  have h10 : 0 < μ := zero_lt_one.trans_le hμ.1
  have h8 : 0 ≤ upperEnd η l := mul_nonneg (by linarith [h.field51]) (by linarith [h.zeroLt6])
  obtain ⟨small, supp⟩ := h.le201 μ
  by_cases le24 : 2 * μ ≤ k * (fn235 η l μ : ℝ)
  · have e : absMulLe η l k μ = fn235 η l μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (fn235 η l μ : ℝ)}) le24 _
    have hw : μ ∈ window η l := supp.1 (pos_of_ne_zero fun e₀ => by rw [e₀] at le24; simp at le24; linarith)
    obtain ⟨a, b⟩ := mulSub_eq_mul_sub (γ := absMulLe η l k) h10 (e ▸ le24)
    have low : η * l / 2 ≤ lo η l := by rw [lo]; nlinarith [h.field51, h.zeroLt6, h.ltOneDiv]
    rw [a, b, e, windowInd_eq_one hw]
    refine ⟨.inr ⟨le24, small.trans (low.trans hw.1.le)⟩, by simpa using h8, ?_, ?_⟩ <;>
      simpa [abs_of_pos h10] using hw.2.le
  · have e : absMulLe η l k μ = 0 := Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (fn235 η l μ : ℝ)}) le24 _
    obtain ⟨a, b⟩ := mulSub_eq_zero_and (k := k) e
    rw [a, b, e]
    refine ⟨.inl rfl, ?_, by simpa using mul_nonneg h8 (NNReal.coe_nonneg _),
      by simpa using mul_nonneg h8 (NNReal.coe_nonneg _)⟩
    rw [NNReal.coe_zero, mul_zero, sub_zero, abs_of_nonneg (by positivity)]
    by_cases hw : μ ∈ window η l
    · rw [windowInd_eq_one hw, NNReal.coe_one]
      linarith [hw.2, not_le.1 le24]
    · simp [windowInd_eq_zero hw, nonpos_iff_eq_zero.1 (not_lt.1 (mt supp.1 hw))]

variable [W.IsDense] {O : FinSystemVecNe D η l G} (h : Struct39 p η l) (hG : And3 D η l j G)
include h hG
theorem lift_one_smul_windowInd_addOne {G' : OmegaImpZMod W (j + 1)} (hG' : O.Lift 1 (windowInd η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • windowInd η l) (addOne2 G G' α) := by
  simpa [tsub_add_cancel_of_le hα] using ((O.lift_one_zero_add h hG).smul h hG (1 - α)).box h hG (hG'.smul h hG α)

omit [W.IsDense] h hG in
private theorem eq_mulSub_card_absNe {γ : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ) (g : fn85 p j) (C : Finset (OnePoint (ZMod p)))
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ C.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) (s) :
    fn126 O γ g C s = O.Z.F (mulSubToNNReal C.card γ) (fn300 g s) ⊞₂ O.Z.F (absNeZero γ) (fn300 g (zeroEqGt s)) :=
  O.Z.eqGt_eq_gt_absInfty (absEq_absEq g) hγ C e (ne_zeroEq s)

theorem ge_zero {G' : OmegaImpZMod W (j + 1)} (hG' : O.Lift 1 (windowInd η l) G') {α : ℝ≥0} (hα : α ≤ 1) (g : fn85 p j)
    (C : Finset (OnePoint (ZMod p))) (hk : 2 * Real.exp (logRatio η) ≤ C.card * α) (s) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fn220 (fun E => c • addOne2 G G' α E) (fun E => c • G.up (j + 1) E) g
    nrm (eqGtEq5 p C x s) ^ 2 = C.card ^ 2 * nrm (x s) ^ 2 - 2 * C.card * α * lo η l * (upperEnd η l - lo η l) +
      (upperEnd η l ^ 2 - lo η l ^ 2) ∧
    dist (eqGtEq5 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = upperEnd η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • eqGtEq5 p C x s) (fn220 (addOne2 G G' (α - (C.card : ℝ≥0)⁻¹)) (addOne2 G G' (C.card : ℝ≥0)⁻¹) g s) ≤
      η * √(2 * logRatio η) / C.card := by
  intro c x
  have h6 := zero_lt12 h
  have hc : (c : ℝ) = lo η l := Real.coe_toNNReal _ h6.le
  have hq : O.Lift c (c • α • windowInd η l) fun E => c • addOne2 G G' α E := by
    simpa using (lift_one_smul_windowInd_addOne h hG hG' hα).smul h hG c
  set γ := c • α • windowInd η l
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * α * windowInd η l μ := fun μ => by simp [γ, hc, mul_assoc]
  have field44 := eq_zero_or_mul h hα hk eγ
  have aux46 := eq_mulSub_card_absNe (O := O) hq.field44 g C (fun μ _ => (field44 μ).1) s
  have law := O.lawOn h hG
  have d₀ := ne_zero44 g s
  have d₁ := ne_zero44 g (zeroEqGt s)
  have ind := linearIndependent_zMod_absInfty_zeroEq (absEq_absEq g) s
  have on := admissibleWt_mulSub hq.field44 C.card
  have off := admissibleWt_absNe hq.field44
  have x2 := nrm_pow_eq_pow_mul_logRatio_add O.Z law h d₁ off 0 1 fun μ _ => by rw [(field44 μ).2.2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [nrm_eq3 h hG hq, nrm_eq_add_pow h hG hq, aux46, nrm_pow_eq_nrm_pow_add_nrm, O.Z.inner__eq_zero13 on off ind, x2,
      nrm_pow_eq_pow_mul_logRatio_add O.Z law h d₀ on (C.card * α * lo η l) (-1) fun μ _ => by rw [(field44 μ).2.1]; ring,
      nrm_pow_eq_pow_mul_logRatio_add O.Z law h d₀ hq.field44 (lo η l * α) 0 fun μ _ => by rw [eγ]; ring]
    ring
  · rw [dist_eqGt_eq_gt_smul_add_one h hG hq, aux46, ← zero_eq (O.Z.F (_ • γ) _), ← zero_eq_zero O.Z d₁,
      dist_pow_eq_dist O.Z ind on off (hq.field44.smul _) admissibleWt_zero, zero_eq_zero O.Z d₁, ← nrm, x2,
      dist_pow_eq_pow O.Z law h d₀ on (hq.field44.smul _) 0 (-1) fun μ _ => by simp [(field44 μ).2.1, eγ]; ring]
    ring
  have h10 : (2 : ℝ) ≤ C.card * α := le_trans (by linarith [Real.add_one_le_exp (logRatio η), h.logRatio_le.1, h.zeroLt6]) hk
  have h11 : (2 : ℝ) ≤ C.card := h10.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hα)
  have h9 : (0 : ℝ) < C.card := by linarith
  have inv : (C.card : ℝ≥0)⁻¹ ≤ α := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast, inv_le_iff_one_le_mul₀' h9]
    linarith
  have h14 : (C.card : ℝ≥0) * c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mul, hc]
    exact (mul_pos h9 h6).ne'
  have l₀ := lift_one_smul_windowInd_addOne h hG hG' (tsub_le_self.trans hα : α - (C.card : ℝ≥0)⁻¹ ≤ 1)
  have l₁ := lift_one_smul_windowInd_addOne h hG hG' (inv.trans hα)
  obtain ⟨mem, eq53⟩ := eqGt_eq_gt_smul_add_one_mem h hG hq g C s
  obtain ⟨mem', x3⟩ := atTop_singleZero_and_eq h hG l₀ l₁ g s
  have T := one_one2 O h hG g
  rw [← (dist_unit_eq_dist3 h hG O.T ((zeroZero_closureAbs_and_isClosed h hG g).1.smul _ _ mem) (AtTopAndInner_.mem_closureAbs2 mem')).1, O.T.smul_eq_smul30, ← FinSystemVecNe.eq53, ← FinSystemVecNe.eq53,
    eq53, x3, smul_eq_smul _ (fn126 O γ g C s), smul_smul, inv_mul_cancel₀ h14, aux46, smul_eq_smul, ← O.Z.zModNeZeroImpSmul on _ d₀,
    ← O.Z.zModNeZeroImpSmul off _ d₁,
    T.dist_dist2 (T.structAnd_n₀'_n₁' (pred74 O h hG g (on.smul _) d₀) (pred74 O h hG g (off.smul _) d₁))
      (T.structAnd_n₀'_n₁' (pred74 O h hG g l₀.field44 d₀) (pred74 O h hG g l₁.field44 d₁))]
  have zeroLt6 : 0 ≤ η / C.card := div_nonneg h.zeroLt6.le h9.le
  have b₀ := dist_le_sqrt O.Z law h d₀ (on.smul ((C.card : ℝ≥0) * c)⁻¹) l₀.field44 zeroLt6 fun μ _ => by
    refine (aux446 h h9 μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub inv, NNReal.coe_natCast,
      hc, (field44 μ).2.1]
    field_simp
    ring
  have b₁ := dist_le_sqrt O.Z law h d₁ (off.smul ((C.card : ℝ≥0) * c)⁻¹) l₁.field44 zeroLt6 fun μ _ => by
    refine (aux446 h h9 μ).trans_eq' (congrArg _ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hc, (field44 μ).2.2]
    ring
  have field7 : 0 ≤ logRatio η := by linarith [h.logRatio_le.1, h.zeroLt6]
  refine (sq_le_sq₀ dist_nonneg (div_nonneg (mul_nonneg h.zeroLt6.le (Real.sqrt_nonneg _)) h9.le)).1 ?_
  rw [dist_pow_eq_dist O.Z ind (on.smul _) (off.smul _) l₀.field44 l₁.field44]
  refine (add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2) (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt field7, Real.sq_sqrt (by linarith)]
  ring

theorem aux297 {q : OmegaImpZMod W (j + 1)} (hq : O.Lift (upperEndToNNRealDef η l) (fn235 η l) q) (g : fn85 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    let Φ := fn220 q (fun E => upperEndToNNRealDef η l • G.up (j + 1) E) g
    dist (eqGtEq5 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(logRatio η) := by
  intro Φ
  have law := O.lawOn h hG
  have ψ' := admissibleWt_absMul (p := p) (η := η) (l := l) C.card
  have h8 : 0 ≤ upperEnd η l := mul_nonneg (by linarith [h.field51]) (by linarith [h.zeroLt6])
  have pass : ∀ v, dist (O.Z.F ((C.card : ℝ≥0) • fn235 η l) (fn300 g v))
      (O.Z.F ((C.card : ℝ≥0) • absMulLe η l C.card) (fn300 g v)) ≤ 2 * upperEnd η l * √(logRatio η) := fun v => dist_le_sqrt O.Z law h (ne_zero44 g v) (hq.field44.smul _) (ψ'.smul _)
    (by linarith) fun μ hμ => by simpa using (absMul_eq_zero_or h C.card hμ).2.1
  have h10 : dist (fn126 O (fn235 η l) g C s) (fn126 O (absMulLe η l C.card) g C s) ≤ 2 * upperEnd η l * √(logRatio η) := by
    rcases C.eq_empty_or_nonempty with rfl | ne
    · exact (dist_eqGt_le_sum_mem_dist _ s).trans (by rw [Finset.sum_empty]; positivity)
    have h9 : (0 : ℝ) < C.card := by exact_mod_cast ne.card_pos
    refine (dist_eqGt_le_sum_mem_dist C s).trans ((Finset.sum_le_card_nsmul _ _ (2 * upperEnd η l * √(logRatio η) / C.card) fun v _ => ?_).trans_eq ?_)
    · have := pass v
      rw [O.Z.zModNeZeroImpSmul hq.field44 _ (ne_zero44 g v), O.Z.zModNeZeroImpSmul ψ' _ (ne_zero44 g v), MetricCone.dist_smul_eq_mul_dist] at this
      rwa [le_div_iff₀' h9]
    · rw [nsmul_eq_mul, mul_div_cancel₀ _ h9.ne']
  have han : dist (fn126 O (absMulLe η l C.card) g C s) (O.Z.F ((C.card : ℝ≥0) • absMulLe η l C.card) (fn300 g s)) ≤
      upperEnd η l * √(logRatio η) + upperEnd η l * √(logRatio η) := by
    rw [eq_mulSub_card_absNe ψ' g C fun μ hμ => (absMul_eq_zero_or h C.card hμ).1, ← zero_eq (O.Z.F (_ • _) _),
      ← zero_eq_zero O.Z (ne_zero44 g (zeroEqGt s))]
    exact (dist_dist2 _ _ _ _).trans (add_le_add
      (dist_le_sqrt O.Z law h (ne_zero44 g s) (admissibleWt_mulSub ψ' _) (ψ'.smul _) h8 fun μ hμ => by
        simpa using (absMul_eq_zero_or h C.card hμ).2.2.1)
      (dist_le_sqrt O.Z law h (ne_zero44 g _) (admissibleWt_absNe ψ') admissibleWt_zero h8 fun μ hμ =>
        (absMul_eq_zero_or h C.card hμ).2.2.2))
  have absEqZeroAdd : 6 * upperEnd η l ≤ 7 * l := by rw [upperEnd]; nlinarith [h.field51, h.ltOneDiv]
  rw [dist_eqGt_eq_gt_smul_add_one h hG hq]
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h10 han ((dist_comm _ _).trans_le (pass s))).trans ?_)
  linarith [mul_le_mul_of_nonneg_right absEqZeroAdd (Real.sqrt_nonneg (logRatio η))]

end CoreLib.ModP.NSLineZeroEq
