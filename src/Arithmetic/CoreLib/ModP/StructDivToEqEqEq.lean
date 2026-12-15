module

public import Arithmetic.CoreLib.ModP.AbsExistsAdmissibleWt
public import Arithmetic.CoreLib.ModP.ZeroEqCardEqEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSStructStructStruct
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} (Fbar p)} (B : FinSystemZeroFbarMassTotalOf p M) (N : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p)) {γ γ' : ℝ → ℝ≥0}

def fn126 (γ : ℝ → ℝ≥0) : M.F := field B (hom (eqEq16 N) γ) fun t => hom (field32 N s t) γ
def divToNNRealTheorem (γ : ℝ → ℝ≥0) (μ : ℝ) : OnePoint (ZMod p) := eq12 N (γ μ / μ.toNNReal) s

theorem struct_divTo_eqEq_eq_gt_field (hγ : AdmissibleWt p γ) (h : ∀ μ, γ μ ≠ 0 → γ μ = γ' μ) :
    Struct11 (divToNNRealTheorem N s γ') (hom (eqEq16 N) γ) fun t => hom (field32 N s t) γ where
  base := (zeroEq_card_eqEq N).admissibleWt hγ
  field32 t := (zeroEq_card_field N s t).admissibleWt hγ
  supp t μ h0 := by rw [divToNNRealTheorem, ← h μ (ne_zero_and_div_toNNReal_eq N s t h0).1, (ne_zero_and_div_toNNReal_eq N s t h0).2]
theorem struct_divTo_eqEq_eq (hγ : AdmissibleWt p γ) : Struct11 (divToNNRealTheorem N s γ) (hom (eqEq16 N) γ) fun t => hom (field32 N s t) γ :=
  struct_divTo_eqEq_eq_gt_field N s hγ fun _ _ => rfl
theorem struct_divTo_add_eqEq (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    Struct11 (divToNNRealTheorem N s (γ + γ')) (hom (eqEq16 N) γ) (fun t => hom (field32 N s t) γ) ∧
      Struct11 (divToNNRealTheorem N s (γ + γ')) (hom (eqEq16 N) γ') fun t => hom (field32 N s t) γ' :=
  ⟨struct_divTo_eqEq_eq_gt_field N s hγ fun μ h => by simp [(mul_eq_zero.1 (h0 μ)).resolve_left h],
    struct_divTo_eqEq_eq_gt_field N s hγ' fun μ h => by simp [(mul_eq_zero.1 (h0 μ)).resolve_right h]⟩
theorem add_eq19 (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    fn126 B N s (γ + γ') = fn126 B N s γ ⊞₂ fn126 B N s γ' := by
  have parts := struct_divTo_add_eqEq N s hγ hγ' h0
  simp only [fn126, (zeroEq_card_eqEq N).add_eq_add2 h0, (zeroEq_card_field N s _).add_eq_add2 h0]
  exact parts.1.field_add_eq_field2 B parts.2
theorem smul_eq_eqEq_smul {I : Set ℝ} (hγ : AdmissibleWt p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) :
    fn126 B N s (ω • γ) = eqEq16 N ω • V B γ ⊞₂ eqGtAbbrev N ω • mulSum B γ (eq12 N ω s) := by
  have h6 : ∀ t, hom (field32 N s t) (ω • γ) = field32 N s t ω • γ := fun t => hI ▸ smul_indicator_toNNReal_eq _ (zeroEq_card_field N s t).zero ω I
  have base_unit_one_eq : hom (eqEq16 N) (ω • γ) = eqEq16 N ω • γ := hI ▸ smul_indicator_toNNReal_eq _ (zeroEq_card_eqEq N).zero ω I
  rw [fn126, (struct_divTo_eqEq_eq N s (hγ.smul ω)).field_eq_mulSum B (s := eq12 N ω s) fun u hu μ _ => by simp [h6, field32, hu.symm],
    base_unit_one_eq, h6, smul_eq_smul31 B hγ, mulSum, B.zModNeZeroImpSmul hγ _ (absInfty_ne_zero2 _)]
  simp [field32]
theorem aux316 (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ') {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) : dist (fn126 B N s γ) (fn126 B N s γ') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (N.card * ε * √(B.m.real Set.univ)) := by
  have subLe : ∀ f, ZeroEqZeroAbsSub N.card f → ∀ μ ∈ Set.Ico 1 (p : ℝ), |(hom f γ μ : ℝ) - hom f γ' μ| ≤ N.card * ε :=
    fun f hf μ hμ => (hf.abs_sub_abs_le_mul_abs_sub (zero_lt_one.trans_le hμ.1)).trans
      (mul_le_mul_of_nonneg_left (h μ hμ) (Nat.cast_nonneg _))
  exact (struct_divTo_eqEq_eq N s hγ).dist_field_le_add B (struct_divTo_eqEq_eq N s hγ') (by positivity) (subLe _ (zeroEq_card_eqEq N))
    fun t => subLe _ (zeroEq_card_field N s t)

variable {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, B.IsFinCovecImpNe (y v))
def EqGtEqGt (y : OnePoint (ZMod p) → M.F) (γ : ℝ → ℝ≥0) : Prop :=
  eqGtEq5 p N (fun v => mulSum B γ v ⊞₂ y v) s = fn126 B N s γ ⊞₂ eqGtEq5 p N y s

theorem eqGt_zero : EqGtEqGt B N s y 0 := by
  have h0 : AdmissibleWt p 0 := .const 0
  have field118 := smul_eq_eqEq_smul B N s (I := ∅) h0 (Set.indicator_empty _).symm 0
  rw [_root_.zero_smul, (zeroEq_card_eqEq N).zero, eqGt_zero_eq_zero2, MetricCone.zero_ge_zero_smul, MetricCone.zero_ge_zero_smul, zero_eq] at field118
  rw [EqGtEqGt, field118, zero_eq10]
  exact eqGt_eq_eqGt8 N s fun v _ => by rw [mulSum, eq_zero72 B h0 (absInfty_ne_zero2 v) fun _ _ => rfl, zero_eq10]
include hy
theorem EqGtEqGt.eqGt_smul_add {I : Set ℝ} (hγ : AdmissibleWt p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (hγ' : AdmissibleWt p γ') (h0 : ∀ μ, γ' μ * γ μ = 0) (h : EqGtEqGt B N s y γ') : EqGtEqGt B N s y (ω • γ + γ') := by
  have h6 : ∀ μ, (ω • γ) μ * γ' μ = 0 := fun μ => by
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm (γ μ), h0, mul_zero]
  have fn127 : ∀ v ∈ N, mulSum B (ω • γ + γ') v ⊞₂ y v = ω • mulSum B γ v ⊞₂ (mulSum B γ' v ⊞₂ y v) := fun v fn94 => by
    have mem : ∀ β, AdmissibleWt p β → mulSum B β v ∈ absExistsEqZeroAnd (absExistsAdmissibleWt B fun _ => v) := fun β hβ =>
      (eqMem_absExists B _).mem61 (.inr ⟨β, v, hβ, fun _ _ => rfl, rfl⟩)
    rw [mulSum, B.add_eq15 (hγ.smul ω) hγ' (absInfty_ne_zero2 v), ← B.zModNeZeroImpSmul hγ ω (absInfty_ne_zero2 v)]
    exact absExistsEqZeroAnd.eq520 (mem _ (hγ.smul ω)) (absExistsEqZeroAnd.aux25 (mem _ hγ')) (def_absExists (hy v fn94) _)
  have parts := struct_divTo_add_eqEq N s (hγ.smul ω) hγ' h6
  rw [EqGtEqGt, eqGt_eq_eqGt8 N s fn127,
    eqGt_eq_gt_smul_mulSum_eq_card hγ hI ω N fun v fn94 => (pred_mulSum hγ' hγ h0 v).box (pred56 hγ (hy v fn94)), h,
    add_eq19 B N s (hγ.smul ω) hγ' h6, ← eqEq16, ← smul_eq_eqEq_smul B N s hγ hI]
  exact (absExistsEqZeroAnd.eq520 (parts.1.mem61 B) (absExistsEqZeroAnd.aux25 (parts.2.mem61 B))
    (def_absExists (B.coneClosed_abs_isFin.fib N y s hy) _)).symm
theorem admissibleWt_eq_gt_lt {κ : ℝ → ℕ} (hκ : Measurable κ) (c : ℕ → ℝ≥0) (n : ℕ) :
    AdmissibleWt p (fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0) ∧
      EqGtEqGt B N s y fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
  induction n with
  | zero => simpa using ⟨.const 0, eqGt_zero B N s⟩
  | succ n ih =>
    have field118 : AdmissibleWt p ((κ ⁻¹' {n}).indicator Real.toNNReal) := AdmissibleWt.fn177.indicator2 (hκ (measurableSet_singleton n))
    have split : (fun μ => if κ μ < n + 1 then c (κ μ) * μ.toNNReal else 0) =
        c n • (κ ⁻¹' {n}).indicator Real.toNNReal + fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
      funext μ
      rcases lt_trichotomy (κ μ) n with h | h | h
      · simp [h, h.ne, h.le]
      · simp [h]
      · simp [h.ne', h.not_gt, h.not_ge]
    rw [split]
    refine ⟨(field118.smul _).add ih.1, EqGtEqGt.eqGt_smul_add B N s hy field118 rfl _ ih.1 (fun μ => ?_) ih.2⟩
    by_cases h : κ μ < n <;> simp [h, Nat.ne_of_lt]

omit hy [Fact p.Prime] in
theorem measurable_and_mem_ico (hγ : AdmissibleWt p γ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ (κ : ℝ → ℕ) (n : ℕ), Measurable κ ∧
    ∀ μ ∈ Set.Ico 1 (p : ℝ), κ μ < n ∧ |(γ μ : ℝ) - κ μ * δ * μ| ≤ δ * p := by
  obtain ⟨C, hC⟩ := hγ.2
  have h6 : (0 : ℝ) < δ := hδ
  refine ⟨fun μ => ⌊γ μ / (δ * μ)⌋₊, ⌊(C : ℝ) / δ⌋₊ + 1,
    (hγ.1.coe_nnreal_real.div (measurable_id.const_mul _)).nat_floor, fun μ hμ => ⟨?_, ?_⟩⟩
  · refine Nat.lt_succ_of_le (Nat.floor_mono ?_)
    have : (γ μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    gcongr
    exact le_mul_of_one_le_right h6.le hμ.1
  · have pos : 0 < δ * μ := mul_pos h6 (zero_lt_one.trans_le hμ.1)
    have h₁ := (le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg (γ μ).coe_nonneg pos.le))
    have h₂ := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one ((γ μ : ℝ) / (δ * μ)))
    have h₃ := mul_le_mul_of_nonneg_left hμ.2.le h6.le
    beta_reduce
    rw [abs_le]
    constructor <;> linarith

theorem eqGt26 (hγ : AdmissibleWt p γ) : EqGtEqGt B N s y γ := by
  set R := √(B.m.real Set.univ)
  set C : ℝ := (3 + Fintype.card (OnePoint (ZMod p))) * (N.card * p * R)
  have imp2 : ∀ δ : ℝ≥0, 0 < δ →
      dist (eqGtEq5 p N (fun v => mulSum B γ v ⊞₂ y v) s) (fn126 B N s γ ⊞₂ eqGtEq5 p N y s) ≤ δ * C := fun δ hδ => by
    obtain ⟨κ, n, hκ, h⟩ := measurable_and_mem_ico hγ hδ
    obtain ⟨hγ', e⟩ := admissibleWt_eq_gt_lt B N s hy hκ (fun j => j * δ) n
    set γ' := fun μ : ℝ => if κ μ < n then (κ μ : ℝ≥0) * δ * μ.toNNReal else 0
    have close : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ δ * p := fun μ hμ => by
      simpa [γ', (h μ hμ).1, zero_le_one.trans hμ.1] using (h μ hμ).2
    have h₁ : dist (eqGtEq5 p N (fun v => mulSum B γ v ⊞₂ y v) s) (eqGtEq5 p N (fun v => mulSum B γ' v ⊞₂ y v) s) ≤
        N.card * (δ * p * R) := by
      rw [← nsmul_eq_mul]
      refine (dist_eqGt_le_sum_mem_dist N s).trans (Finset.sum_le_card_nsmul _ _ _ fun v _ => (dist_dist2 _ _ _ _).trans ?_)
      rw [dist_self, add_zero]
      exact dist_le_sqrt B hγ hγ' (absInfty_ne_zero2 v) (by positivity) close
    have h₂ := (dist_dist2 (fn126 B N s γ) (eqGtEq5 p N y s) (fn126 B N s γ') (eqGtEq5 p N y s)).trans_eq
      (by rw [dist_self, add_zero])
    have h₃ := aux316 B N s hγ hγ' (by positivity) close
    rw [e] at h₁
    refine (dist_triangle_right _ _ _).trans ((add_le_add h₁ (h₂.trans h₃)).trans_eq ?_)
    simp only [C, R]
    ring
  have lim : Tendsto (fun δ : ℝ≥0 => (δ : ℝ) * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.mul_const C).tendsto 0).mono_left nhdsWithin_le_nhds
  exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall imp2))

omit hy in
theorem eqGt_mulSum_eq (hγ : AdmissibleWt p γ) : eqGtEq5 p N (mulSum B γ) s = fn126 B N s γ := by
  have := eqGt26 B N s (y := fun _ => 0) (fun _ _ => B.coneClosed_abs_isFin.cone.zero) hγ
  simpa only [EqGtEqGt, zero_eq, eqGt_eq_gt_zero] using this

omit hy in
theorem eq550 {d d' : Vec p} (hd : LinearIndependent (ZMod p) ![d, d']) : ∃ B' : FinSystemZeroFbarMassTotalOf p M, B'.m = B.m ∧
    (∀ y, B.IsFinCovecImpNe y → B'.IsFinCovecImpNe y) ∧ ∀ γ, AdmissibleWt p γ → ∀ v, B.F γ (absInftyEq3 p d d' v) = mulSum B' γ v := by
  obtain ⟨φ, fin, dual⟩ := covec_isFinCovec_and_eq _ hd
  obtain ⟨g, hg⟩ := GLfin.eq339 _ φ fin dual
  let B' : FinSystemZeroFbarMassTotalOf p M :=
    { B with φ := B.φ.comp (B.a.hom g), dimOf := fun ι _ S => (B.dimOf ι _).trans (B.a.dimOf g ι S) }
  have hF : ∀ γ, AdmissibleWt p γ → ∀ v ≠ 0, B'.F γ v = B.F γ (g.1 v) := fun γ hγ v fn94 => by
    rw [eq533 B' hγ, eq533 B hγ, ← VecImpCovec.gLfinNeZeroImpUnit _ g v fn94]; rfl
  have hH : ∀ γ, AdmissibleWt p γ → ∀ ψ, IsFinCovec p ψ → B'.H γ ψ = B.H γ (aux49 g ψ) := fun γ hγ ψ hψ => by
    rw [eq69 B' hγ, eq69 B hγ, ← VecImpCovec.gLfinImpUnit _ g ψ hψ]; rfl
  refine ⟨B', rfl, fun y hy v ψ hψ fn94 => ?_, fun γ hγ v => ?_⟩
  · rw [hF 1 (.const 1) v fun e => fn94 (by simp [e]), hH 1 (.const 1) ψ hψ]
    exact hy _ _ (hψ.aux49 g) (by simpa using fn94)
  · have h₀ : g.1 (e p 0) = d := (hg 0).1
    have h₁ : g.1 (e p 1) = d' := (hg 1).1
    rw [mulSum, hF γ hγ _ (absInfty_ne_zero2 v)]
    induction v <;> simp [absInftyEq3, absInftyEqGtOne, h₀, h₁]

end CoreLib.ModP.NSStructStructStruct
