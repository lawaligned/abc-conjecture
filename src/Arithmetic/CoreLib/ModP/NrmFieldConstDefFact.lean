module

public import Arithmetic.CoreLib.ModP.MemIcoOne

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSMemIcoOne
open MetricCone Convexity VecImpCovec

section Sec81
variable {p : ℕ} [Fact p.Prime]
theorem le_eqZero_and_eqZero_lt_mul {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) : t ≤ ImpGeZeroDivMeasurable.eqZeroMul p t μ ∧ ImpGeZeroDivMeasurable.eqZeroMul p t μ < p * t := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hx : 0 < t / μ := div_pos ht hμ
  have e : (p : ℝ) ^ Real.logb p (t / μ) = t / μ := Real.rpow_logb (by linarith) hp.ne' hx
  have h₁ := Real.rpow_le_rpow_of_exponent_le hp.le (Int.le_ceil (Real.logb p (t / μ)))
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hp (Int.ceil_lt_add_one (Real.logb p (t / μ)))
  rw [Real.rpow_add_one (by linarith), e, Real.rpow_intCast, div_mul_eq_mul_div, lt_div_iff₀ hμ] at h₂
  rw [e, Real.rpow_intCast, div_le_iff₀ hμ] at h₁
  rw [ImpGeZeroDivMeasurable.eqZeroMul, ite_eq_right ht.ne']
  constructor <;> linarith
theorem defFact_one_eq_eqZero_one (γ : ImpGeZeroDivMeasurable (p := p)) {μ : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) :
    (γ.defFactPrime.1 μ : ℝ) = ImpGeZeroDivMeasurable.eqZeroMul p (γ.1 μ) μ := by
  refine Real.coe_toNNReal _ ?_
  have : 0 ≤ μ := zero_le_one.trans hμ.1
  rw [ImpGeZeroDivMeasurable.eqZeroMul]
  split_ifs <;> positivity
theorem memIco_defFact (γ : ImpGeZeroDivMeasurable (p := p)) : MemIcoOne γ.defFactPrime := fun μ hμ => by
  have h := defFact_one_eq_eqZero_one γ hμ
  rw [ImpGeZeroDivMeasurable.eqZeroMul] at h
  split_ifs at h
  exacts [.inl (NNReal.coe_eq_zero.1 h), .inr ⟨_, h⟩]
theorem defFact_one_one (γ : ImpGeZeroDivMeasurable (p := p)) (μ : ℝ) (hμ : μ ∈ Ico (1 : ℝ) p) :
    γ.defFactPrime.1 μ ≤ (γ.smul p).1 μ ∧ (γ.smul p).1 μ ≤ p * γ.defFactPrime.1 μ := by
  rw [smul_one_eq_one]
  rcases eq_or_ne (γ.1 μ) 0 with h | h
  · have h₀ : γ.defFactPrime.1 μ = 0 := NNReal.coe_eq_zero.1 (by rw [defFact_one_eq_eqZero_one γ hμ, h, ImpGeZeroDivMeasurable.eqZeroMul]; simp)
    simp [h, h₀]
  · have h₁ := le_eqZero_and_eqZero_lt_mul (p := p) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)) (one_pos.trans_le hμ.1)
    rw [← defFact_one_eq_eqZero_one γ hμ] at h₁
    exact ⟨by exact_mod_cast h₁.2.le, mul_le_mul_right (NNReal.coe_le_coe.1 h₁.1) _⟩
end Sec81

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} {X : VecImpCovec a} {B : MeasureFinIsFiniteMeasureSuppIco X}
theorem const_eq_defFact_one {l : ℝ≥0} (hl : ZeroLtAndAbsEq p B.m l) : ∀ᵐ μ ∂B.m,
    (ImpGeZeroDivMeasurable.const (p := p) l).defFactPrime.1 μ < ((ImpGeZeroDivMeasurable.const (p := p) l).smul p).1 μ ∧
      ((ImpGeZeroDivMeasurable.const (p := p) l).smul p).1 μ < p * (ImpGeZeroDivMeasurable.const (p := p) l).defFactPrime.1 μ := by
  have hp : (0 : ℝ≥0) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  filter_upwards [mem_ico_one3 B, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ x2
  have h₁ := le_eqZero_and_eqZero_lt_mul (p := p) (NNReal.coe_pos.2 hl.1) (one_pos.trans_le hμ.1)
  have h₂ := defFact_one_eq_eqZero_one (ImpGeZeroDivMeasurable.const (p := p) l) hμ
  change _ = ImpGeZeroDivMeasurable.eqZeroMul p l μ at h₂
  have h₃ : (l : ℝ) < (ImpGeZeroDivMeasurable.const (p := p) l).defFactPrime.1 μ := h₂ ▸ lt_of_le_of_ne h₁.1 (Ne.symm x2)
  rw [← h₂] at h₁
  change _ < p * l ∧ p * l < _
  exact ⟨by exact_mod_cast h₁.2, mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.1 h₃) hp⟩

def fn187 (a : SysAction (GLfin p) M) (z₀ : M.F) (s : OnePoint (ZMod p)) : M.F := a.unit2 (theoremOnePointZMod s) z₀
variable {z₀ : M.F}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem inner__absInfty_eq_inner__zero_and_inner_ (W : VecImpCovec a) (s) : inner_ (fn187 a z₀ s) (W.F (absInftyEqGtOne s)) = inner_ z₀ (W.f 0) ∧
    inner_ (fn187 a z₀ s) (W.F (fn241 s)) = inner_ z₀ (W.f 1) ∧ inner_ (fn187 a z₀ s) (W.H (absInftyEqGtCoordFn s)) = inner_ z₀ (W.h 1) := by
  rw [← theoremOne_one_zero_eq, ← theoremOne_one_eq, ← aux_theoremOne_coordFn_one, ← W.gLfinNeZeroImpUnit _ _ (ne_zero12 0), ← W.gLfinNeZeroImpUnit _ _ (ne_zero12 1),
    ← W.gLfinImpUnit _ _ (isFinCovec_coordFn 1)]
  exact ⟨inner__eq_inner_15 _ _ _ _, inner__eq_inner_15 _ _ _ _, inner__eq_inner_15 _ _ _ _⟩
def One2 (B : MeasureFinIsFiniteMeasureSuppIco X) (z₀ : M.F) : Prop := ∀ δ, inner_ z₀ ((B.field44 δ).f 1) = 0 ∧ inner_ z₀ ((B.field44 δ).h 1) = 0
theorem One2.fn127 (h : One2 B z₀) : Struct36 B (fn187 a z₀) := fun δ s =>
  ⟨(inner__absInfty_eq_inner__zero_and_inner_ _ s).2.1.trans (h δ).1, (inner__absInfty_eq_inner__zero_and_inner_ _ s).2.2.trans (h δ).2⟩
theorem One2.sumInner_init_oppositeOne_eq (h : One2 B z₀) (c ψ) : sumInnerSubAdd (fn187 a z₀) c (Struct43.init (opposite_one B)) ψ =
    (p + 1) * (inner_ z₀ ((B.field44 ψ).f 0) - eq63 (B.field44 ψ) (B.field44 c)) := by
  have h₁ := fun s => h.fn127.inner__eq_inner_17 (Struct43.init (opposite_one B)) ψ s
  have h₂ : ∀ s, inner_ ((Struct43.init (opposite_one B)).d.unit2 (fn187 a z₀ s))
      ((Struct43.init (opposite_one B)).d.unit2 ((B.field44 ψ).F (absInftyEqGtOne s))) = inner_ z₀ ((B.field44 ψ).f 0) := fun s => by
    rw [Struct43.init_unit_eq, Struct43.init_unit_eq]
    exact (inner__absInfty_eq_inner__zero_and_inner_ (B.field44 ψ) s).1
  rw [sumInnerSubAdd, sumInner_Theorem, Finset.sum_congr rfl fun s _ => (h₁ s).trans (h₂ s), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_onePoint_zMod_eq_add_one, mul_sub]
theorem eq_add_one_pow_mul_nrm_pow (c) : fn276 B (fn187 a z₀) c =
    ((p + 1) ^ 2 * nrm z₀ ^ 2 - fn233 (fn187 a z₀) ^ 2) / 2 - p * nrm ((B.field44 c).f 0) ^ 2 := by
  have h : ∀ s, nrm (fn187 a z₀ s) = nrm z₀ := fun s => nrm_eq_nrm16 _ (a.dimOf _ Unit) _
  simp only [fn276, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_onePoint_zMod_eq_add_one]
  ring

variable [IsAlgClosed K] (hM : M.totalOf = 1) (h : One2 B z₀)
include hM h
theorem One2.mul_add_one_mul_inner__field_zero (γ : ImpGeZeroDivMeasurable (p := p)) :
    p * ((p + 1) * (inner_ z₀ ((B.field44 γ).f 0) - eq63 (B.field44 γ) (B.field44 γ.defFactPrime))) ≤ fn276 B (fn187 a z₀) γ.defFactPrime := by
  have h₁ := pred26 hM h.fn127 (memIco_defFact γ) (defFact_one_one γ) (Struct43.init (opposite_one B))
  rwa [sumInner_smul_eq_mul, h.sumInner_init_oppositeOne_eq, NNReal.coe_natCast] at h₁

variable {l : ℝ≥0} (hl : ZeroLtAndAbsEq p B.m l) {E : ℝ}
  (hE : E ≤ inner_ z₀ ((B.field44 (.const l)).f 0) - eq63 (B.field44 (.const l)) (B.field44 (ImpGeZeroDivMeasurable.const l).defFactPrime))
  (hcap : fn276 B (fn187 a z₀) (ImpGeZeroDivMeasurable.const l).defFactPrime ≤ p * ((p + 1) * E))
include hl hE hcap
theorem One2.le_zero10 : E ≤ 0 := by
  have hl₀ : (0 : ℝ) < l := hl.1
  have hk : (0 : ℝ) < p + 1 := by positivity
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hε₀⟩ := ((pred_add_mul_of_gt_zero hM h.fn127 (memIco_defFact _) (defFact_one_one (.const l)) (const_eq_defFact_one hl)
    (div_pos hη hl₀)).and self_mem_nhdsWithin).exists
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = ε / l := ⟨⟨_, (div_pos hε₀ hl₀).le⟩, rfl⟩
  have ht₀ : (0 : ℝ) < t := ht ▸ div_pos hε₀ hl₀
  have h6 : ε = t * l := by rw [ht]; field_simp
  have h₁ := hε ((ImpGeZeroDivMeasurable.const l).smul (p + t)) (fun μ _ => by
    change |(((p + t) * l : ℝ≥0) : ℝ) - ((p * l : ℝ≥0) : ℝ)| ≤ ε
    push_cast
    rw [show ((p : ℝ) + t) * l - p * l = ε by rw [h6]; ring, abs_of_pos hε₀]) (Struct43.init (opposite_one B))
  rw [sumInner_smul_eq_mul, h.sumInner_init_oppositeOne_eq, show η / l * ε = t * η by rw [h6]; field_simp] at h₁
  push_cast at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hk.le) (show (0 : ℝ) ≤ p + t by positivity)
  have h₃ : (p + 1) * E ≤ η := le_of_mul_le_mul_left (by linarith) ht₀
  by_contra hc
  nlinarith [Nat.cast_nonneg (α := ℝ) p]

theorem One2.zero_le_sumInner_const :
    0 ≤ sumInnerSubAdd (fn187 a z₀) (ImpGeZeroDivMeasurable.const l).defFactPrime (Struct43.init (opposite_one B)) (ImpGeZeroDivMeasurable.const l).defFactPrime := by
  have hR : (0 : ℝ) < p * l := mul_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) hl.1
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hε₀, hε₁⟩ := ((pred_add_mul_of_gt_zero hM h.fn127 (memIco_defFact _) (defFact_one_one (.const l)) (const_eq_defFact_one hl)
    (div_pos hη hR)).and (Ioc_mem_nhdsGT hR)).exists
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = ε / (p * l) := ⟨⟨_, (div_pos hε₀ hR).le⟩, rfl⟩
  have ht₀ : (0 : ℝ) < t := ht ▸ div_pos hε₀ hR
  have ht₁ : t ≤ 1 := NNReal.coe_le_coe.1 (ht ▸ (div_le_one hR).2 hε₁)
  have h6 : ε = t * (p * l) := by rw [ht, div_mul_cancel₀ _ hR.ne']
  set c := (ImpGeZeroDivMeasurable.const (p := p) l).defFactPrime with hc
  set h8 := (ImpGeZeroDivMeasurable.const (p := p) l).smul p with h9
  have hle : ∀ μ ∈ Ico (1 : ℝ) p, (c.smul t).1 μ ≤ h8.1 μ := fun μ hμ =>
    (mul_le_of_le_one_left zero_le ht₁).trans (defFact_one_one _ μ hμ).1
  have h₁ := (hε (h8.defEqZeroEq (c.smul t)) fun μ hμ => by
    have h₂ : (c.1 μ : ℝ) ≤ p * l := by exact_mod_cast (defFact_one_one _ μ hμ).1
    rw [defEq_one_eq_one, NNReal.coe_sub (hle μ hμ), sub_sub_cancel_left, abs_neg, smul_one_eq_one, NNReal.coe_mul,
      abs_of_nonneg (by positivity), h6]
    exact mul_le_mul_of_nonneg_left h₂ ht₀.le).add_le_pow_add_one2
    (field179 B (ψ := h8) fun μ hμ => (tsub_add_cancel_of_le (hle μ hμ)).symm) (Struct43.init (opposite_one B))
  rw [h9, sumInner_smul_eq_mul, sumInner_smul_eq_mul, h.sumInner_init_oppositeOne_eq _ (.const l), NNReal.coe_natCast,
    show η / (p * l) * ε = t * η by rw [h6, mul_left_comm, div_mul_cancel₀ _ hR.ne']] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ p + 1 by positivity))
    (Nat.cast_nonneg (α := ℝ) p)
  exact nonneg_of_mul_nonneg_right (by linarith) ht₀

theorem One2.nrm_field_const_defFact :
    nrm ((B.field44 (ImpGeZeroDivMeasurable.const l).defFactPrime).f 0) ^ 2 ≤ inner_ z₀ ((B.field44 (ImpGeZeroDivMeasurable.const l).defFactPrime).f 0) ∧ E = 0 := by
  have hp : (1 : ℝ≥0) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  have hk : (0 : ℝ) < p + 1 := by positivity
  have h₁ := h.zero_le_sumInner_const hM hl hE hcap
  have h₂ := pred26 hM h.fn127 (memIco_defFact (.const l)) (ψ := (ImpGeZeroDivMeasurable.const l).defFactPrime)
    (fun μ _ => ⟨le_rfl, le_mul_of_one_le_left zero_le hp⟩) (Struct43.init (opposite_one B))
  have h₃ : 0 ≤ E := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right (h₁.trans (h₂.trans hcap))
    (Nat.cast_pos.2 (Fact.out : p.Prime).pos)) hk
  rw [h.sumInner_init_oppositeOne_eq, eq63, inner__eq_nrm_pow2] at h₁
  exact ⟨sub_nonneg.1 (nonneg_of_mul_nonneg_right h₁ hk), le_antisymm (h.le_zero10 hM hl hE hcap) h₃⟩

end CoreLib.ModP.NSMemIcoOne
