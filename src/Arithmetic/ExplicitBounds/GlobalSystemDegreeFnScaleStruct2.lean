import Arithmetic.ExplicitBounds.ScaleStructLogLe.IccPowMul
import Arithmetic.ExplicitBounds.OmegaImpVariable
import Arithmetic.CoreLib.NSAbsFinEq.OneDivLeLog

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2
open CoreLib CoreLib.NSAbsFinEq CoreLib.NSAbsFinEq.NSEq21 MetricCone

def GlobalSystemDegreeFnScaleStructFinPow : Prop := ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (W : ScaleStructLogLe d n)
  (j : Fin n) (z : ℝ), W.logScaleDef ^ 2 ≤ z → z ≤ 2 * W.scale →
  ∃ (y : A.M.F) (fn136 : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.RangeStepFinite y ∧ ProjLine.IntegralIn y ⌊W.logScaleDef ^ (W.field56 + 5)⌋₊) ∧
    MeanAbsAverageAbsLe d W.field105 W.field56 W.field55 W.scale
      (pow2 W.scale W.fieldOneDiv) W.eq32 j z (ModP.toIntCoordOfMul z 0) y fn136 err

def GlobalSystemDegreeFnScaleStruct2 : Prop := ∀ {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (W : ScaleStructLogLe d n)
  (j : Fin n) (z : ℝ), W.logScaleDef ^ 2 ≤ z → z ≤ 2 * W.scale →
  ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.RangeStepFinite y ∧ ProjLine.IntegralIn y W.field43 ∧
    d.D y ≤ (1 + W.field37) * ((j : ℕ) + 1) * pow2 W.scale W.fieldOneDiv * z + W.field36 ∧
    (B.card : ℝ) ≤ 2 * W.logScaleDef⁻¹ ^ 3 * fn268 W.scale + 2 * W.scale ^ 4 ∧
    ∀ P ∈ iccPowMul W.scale, P ∉ B →
      ∃ E, IsUniformEqGt ((P : ℕ) ^ n) (fun _ : Unit => ModP.toIntCoordOfMul z 0) E (W.scale⁻¹ ^ 4) ∧
        dist (A.pushforwardEqRes P y) (W.eq32 P E (Pi.single ((), j) 1)) ≤ W.field26

def GlobalSystemImpGlobalSystemNamespace : Prop := GlobalSystemDegreeFnScaleStructFinPow → GlobalSystemDegreeFnScaleStruct2

namespace ScaleStructLogLe
variable {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} (W : ScaleStructLogLe d n)

private theorem mul_add_le_log : 11 * (n : ℝ) + 20 ≤ Real.log W.scale := W.field167.leAndMul.2.1

private theorem le_log_scale : 20 ≤ Real.log W.scale := by
  linarith [W.mul_add_le_log, (n.cast_nonneg : (0 : ℝ) ≤ n)]

end ScaleStructLogLe

theorem globalSystem40 : GlobalSystemDegreeFnScaleStructFinPow := by
  intro A d n W j z hz hz'
  have ht := W.le_log_scale
  have hC : (W.field55 : ℝ) * Real.log W.scale ≤ z :=
    (mul_le_mul_of_nonneg_right W.field167.leAndMul.1 (by linarith)).trans (by rw [← sq]; exact hz)
  exact W.leMemField.rangeStep_and_integralIn_pow_add_and W.structField j hC hz'
    (ModP.pred_toInt (by linarith [W.field167.le12])
      (le_trans (sq_nonneg _) hz) 0)

private theorem mul_pow_le2 {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (tendstoAtTop : t ^ (10 * (b + 30)) ≤ J)
    (k : ℕ) (hk : k + 4 ≤ 10 * (b + 30)) : 16 * t ^ k ≤ J := by
  have h9 : (16 : ℝ) ≤ t ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 4]
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := by gcongr
    _ = t ^ (k + 4) := by ring
    _ ≤ J := (pow_le_pow_right₀ (by linarith) hk).trans tendstoAtTop

private theorem zero_le_pow_and {J t : ℝ} {b : ℕ} {Λ : Finset ℝ}
    (hη : 0 < invPow J ∧ invPow J < 1 / 4) (hmem : ∀ l ∈ Λ, 0 < l ∧ ModP.upperEnd (invPow J) l ≤ t ^ b)
    (hcard : (Λ.card : ℝ) ≤ 2 * t ^ 2) :
    0 ≤ pow2 J Λ ∧ pow2 J Λ ≤ 2 * t ^ 2 * t ^ (2 * b) := by
  obtain ⟨x2, x3⟩ := hη
  have hlo : ∀ l ∈ Λ, 0 ≤ ModP.lo (invPow J) l ∧ ModP.lo (invPow J) l ≤ t ^ b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold ModP.upperEnd at h1
    unfold ModP.lo
    exact ⟨mul_nonneg h0.le (by linarith), le_trans (by gcongr; linarith) h1⟩
  have h9 : 0 ≤ ModP.logRatio (invPow J) ∧ ModP.logRatio (invPow J) ≤ 1 := by
    unfold ModP.logRatio
    have hpos : 0 < 1 - invPow J / 4 := by linarith
    have hr : 0 < (1 + invPow J / 2) / (1 - invPow J / 4) := by positivity
    refine ⟨Real.log_nonneg ((one_le_div hpos).2 (by linarith)), ?_⟩
    have h2 : (1 + invPow J / 2) / (1 - invPow J / 4) ≤ 2 := (div_le_iff₀ hpos).2 (by linarith)
    linarith [Real.log_le_sub_one_of_pos hr]
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) h9.1, ?_⟩
  calc pow2 J Λ ≤ Λ.card • (t ^ b) ^ 2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) h9.2).trans
          (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card : ℝ) * (t ^ b) ^ 2 := nsmul_eq_mul _ _
    _ ≤ 2 * t ^ 2 * (t ^ b) ^ 2 := by gcongr
    _ = 2 * t ^ 2 * t ^ (2 * b) := by ring

private theorem one_add_div_sqrt {t J κ z c x : ℝ} {b C : ℕ} (ht : 20 ≤ t) (tendstoAtTop : 20 ≤ J)
    (h6 : 0 ≤ z) (hz : z ≤ 2 * J) (h9 : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x)
    (hx : x + 1 ≤ t) (hc : c ≤ t ^ 2) (hC : t ^ C ≤ J) (hb : t ^ (10 * (b + 30)) ≤ J) :
    (1 + 3 / √t) * (x + 1) * κ * z +
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have h3 : 3 / √t ≤ 1 := by
    rw [div_le_one (by positivity), show (3 : ℝ) = √(3 ^ 2) by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have e1 : (1 + 3 / √t) * (x + 1) * κ * z ≤ 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) := by
    gcongr
    linarith
  have e2 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) := by
    gcongr
  have x2 := mul_pow_le2 ht hb (2 * b + 3) (by omega)
  have x3 := mul_pow_le2 ht hb (b + 2) (by omega)
  have x4 := mul_pow_le2 ht hb (2 * b + 14) (by omega)
  have oneLe7 : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have addLePow : 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) =
      2 * t ^ (b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  nlinarith

private theorem mul_pow_div_exp {J z : ℝ} {n p : ℕ} (tendstoAtTop : 20 ≤ J)
    (ht : 11 * (n : ℝ) + 20 ≤ Real.log J) (hz : Real.log J ^ 2 ≤ z) (hp : (p : ℝ) ≤ 2 * J ^ 10) :
    2 * ((p ^ n : ℕ) : ℝ) / Real.exp z ≤ J⁻¹ ^ 4 := by
  have h8 : 0 < J := by linarith
  have h9 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hp' : ((p ^ n : ℕ) : ℝ) ≤ J ^ (11 * n) := by
    rw [Nat.cast_pow, pow_mul]
    gcongr
    calc (p : ℝ) ≤ 2 * J ^ 10 := hp
      _ ≤ J * J ^ 10 := by gcongr; linarith
      _ = J ^ 11 := by ring
  have h10 : J ^ (11 * n + 5) ≤ Real.exp z := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h8, Real.exp_le_exp]
    push_cast
    nlinarith
  rw [div_le_iff₀ (Real.exp_pos z), ← div_le_iff₀' (by positivity), div_eq_mul_inv, inv_pow,
    inv_inv]
  calc 2 * ((p ^ n : ℕ) : ℝ) * J ^ 4 ≤ J * J ^ (11 * n) * J ^ 4 := by gcongr; linarith
    _ = J ^ (11 * n + 5) := by ring
    _ ≤ Real.exp z := h10

private theorem mul_pow_mul_add3 {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b)
    (tendstoAtTop : t ^ (10 * (b + 30)) ≤ J) (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤
      2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have h9 : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    rw [← Nat.sub_add_cancel (show 5 ≤ b by omega), pow_add, Nat.add_sub_cancel]
    field_simp
  have k := mul_pow_le2 ht tendstoAtTop (b + 5) (by omega)
  have hJ1 : 1 ≤ J := by nlinarith [one_le_pow₀ (M₀ := ℝ) (a := t) (n := b + 5) (by linarith)]
  have hs : 8 * t ^ (b + 5) * e ≤ 1 :=
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 := by gcongr; nlinarith
      _ = 1 := by field_simp
  have := Real.sqrt_le_one.mpr hs
  rw [h9]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem filter_eq_gt_lt_card_mul_le (S : Finset Nat.Primes) {f : Nat.Primes → ℝ}
    (hf : ∀ P, 0 ≤ f P) {T ε : ℝ} (h : ∑ P ∈ S, f P * Real.log (P : ℕ) ≤ T) :
    ((S.filter fun P => ε < f P).card : ℝ) * ε ≤ 2 * T := by
  have h9 : ∀ P : Nat.Primes, 0 ≤ Real.log (P : ℕ) := fun P => Real.log_natCast_nonneg _
  calc ((S.filter fun P => ε < f P).card : ℝ) * ε
      = 2 * ((S.filter fun P => ε < f P).card • (ε * (1 / 2))) := by rw [nsmul_eq_mul]; ring
    _ ≤ 2 * ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log (P : ℕ) := by
        gcongr
        exact Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (ExistsFinsetPrimesCardLe.one_div_le_log P.2) (by norm_num) (hf P)
    _ ≤ 2 * T := by
        gcongr
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun P _ _ => mul_nonneg (hf P) (h9 P)).trans h

private theorem pow_le_and_pow_le_and_le {J : ℝ} {P : Nat.Primes}
    (hP : P ∈ iccPowMul J) : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem globalSystem98 : GlobalSystemImpGlobalSystemNamespace := by
  intro hL A d n W j z hz hz'
  obtain ⟨y, fn136, err, ⟨fin, fn225⟩, sl⟩ := hL W j z hz hz'
  have hl := W.field167
  have ht := W.le_log_scale
  simp only [ScaleStructLogLe.field37, ScaleStructLogLe.field36, ScaleStructLogLe.field26,
    ScaleStructLogLe.logScaleDef] at hz ⊢
  have h8 : 0 < W.scale := by linarith [hl.le12]
  have h6 : 0 ≤ z := by nlinarith
  have hκ : 0 ≤ pow2 W.scale W.fieldOneDiv ∧ _ :=
    zero_le_pow_and (zero_invPow_and_invPow_one W.leMemField.field167) W.leMemField.mem W.leMemField.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ Real.log W.scale := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    linarith [W.mul_add_le_log]
  have hH := one_add_div_sqrt ht hl.le12 h6 hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj
    hl.leAndMul.2.2 hl.powLe2 hl.powMulAddLe
  have hsum := filter_eq_gt_lt_card_mul_le (iccPowMul W.scale) sl.zeroLeErr
    (T := W.scale ^ 2) (ε := W.scale⁻¹ ^ 2)
    (by linarith [sl.height (iccPowMul W.scale), d.zero_le2 fin])
  have h9 : (((iccPowMul W.scale).filter fun P => W.scale⁻¹ ^ 2 < err P).card : ℝ) ≤
      2 * W.scale ^ 4 :=
    calc _ = (((iccPowMul W.scale).filter fun P => W.scale⁻¹ ^ 2 < err P).card : ℝ) *
          W.scale⁻¹ ^ 2 * W.scale ^ 2 := by field_simp
      _ ≤ 2 * W.scale ^ 2 * W.scale ^ 2 := by gcongr
      _ = 2 * W.scale ^ 4 := by ring
  have h10 : (((iccPowMul W.scale).filter fun P : Nat.Primes => P.1 ∈ fn136).card : ℝ) ≤
      fn136.card := by
    exact_mod_cast Finset.card_le_card_of_injOn Subtype.val
      (fun P hP => (Finset.mem_filter.1 hP).2) Subtype.val_injective.injOn
  refine ⟨y, (iccPowMul W.scale).filter fun P => P.1 ∈ fn136 ∨ W.scale⁻¹ ^ 2 < err P, fin, fn225,
    ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    convert h0 using 3
    ring
  · rw [Finset.filter_or]
    exact (Nat.cast_le.2 (Finset.card_union_le _ _)).trans
      (by push_cast; exact add_le_add (h10.trans sl.cardLeMulInv) h9)
  · intro P hP h11
    simp only [Finset.mem_filter, hP, true_and, not_or, not_lt] at h11
    obtain ⟨h1, h2⟩ := pow_le_and_pow_le_and_le hP
    obtain ⟨E, hE, x2⟩ := zMod_isUniform_eq_gt_of_exists_unit z ((P : ℕ) ^ n)
    have hat := (x2 h6).trans (mul_pow_div_exp hl.le12 W.mul_add_le_log hz h2)
    exact ⟨E, ⟨hE, hat⟩, (sl.red P h1 h2 h11.1 E hE hat).trans
      (mul_pow_mul_add3 ht hl.le16 hl.powMulAddLe (sl.zeroLeErr P) h11.2)⟩

end ExplicitBounds2
