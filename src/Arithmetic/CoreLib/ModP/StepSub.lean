module

public import Arithmetic.CoreLib.ModP.IntervalIntegrableEqGtStepVolume

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone RFiltration ModularVal

variable {L : Type*} [ValLattice L]

structure BotEqZeroAbs_leLe (R : ℝ) (g : L → ℝ) : Prop where
  bot : g ⊥ = 0
  abs_le : ∀ {V W}, V ≤ W → |g W - g V| ≤ R * (val W - val V)

theorem StepSubEq.inner_Inner_ {z : RFiltration L} {R : ℝ} (hz : StepSubEq z R) (hR : 0 ≤ R) : BotEqZeroAbs_leLe R fun V => inner_ z (indic V) where
  bot := by simp [hz.inner__indic_eq2 hR, ValLattice.val_bot]
  abs_le {V W} h := by
    have hR' : -R ≤ R := by linarith
    have hi := (intervalIntegrable_eq_gt_step_volume z W (-R) R).sub (intervalIntegrable_eq_gt_step_volume z V (-R) R)
    have h₁ : 0 ≤ ∫ a in -R..R, (val (z.step a ⊓ W) - val (z.step a ⊓ V)) :=
      intervalIntegral.integral_nonneg hR' fun a _ => sub_nonneg.2 (ModularVal.le79 (inf_le_inf_left _ h))
    have h₂ := intervalIntegral.integral_mono_on hR' hi (intervalIntegrable_const (c := val W - val V))
      fun a _ => sub_le_sub4 (z.step a) h
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    rw [intervalIntegral.integral_sub (intervalIntegrable_eq_gt_step_volume z W _ _)
      (intervalIntegrable_eq_gt_step_volume z V _ _)] at h₁ h₂
    rw [hz.inner__indic_eq2 hR, hz.inner__indic_eq2 hR, abs_le]
    constructor <;> linarith

namespace BotEqZeroAbs_leLe
variable {R : ℝ} {g : L → ℝ}

theorem abs_sub_abs_le_mul_spread (hg : BotEqZeroAbs_leLe R g) (V W : L) : |g V - g W| ≤ R * spread V W := by
  have h₁ := _root_.abs_le.1 (hg.abs_le (inf_le_left : V ⊓ W ≤ V))
  have h₂ := _root_.abs_le.1 (hg.abs_le (inf_le_right : V ⊓ W ≤ W))
  rw [spread_eq_add_sub, _root_.abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private def sub5 (R : ℝ) (g : L → ℝ) (V S : L) : ℝ := 2 * R * val (V ⊓ S) - R * val S - g S

private theorem sub_le_sub3 (hg : BotEqZeroAbs_leLe R g) {V S T : L} (hST : S ≤ T) (hT : T ≤ V) :
    sub5 R g V S ≤ sub5 R g V T := by
  rw [sub5, sub5, inf_eq_right.2 hT, inf_eq_right.2 (hST.trans hT)]
  linarith [(_root_.abs_le.1 (hg.abs_le hST)).2]

private theorem sub_le_sub5 (hg : BotEqZeroAbs_leLe R g) {V S T : L} (hST : S ≤ T) (hS : V ≤ S) :
    sub5 R g V T ≤ sub5 R g V S := by
  rw [sub5, sub5, inf_eq_left.2 hS, inf_eq_left.2 (hS.trans hST)]
  linarith [(_root_.abs_le.1 (hg.abs_le hST)).1]

private theorem sub_bot_eq_zero (hg : BotEqZeroAbs_leLe R g) (V : L) : sub5 R g V ⊥ = 0 := by
  simp [sub5, hg.bot, ValLattice.val_bot]

private theorem mul_sub_top_le (hg : BotEqZeroAbs_leLe R g) {n : ℕ} {S : Fin n → L} (hS : Antitone S) (w : Fin n → ℝ≥0) (c : ℝ≥0) :
    ∃ V, c * sub5 R g V ⊤ ≤ ∑ i, w i * sub5 R g V (S i) := by
  by_cases h : ∃ k, (c : ℝ) ≤ ∑ i ∈ Finset.Iic k, (w i : ℝ)
  · obtain ⟨k, hk, x2⟩ := (wellFounded_lt (α := Fin n)).has_min {k | (c : ℝ) ≤ ∑ i ∈ Finset.Iic k, (w i : ℝ)} h
    have low : ∑ i ∈ Finset.Iio k, (w i : ℝ) ≤ c := by
      rcases (Finset.Iio k).eq_empty_or_nonempty with e | ne
      · simp [e]
      · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ id ne
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_Iic.2 (hmax i hi))
          fun i _ _ => (w i).coe_nonneg) (le_of_not_ge fun hc => x2 m hc (Finset.mem_Iio.1 hm))
    have nonneg : ∀ i, k ≤ i → 0 ≤ sub5 R g (S k) (S i) := fun i hi =>
      (hg.sub_bot_eq_zero (S k)).ge.trans (hg.sub_le_sub3 bot_le (hS hi))
    have top_le : ∀ i, i ≤ k → sub5 R g (S k) ⊤ ≤ sub5 R g (S k) (S i) := fun i hi =>
      hg.sub_le_sub5 le_top (hS hi)
    rw [mem_ofPred_eq, ← Finset.Iio_insert, Finset.sum_insert (by simp)] at hk
    refine ⟨S k, le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.Iic k))
      fun i _ hi => mul_nonneg (w i).coe_nonneg (nonneg i (le_of_not_ge (by simpa using hi))))⟩
    have h₁ : (∑ i ∈ Finset.Iio k, (w i : ℝ)) * sub5 R g (S k) ⊤ ≤
        ∑ i ∈ Finset.Iio k, w i * sub5 R g (S k) (S i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (top_le i (Finset.mem_Iio.1 hi).le) (w i).coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (top_le k le_rfl) (sub_nonneg.2 low)
    have h₃ := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.2 hk) (nonneg k le_rfl)
    rw [← Finset.Iio_insert, Finset.sum_insert (by simp)]
    linarith
  · have hsum : ∑ i, (w i : ℝ) ≤ c := by
      rcases n with _ | n
      · simp
      · simpa using le_of_not_ge fun hc => h ⟨⊤, hc⟩
    have nonpos : sub5 R g ⊥ ⊤ ≤ 0 := (hg.sub_le_sub5 le_top le_rfl).trans (hg.sub_bot_eq_zero ⊥).le
    refine ⟨⊥, (mul_le_mul_of_nonpos_right hsum nonpos).trans ?_⟩
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg.sub_le_sub5 le_top bot_le) (w i).coe_nonneg

theorem bound (hg : BotEqZeroAbs_leLe R g) (hR : 0 ≤ R) (hm : totalOf L = 1) {n : ℕ} {S : Fin n → L} (hS : Antitone S)
    (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : RFiltration L) (hx : ∀ z, inner_ z x = ∑ i, w i * inner_ z (indic (S i)) - c * z.average) :
    ∑ i, w i * g (S i) - c * g ⊤ ≤ 3 * R * nrm x := by
  obtain ⟨V, hV⟩ := hg.mul_sub_top_le hS w c
  have field34 : ∀ U : L, |inner_ (indic U) x| ≤ nrm x := fun U => by
    refine (abs_inner__abs_le_nrm_mul_nrm _ _).trans (mul_le_of_le_one_left (zero_le_nrm x) ?_)
    rw [← sq_le_one_iff₀ (zero_le_nrm _), nrm_indic_pow_eq, ← hm]
    exact le_totalOf2 U
  have h₁ := mul_le_mul_of_nonneg_left (_root_.abs_le.1 (field34 V)).2 hR
  have h₂ := mul_le_mul_of_nonneg_left (_root_.abs_le.1 (field34 ⊤)).1 hR
  simp only [hx, inner__indic_eq, indic_average_eq, top_inf_eq, mul_sub, Finset.mul_sum] at h₁ h₂
  simp only [sub5, inf_top_eq, mul_sub, Finset.sum_sub_distrib] at hV
  have e₁ : ∑ i, (w i : ℝ) * (2 * R * val (V ⊓ S i)) = 2 * ∑ i, R * (w i * val (V ⊓ S i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e₂ : ∑ i, (w i : ℝ) * (R * val (S i)) = ∑ i, R * (w i * val (S i)) :=
    Finset.sum_congr rfl fun i _ => by ring
  linarith

theorem stepSub2 (hg : BotEqZeroAbs_leLe R g) {h : RFiltration L} (htop : g ⊤ ≤ inner_ (indic ⊤) h)
    (h6 : ∀ a, inner_ (indic (h.step a)) h ≤ g (h.step a)) : StepSubEq h R := by
  refine ⟨?_, fun a ha => ValLattice.eq_bot10 ?_⟩
  · rw [h.left, eq_top_iff]
    refine le_iInf₂ fun a ha => (ValLattice.eq_top8 ?_).ge
    have h₁ := inner__indic_top_sub h a
    have h₂ := (_root_.abs_le.1 (hg.abs_le (le_top : h.step a ≤ ⊤))).1
    have h₃ : 0 ≤ (a + R) * (totalOf L - val (h.step a)) := by
      rw [totalOf] at *
      linarith [h6 a]
    exact sub_nonpos.1 (nonpos_of_mul_nonneg_right h₃ (by linarith [mem_Iio.1 ha]))
  · have h₁ := mul_step_le_inner_ h a
    have h₂ := (_root_.abs_le.1 (hg.abs_le (bot_le : ⊥ ≤ h.step a))).2
    rw [hg.bot, ValLattice.val_bot] at h₂
    have h₃ : (a - R) * val (h.step a) ≤ 0 := by linarith [h6 a]
    exact nonpos_of_mul_nonpos_right h₃ (sub_pos.2 ha)

end BotEqZeroAbs_leLe

end CoreLib.ModP
