module

public import Arithmetic.CoreLib.ModP.FinNrm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal NNRat BigOperators
noncomputable section
namespace CoreLib.ModP.AbcSetup
open MetricCone Convexity ProjLine VecImpCovec
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} {G P Q R Y : VecImpCovec a}

theorem lt_and_ge_zero {x y : ℝ≥0} (h : x < y) : ∃ r : ℚ≥0, x < r ∧ (r : ℝ≥0) < y := by
  obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have h₀ : 0 ≤ r := by exact_mod_cast x.2.trans h₁.le
  lift r to ℚ≥0 using h₀
  exact ⟨r, by exact_mod_cast h₁, by exact_mod_cast h₂⟩

def VecImpGeZero (P R : VecImpCovec a) (θ σ : ℝ≥0) : Prop :=
  ∀ (G : VecImpCovec a) (c : ℝ≥0), Le G (c • R) → ZeroAndZero P G → θ * eq63 P G ≤ σ * eq63 R G

theorem VecImpGeZero.mono {θ σ θ' σ' : ℝ≥0} (h : VecImpGeZero P R θ σ) (hθ : θ' ≤ θ) (hσ : σ ≤ σ') : VecImpGeZero P R θ' σ' :=
  fun G c hG hP => calc
    (θ' : ℝ) * eq63 P G ≤ θ * eq63 P G := mul_le_mul_of_nonneg_right hθ hP.zero_le58
    _ ≤ σ * eq63 R G := h G c hG hP
    _ ≤ σ' * eq63 R G := mul_le_mul_of_nonneg_right hσ (zeroAnd4 hG).symm.zero_le58

def IsSaturated (P R : VecImpCovec a) : Prop :=
  ∀ s t : ℚ≥0, ∃ Y Q : VecImpCovec a, Eq4 ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ CompatEqSection Y Q ∧ ZeroAndZero P Q ∧ ZeroAndZero R Q

variable [IsAlgClosed K] (hM : M.totalOf = 1)
include hM

theorem vecImp (hR : R.NrmStarOne) (hP : P.NrmStarOne) (h : ZeroAndZero P R) {θ σ : ℝ≥0}
    (hle : Le (θ • P) R) (h₁ : θ ≤ σ) (h₂ : 2 ≤ σ + p * θ) : VecImpGeZero P R θ σ := fun G c hG hPG => by
  have h8 := (zeroAnd4 hG).symm
  have hr := h8.zero_le58
  have x2 := sub_one_mul_div hM hR hP h hG
  have h9 := subInner_le_subInner_add (h.smul (θ * 2) 2) (R.zeroAnd13.smul 2 (θ * ((p : ℝ≥0) + 1)))
    (h.smul (θ * 2) (θ * ((p : ℝ≥0) + 1))) G
  rw [subInner_smul_eq_abs h8, ← VecImpCovec.smul_eq_mul_smul, ← VecImpCovec.smul_eq_mul_smul, subInner_smul_eq_mul, VecImpCovec.smul_eq_mul_smul, mul_comm θ 2,
    ← VecImpCovec.smul_eq_mul_smul, subInner_smul_eq_mul, subInner_eq_subInner (θ • P), subInner_eq_sub_div hle (zeroAnd_smul hPG _) h8,
    smul_eq_mul10] at h9
  push_cast at h9
  have habs : |(2 : ℝ) - θ * (p + 1)| ≤ 2 * σ - 2 + θ * (p - 1) := by
    have h₁' : (θ : ℝ) ≤ σ := h₁
    have h₂' : (2 : ℝ) ≤ σ + p * θ := by exact_mod_cast h₂
    rw [abs_le]
    constructor <;> linarith
  have h₃ := mul_le_mul_of_nonneg_right habs hr
  have h₄ := mul_le_mul_of_nonneg_left x2 θ.2
  change (θ : ℝ) * _ ≤ (θ : ℝ) * _ at h₄
  linarith

theorem mul_sub_le_mul_sub {ε θ σ t : ℝ≥0} (h : ZeroAndZero P R) (hle : Le (θ • P) R) (hd : VecImpGeZero P R θ σ)
    (hY : Eq4 ((ε * θ) • P) (t • R) Y) (hQ : CompatEqSection Y Q) (hPQ : ZeroAndZero P Q) (z1 : ZeroAndZero R Q) :
    θ * (eq63 Q P - eq63 Y P) ≤ σ * (eq63 Q R - eq63 Y R) := by
  have z2 : ZeroAndZero Y P := hY.zeroAnd11 (zeroAnd_smul P.zeroAnd13 _) (zeroAnd_smul h.symm _)
  have z3 : ZeroAndZero Y R := hY.zeroAnd11 (zeroAnd_smul h _) (zeroAnd_smul R.zeroAnd13 _)
  obtain ⟨⟨G, hG⟩, x2⟩ := hQ.le hM
  have z4 : ZeroAndZero G P := hG.zeroAnd14 z2 hPQ.symm
  have z5 : ZeroAndZero G R := hG.zeroAnd14 z3 z1.symm
  have h₁ : Le Y ((ε + t) • R) := add_le_pow_add_one2 hY (smul_add_smul R ε t) (by simpa only [VecImpCovec.smul_eq_mul_smul] using hle.smul ε)
  have h₂ : Le G ((p : ℝ≥0) • Y) := (aux148 hG.symm).trans x2 (zeroAnd_smul2 hG.1.symm _)
  have h₃ : Le G (((p : ℝ≥0) * (ε + t)) • R) :=
    h₂.trans (by simpa only [VecImpCovec.smul_eq_mul_smul] using h₁.smul p) (zeroAnd_smul2 z5 _)
  have h₄ := hd G _ h₃ z4.symm
  rw [hG.eq63 z2 z4, hG.eq63 z3 z5, eq535 G, eq535 G]
  simpa only [add_sub_cancel_left] using h₄

theorem mul_sub_one_mul_subInner_smul_le {ε θ σ t : ℝ≥0} (hR : R.NrmStarOne) (h : ZeroAndZero P R) (hle : Le (θ • P) R) (hd : VecImpGeZero P R θ σ)
    (hε : 0 < ε) (ht : ε * σ + t = 1) (hY : Eq4 ((ε * θ) • P) (t • R) Y) (hQ : CompatEqSection Y Q) (hPQ : ZeroAndZero P Q)
    (z1 : ZeroAndZero R Q) : 2 * (p - 1) * subInner_One (θ • P) (σ • R) R ≤ (p - 1) * (σ * eq63 R R - θ * eq63 P R) +
      ε * ((2 + (p + 1) / 2) * (σ ^ 2 * eq63 R R - 2 * σ * θ * eq63 P R + θ ^ 2 * eq63 P P)) := by
  have z2 : ZeroAndZero Y P := hY.zeroAnd11 (zeroAnd_smul P.zeroAnd13 _) (zeroAnd_smul h.symm _)
  have z3 : ZeroAndZero Y R := hY.zeroAnd11 (zeroAnd_smul h _) (zeroAnd_smul R.zeroAnd13 _)
  have ht' : (t : ℝ) = 1 - ε * σ := by
    have : (ε : ℝ) * σ + t = 1 := by exact_mod_cast ht
    linarith
  have e : ∀ Z, ZeroAndZero P Z → ZeroAndZero R Z → eq63 Y Z = ε * θ * eq63 P Z + (1 - ε * σ) * eq63 R Z := fun Z hP hR => by
    rw [hY.eq63 (zeroAnd_smul hP _) (zeroAnd_smul hR _), smul_eq_mul10, smul_eq_mul10, ht', NNReal.coe_mul]
  have hN : subInner_One Y R R = ε * subInner_One (θ • P) (σ • R) R := by
    have hsum := smul_add_smul R (ε * σ) t
    rw [ht, VecImpCovec.one_ge_zero_smul] at hsum
    rw [subInner_eq_subInner2 hY hsum (h.smul _ _), ← VecImpCovec.smul_eq_mul_smul, ← VecImpCovec.smul_eq_mul_smul, subInner_smul_eq_mul]
  have h₁ := mul_sub_le_mul_sub hM h hle hd hY hQ hPQ z1
  have h₂ := pow_le_pow_sub_mul_add_one hR z3
  have h₃ : R.S ^ 2 ≤ field32 R Q ^ 2 := pow_le_pow_left₀ (zero_le_nrm _) (le_field2 hM R hQ.field124) 2
  rw [hQ.eq, field_pow_eq_add hQ.compat, mul_pow, dist_pow_eq_div z3, hN, ← eq519] at h₂
  rw [field_pow_eq_add z1, ← eq519] at h₃
  rw [e Y z2.symm z3.symm, eq535 P Y, eq535 R Y, e Q hPQ z1] at h₂
  rw [eq535 Q, eq535 Q] at h₁
  rw [e P P.zeroAnd13 h.symm, e R h R.zeroAnd13, eq535 R P] at h₁ h₂
  have hk : (0 : ℝ) < (p + 1) * ε := by positivity
  refine le_of_mul_le_mul_left ?_ hk
  have h₄ := mul_le_mul_of_nonneg_left h₁ hk.le
  linarith

theorem ge_zero_smul_ge {θ σ : ℚ≥0} (hR : R.NrmStarOne) (h : ZeroAndZero P R) (sat : IsSaturated P R) (hle : Le ((θ : ℝ≥0) • P) R)
    (hd : VecImpGeZero P R θ σ) : Le ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) := by
  refine aux415 hle (h.smul _ _) (zeroAnd_smul R.zeroAnd13 _) ?_
  have hp : (0 : ℝ) < p - 1 := by linarith [le59 (p := p)]
  rw [subInner_eq_subInner, smul_eq_mul10, smul_eq_mul10, le_div_iff₀ two_pos]
  refine le_of_mul_le_mul_left ?_ hp
  set D : ℝ := (2 + (p + 1) / 2) * (((σ : ℝ≥0) : ℝ) ^ 2 * eq63 R R - 2 * (σ : ℝ≥0) * (θ : ℝ≥0) * eq63 P R +
    ((θ : ℝ≥0) : ℝ) ^ 2 * eq63 P P) with hD
  have hlim : Tendsto (fun n : ℕ => (p - 1) * ((σ : ℝ≥0) * eq63 R R - (θ : ℝ≥0) * eq63 P R) + 1 / ((n : ℝ) + 1) * D)
      atTop (𝓝 ((p - 1) * ((σ : ℝ≥0) * eq63 R R - (θ : ℝ≥0) * eq63 P R))) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const D).const_add _
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop ⌈σ⌉₊] with n hn
  have hε : 1 / ((n : ℚ≥0) + 1) * σ ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (Nat.ceil_le.1 hn).trans le_self_add
  obtain ⟨Y, Q, hY, hQ, hPQ, z1⟩ := sat (1 / ((n : ℚ≥0) + 1) * θ) (1 - 1 / ((n : ℚ≥0) + 1) * σ)
  rw [NNRat.cast_mul] at hY
  have h₁ := mul_sub_one_mul_subInner_smul_le hM hR h hle hd (by positivity) (by exact_mod_cast add_tsub_cancel_of_le hε) hY hQ hPQ z1
  rw [← hD] at h₁
  have h₂ : (((1 / ((n : ℚ≥0) + 1) : ℚ≥0) : ℝ≥0) : ℝ) = 1 / ((n : ℝ) + 1) := by simp
  rw [h₂] at h₁
  linarith

theorem smul4 (hR : R.NrmStarOne) (hP : P.NrmStarOne) (h : ZeroAndZero P R) (sat : IsSaturated P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (h6 : θ < 1) (hle : Le (θ • P) R) : ∃ θ' > θ, Le (θ' • P) R := by
  have h0 : θ ≠ 0 := by rintro rfl; simp at hθ
  have h2 : 2 - p * θ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub_def, max_lt_iff]
    have : (1 : ℝ) < p * θ := by exact_mod_cast hθ
    exact ⟨by push_cast; linarith, by simp⟩
  obtain ⟨σ, hσ, hσ'⟩ := lt_and_ge_zero (max_lt h6 h2)
  rw [max_lt_iff] at hσ
  have h8 : (σ : ℝ≥0) ≠ 0 := (pos_of_gt hσ.1).ne'
  obtain ⟨τ, hτ, hτ'⟩ := lt_and_ge_zero (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hσ')
  have hd : VecImpGeZero P R τ σ :=
    (vecImp hM hR hP h hle hσ.1.le (tsub_le_iff_right.1 hσ.2.le)).mono hτ'.le le_rfl
  have h₁ := (ge_zero_smul_ge hM hR h sat ((smul12 P hτ'.le).trans hle (zeroAnd_smul h _)) hd).smul (σ : ℝ≥0)⁻¹
  rw [inv_smul_eq2 h8, VecImpCovec.smul_eq_mul_smul] at h₁
  exact ⟨_, (lt_inv_mul_iff₀ (pos_iff_ne_zero.2 h8)).2 hτ, h₁⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM in
theorem smul5 (h : ZeroAndZero P R) {u : ℕ → ℝ≥0} {θ : ℝ≥0} (hu : Tendsto u atTop (𝓝 θ))
    (hle : ∀ n, Le (u n • P) R) : Le (θ • P) R := by
  have hc : ∀ z : M.F, Tendsto (fun n => u n • z) atTop (𝓝 (θ • z)) := fun z =>
    (MetricCone.continuous_ge_zero_eq_gt_one_smul.tendsto (θ, z)).comp (hu.prodMk_nhds tendsto_const_nhds)
  exact Le.aux332 (Y := fun _ => R) hle (fun _ _ => P.zeroAnd13.smul _ _) (fun _ _ => zeroAnd_smul h _)
    (fun _ _ => R.zeroAnd13) ⟨hc _, hc _⟩ ⟨tendsto_const_nhds, tendsto_const_nhds⟩

theorem aux188 (hR : R.NrmStarOne) (hP : P.NrmStarOne) (h : ZeroAndZero P R) (sat : IsSaturated P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R := by
  have down : ∀ {s t : ℝ≥0}, s ≤ t → Le (t • P) R → Le (s • P) R := fun hst ht =>
    (smul12 P hst).trans ht (zeroAnd_smul h _)
  set A : Set ℝ≥0 := {t | t ≤ 1 ∧ Le (t • P) R}
  have b1 : BddAbove A := ⟨1, fun t ht => ht.1⟩
  have hmem : ∀ {t : ℝ≥0}, Le (t • P) R → min t 1 ∈ A := fun ht => ⟨min_le_right _ _, down (min_le_left _ _) ht⟩
  obtain ⟨u, -, hu, x2⟩ := exists_seq_tendsto_sSup ⟨_, hmem hle⟩ b1
  have hsup : Le (sSup A • P) R := smul5 h hu fun n => (x2 n).2
  by_cases h1 : 1 ≤ sSup A
  · simpa only [VecImpCovec.one_ge_zero_smul] using down h1 hsup
  rw [not_le] at h1
  have h8 : θ ≤ sSup A := (min_le_iff.1 (le_csSup b1 (hmem hle))).resolve_right h1.not_ge
  obtain ⟨θ', h6, hle'⟩ := smul4 hM hR hP h sat (hθ.trans_le (by gcongr)) h1 hsup
  exact absurd (le_csSup b1 (hmem hle')) (lt_min h6 h1).not_ge

end CoreLib.ModP.AbcSetup
