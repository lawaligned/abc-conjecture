import Arithmetic.ExplicitBounds.NSGlobalSystemDegree.SubLogMul
import Arithmetic.ExplicitBounds.NSAverageEqAverage.AverageEqAverage
import Arithmetic.CoreLib.ProjLine.TheoremImpStep
import Arithmetic.CoreLib.StepEqStep.StepEqDivMul
import Arithmetic.CoreLib.RFiltration.SmulAverageEqSmul
import Arithmetic.CoreLib.Convexity.DistZeroPow

open scoped NNReal
open Filter Topology
noncomputable section
namespace ExplicitBounds2.NSGlobalSystemDegree
open CoreLib CoreLib.GlobalSystem MetricCone Convexity ExplicitBounds2.NSAverageEqAverage

private theorem pow_le_mul {r c N a b D d : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hN : 1 ≤ N) (h6 : c ≤ N * r ^ 2) (ha0 : 0 ≤ a) (ha : a ≤ r) (h9 : 0 ≤ b)
    (hb : b ≤ (N - 1) * r) (hD : N * r ^ 2 - c ≤ r * D)
    (hcmp : d ^ 2 ≤ (1 - 1 / N) * a ^ 2 + 1 / N * b ^ 2 - 1 / N * (1 - 1 / N) * D ^ 2) :
    d ^ 2 ≤ 2 * c := by
  have h8 : 0 < N := by linarith
  have h10 : 0 ≤ 1 / N := by positivity
  have hs : 0 ≤ 1 - 1 / N := by rw [sub_nonneg, div_le_one h8]; exact hN
  have h11 : N * r - c / r ≤ D := by
    have h : N * r - D ≤ c / r := by rw [le_div_iff₀ hr]; nlinarith
    linarith
  have h14 : 0 ≤ N * r - c / r := by rw [sub_nonneg, div_le_iff₀ hr]; nlinarith
  have x2 := pow_le_pow_left₀ h14 h11 2
  have x3 := pow_le_pow_left₀ ha0 ha 2
  have hb2 := pow_le_pow_left₀ h9 hb 2
  have key : (1 - 1 / N) * r ^ 2 + 1 / N * ((N - 1) * r) ^ 2
      - 1 / N * (1 - 1 / N) * (N * r - c / r) ^ 2 =
        (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    field_simp
    ring
  have hq : 0 ≤ 1 / N * (c ^ 2 / r ^ 2) := by positivity
  have h1 := mul_le_mul_of_nonneg_left x3 hs
  have h2 := mul_le_mul_of_nonneg_left hb2 h10
  have h3 := mul_le_mul_of_nonneg_left x2 (mul_nonneg h10 hs)
  have h4 : (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) ≤ (1 - 1 / N) * (2 * c) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  nlinarith

private theorem mul_le_mul_pow {W B I T N : ℝ} (hN : 0 < N)
    (h : B ^ 2 = (N * W) ^ 2 + T ^ 2 + 2 * (N * I)) : W * B ≤ N * W ^ 2 + I + T ^ 2 / (2 * N) := by
  refine le_of_mul_le_mul_left ?_ hN
  have e : N * (T ^ 2 / (2 * N)) = T ^ 2 / 2 := by field_simp
  rw [mul_add, mul_add, e]
  nlinarith [sq_nonneg (N * W - B)]

section Place2

variable {𝔏 : Type} [ValLattice 𝔏] (v : Place2 𝔏)

private theorem aux429 (y : RFiltration 𝔏) (n n' : v.T.toSubUnitFintype.X) :
    |v.b y n - v.b y n'| ≤ nrm y.average2 * dist n n' :=
  (v.of_dist_le y y).2.2.1.abs_field_sub_field n n'

private theorem dist_le_nrm_average (x Θ : RFiltration 𝔏) : dist (v.eq55 (x ⊞₂ Θ)) (v.eq55 x) ≤ nrm Θ.average2 := by
  refine (v.of_dist_le _ _).1.trans_eq ?_
  rw [← average_eq_average6, dist_comm, dist_eq_nrm2]

private theorem add_inner__average_sub (x Θ T : RFiltration 𝔏) :
    v.b T (v.eq55 x) + inner_ T.average2 Θ.average2 - nrm T.average2 * √(2 * (v.b Θ (v.eq55 x) - inner_ x.average2 Θ.average2)) ≤
      v.b T (v.eq55 (x ⊞₂ Θ)) := by
  set r := nrm Θ.average2 with h9
  set c := v.b Θ (v.eq55 x) - inner_ x.average2 Θ.average2
  have hc : 0 ≤ c := by
    have := (v.dist_pow_le_dist_of_inner__average Θ x).1
    rw [inner__eq_inner_] at this
    linarith
  have h10 : 0 ≤ nrm T.average2 := dist_nonneg
  have h11 := dist_le_nrm_average v x Θ
  have h14 := aux429 v T (v.eq55 (x ⊞₂ Θ)) (v.eq55 x)
  have h15 := abs_inner__abs_le_nrm_mul_nrm T.average2 Θ.average2
  rw [← h9] at h11 h15
  rcases (show (0 : ℝ) ≤ r from dist_nonneg).eq_or_lt with hr0 | hr
  ·
    rw [← hr0] at h11 h15
    rw [le_antisymm h11 dist_nonneg, mul_zero] at h14
    rw [mul_zero] at h15
    have := abs_le.1 h14
    have := abs_le.1 h15
    have : 0 ≤ nrm T.average2 * √(2 * c) := mul_nonneg h10 (Real.sqrt_nonneg _)
    linarith
  set K := v.b T (v.eq55 x) - inner_ T.average2 x.average2
  have bound : ∀ N : ℕ, 1 ≤ (N : ℝ) → c ≤ N * r ^ 2 →
      v.b T (v.eq55 x) + inner_ T.average2 Θ.average2 - nrm T.average2 * √(2 * c) - K / N ≤ v.b T (v.eq55 (x ⊞₂ Θ)) := by
    intro N hN h6
    have h8 : (0 : ℝ) < N := by linarith
    set p₀ := v.eq55 x
    set p₁ := v.eq55 (x ⊞₂ Θ)
    set x2 := v.eq55 (x ⊞₂ (N : ℝ≥0) • Θ)
    have h16 : (x ⊞₂ (N : ℝ≥0) • Θ).average2 = x.average2 ⊞₂ (N : ℝ≥0) • Θ.average2 := by
      rw [← average_eq_average6, RFiltration.smul_average_eq_smul]
    have ht : (1 / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one h8]; exact hN⟩
    set m := geodPt p₀ x2 (1 / N)
    have h17 : dist p₁ x2 ≤ (N - 1) * r := by
      refine (v.of_dist_le _ _).1.trans ?_
      rw [h16, ← average_eq_average6]
      refine (dist_dist2 _ _ _ _).trans ?_
      have fn201 : dist Θ.average2 ((N : ℝ≥0) • Θ.average2) = nrm Θ.average2 * ((N : ℝ) - 1) := by
        have h := distEq_ge_zero_eq_gt_smul_nrm Θ.average2 1 (N : ℝ≥0)
        simp only [one_smul, NNReal.coe_one, NNReal.coe_natCast] at h
        rw [h, abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [dist_self, zero_add, fn201, mul_comm]
    have h18 : inner_ Θ.average2 x.average2 + N * r ^ 2 ≤ v.b Θ x2 := by
      refine le_trans ?_ (v.dist_pow_le_dist_of_inner__average Θ _).1
      rw [h16]
      refine le_trans ?_ (inner__add_inner__inner_ _ _ _)
      rw [inner__smul_eq_mul_inner_2, inner__eq_nrm_pow2, NNReal.coe_natCast]
    have h19 : N * r ^ 2 - c ≤ r * dist p₀ x2 := by
      have := abs_le.1 (aux429 v Θ x2 p₀)
      rw [inner__eq_inner_] at h18
      rw [dist_comm]
      linarith
    have hm : dist p₁ m ≤ √(2 * c) := Real.le_sqrt_of_sq_le <|
      pow_le_mul hr hc hN h6 dist_nonneg h11 dist_nonneg h17 h19
        (dist_geodPt_pow_le_one_sub_mul p₀ x2 p₁ ht)
    have x3 := v.memIcc T p₀ x2 (1 / N) ht
    have h20 : inner_ T.average2 x.average2 + N * inner_ T.average2 Θ.average2 ≤ v.b T x2 := by
      refine le_trans ?_ (v.dist_pow_le_dist_of_inner__average T _).1
      rw [h16]
      refine le_trans ?_ (inner__add_inner__inner_ _ _ _)
      rw [inner__smul_eq_mul_inner_2, NNReal.coe_natCast]
    have hlip := abs_le.1 (aux429 v T m p₁)
    have h22 : nrm T.average2 * dist m p₁ ≤ nrm T.average2 * √(2 * c) := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_left hm h10
    have h24 := mul_le_mul_of_nonneg_left h20 ht.1
    have e1 : 1 / N * (inner_ T.average2 x.average2 + N * inner_ T.average2 Θ.average2) =
        inner_ T.average2 x.average2 / N + inner_ T.average2 Θ.average2 := by
      field_simp
    have e2 : K / N = 1 / N * v.b T p₀ - inner_ T.average2 x.average2 / N := by simp only [K]; ring
    rw [e1] at h24
    rw [e2]
    linarith
  have lim : Tendsto (fun N : ℕ ↦ v.b T (v.eq55 x) + inner_ T.average2 Θ.average2 - nrm T.average2 * √(2 * c) - K / N)
      atTop (𝓝 (v.b T (v.eq55 x) + inner_ T.average2 Θ.average2 - nrm T.average2 * √(2 * c))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  refine le_of_tendsto lim ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (c / r ^ 2))
  refine eventually_atTop.2 ⟨N₀, fun N hN ↦ ?_⟩
  have hN' : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  refine bound N (by linarith [le_max_left 1 (c / r ^ 2)]) ?_
  have h := (le_max_right 1 (c / r ^ 2)).trans (hN₀.trans hN')
  rwa [div_le_iff₀ (by positivity)] at h

end Place2

theorem globalSystem57 : GlobalSystemPrimesAdd := fun A q x Θ T ↦ add_inner__average_sub (A.pl q) x Θ T

theorem globalSystem65 : GlobalSystemDegreeFnPrimesGeZero := by
  intro A d q w Θ R N m prodFinAdd x2 hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.pl q).fn269 ((A.pl q).eq55 (m • w)) = 0 :=
    ((A.pl q).of_dist_le (m • w) (m • w)).2.1
  have h9 : StepEqStep ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) :=
    stepEq_one_iff_integralIn.2 (by simpa using hw.smul N)
  have mΘ : StepEqStep Θ 1 ((N * R : ℕ) : ℝ) :=
    (stepEq_one_iff_integralIn.2 hΘ).stepEq2 (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := d.add_sub_along_le one_pos (prodFinAdd.smul _) x2 h9 mΘ q _ hvol
  have h1 := ((A.pl q).dist_pow_le_dist_of_inner__average ((N : ℝ≥0) • w) (m • w)).1
  rw [RFiltration.smul_average_eq_smul, RFiltration.smul_average_eq_smul, inner__smul_eq_inner_, inner__eq_nrm_pow2] at h1
  have h2 := (abs_le.1 ((A.pl q).abs_le_mul_dist ((N : ℝ≥0) • w ⊞₂ Θ) ((A.pl q).eq55 (m • w)))).2
  rw [(A.pl q).dist_eq_nrm_average, RFiltration.smul_average_eq_smul, nrm_smul_eq_mul_nrm] at h2
  have h3 := (A.pl q).smulEq m 0 Θ ((A.pl q).eq55 (m • w))
  rw [RFiltration.aux_zero_eq2] at h3
  have hsq := nrm_pow_eq_nrm_pow_add_nrm ((N : ℝ≥0) • w.average2) Θ.average2
  rw [← RFiltration.smul_average_eq_smul, average_eq_average6, RFiltration.smul_average_eq_smul, nrm_smul_eq_mul_nrm, inner__smul_eq_mul_inner_] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have x3 := mul_le_mul_pow (W := nrm w.average2) (B := nrm ((N : ℝ≥0) • w ⊞₂ Θ).average2)
    (I := inner_ w.average2 Θ.average2) (T := nrm Θ.average2) hN' hsq
  unfold fn223
  rw [h3, RFiltration.smul_average_eq_smul, RFiltration.smul_average_eq_smul, inner__smul_eq_inner_]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.pl q).b Θ ((A.pl q).eq55 (m • w)) ≤ A.along q ((N : ℝ≥0) • w) Θ
      + m * nrm w.average2 * nrm ((N : ℝ≥0) • w ⊞₂ Θ).average2 - N * m * nrm w.average2 ^ 2 := by
    nlinarith
  have x4 := mul_le_mul_of_nonneg_left x3 (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * nrm Θ.average2 ^ 2 / (2 * N)) = m * m * (nrm Θ.average2 ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end ExplicitBounds2.NSGlobalSystemDegree
