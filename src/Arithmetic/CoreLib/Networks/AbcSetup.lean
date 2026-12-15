module

public import Arithmetic.CoreLib.Networks.HalfPerimeterEqMulRange
import Arithmetic.CoreLib.Networks.IntegralAddAbsDirProj

@[expose] public section

open Finset Filter Topology Bornology
noncomputable section
namespace CoreLib.Networks.NSAbcSetup
variable {K K' : Set Plane} {p : Plane}

theorem mul_lt_mul (h : K' ⊆ K) (h6 : K'.Nonempty) (hK : IsBounded K) {θ : ℝ}
    (hθ : fn191 K' θ < fn191 K θ) : mul6 K' < mul6 K := by
  have hper : Function.Periodic (fun θ => fn191 K θ - fn191 K' θ) (2 * Real.pi) :=
    (NSAbsDirProj.periodic_mul K).sub (NSAbsDirProj.periodic_mul K')
  obtain ⟨φ, hφ, heq⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.two_pi_pos
    (continuous7 (hK.subset h)).continuousOn (continuous7 hK).continuousOn
    (fun θ _ => NSAbsDirProj.le264 h h6 hK θ) ⟨φ, Set.Ico_subset_Icc_self hφ, by linarith⟩
  unfold mul6
  linarith

def AbcSetup (K : Set Plane) (p : Plane) : Prop :=
  p ∈ K ∧ ∃ ρ θ η : ℝ, 0 ≤ ρ ∧ 0 < η ∧ ∀ q ∈ K, ρ * dirProj θ q + η * dist q p ^ 2 ≤ ρ * dirProj θ p

theorem AbcSetup.mul_ball_lt_mul (hp : AbcSetup K p) (hK : IsBounded K) {r : ℝ} (hr : 0 < r)
    (h6 : (K \ Metric.ball p r).Nonempty) : mul6 (K \ Metric.ball p r) < mul6 K := by
  obtain ⟨h10, ρ, θ, η, hρ, hη, hmax⟩ := hp
  have h11 : ∀ q ∈ K \ Metric.ball p r, ρ * dirProj θ q + η * r ^ 2 ≤ ρ * dirProj θ p := fun q hq => by
    have hd : r ≤ dist q p := not_lt.1 hq.2
    have : η * r ^ 2 ≤ η * dist q p ^ 2 := by gcongr
    linarith [hmax q hq.1]
  have h8 : 0 < η * r ^ 2 := by positivity
  have h14 : 0 < ρ := by
    refine hρ.lt_of_ne ?_
    rintro rfl
    obtain ⟨q, hq⟩ := h6
    linarith [h11 q hq]
  refine mul_lt_mul Set.sdiff_subset h6 hK (θ := θ) ?_
  have hle : fn191 (K \ Metric.ball p r) θ ≤ dirProj θ p - η * r ^ 2 / ρ := NSAbsDirProj.le206 h6 fun q hq => by
    rw [le_sub_iff_add_le', ← le_sub_iff_add_le, div_le_iff₀ h14]
    linarith [h11 q hq]
  linarith [NSAbsDirProj.dirProj_le hK h10 θ, div_pos h8 h14]

private theorem zero_le_and_plane (a b : ℝ) : ∃ ρ θ : ℝ, 0 ≤ ρ ∧ ∀ q : Plane, ρ * dirProj θ q = a * q 0 + b * q 1 := by
  let z : ℂ := ⟨a, b⟩
  refine ⟨‖z‖, z.arg, norm_nonneg z, fun q => ?_⟩
  have h1 : ‖z‖ * Real.cos z.arg = a := Complex.norm_mul_cos_arg z
  have h2 : ‖z‖ * Real.sin z.arg = b := Complex.norm_mul_sin_arg z
  rw [dirProj]
  linear_combination q 0 * h1 + q 1 * h2

private theorem abcSetup (hp : p ∈ K) {θ η : ℝ} (hη : 0 < η)
    (h : ∀ q ∈ K, dirProj θ q + η * ‖q‖ ^ 2 ≤ dirProj θ p + η * ‖p‖ ^ 2) : AbcSetup K p := by
  obtain ⟨ρ, φ, hρ, hφ⟩ := zero_le_and_plane (Real.cos θ + 2 * η * p 0) (Real.sin θ + 2 * η * p 1)
  refine ⟨hp, ρ, φ, η, hρ, hη, fun q hq => ?_⟩
  have hq' := h q hq
  rw [NSAbsDirProj.norm_pow_eq_zero, NSAbsDirProj.norm_pow_eq_zero, dirProj, dirProj] at hq'
  rw [hφ, hφ, dist_eq_norm, NSAbsDirProj.norm_pow_eq_zero, PiLp.sub_apply, PiLp.sub_apply]
  linarith

theorem nonempty_and_mem_abcSetup (hK : IsCompact K) (h6 : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset Plane, P.Nonempty ∧ (∀ p ∈ P, AbcSetup K p) ∧ mul6 K - ε ≤ mul6 P := by
  obtain ⟨R, x2, hR⟩ := hK.isBounded.exists_pos_norm_le
  have hπ := Real.pi_pos
  set δ := ε / 2 / Real.pi with hδ
  have h10 : 0 < δ := by positivity
  have hη : 0 < δ / R ^ 2 := by positivity
  have hmax : ∀ θ, ∃ p, AbcSetup K p ∧ fn191 K θ ≤ dirProj θ p + δ := fun θ => by
    have hc : Continuous fun q : Plane => dirProj θ q + δ / R ^ 2 * ‖q‖ ^ 2 :=
      (NSAbsDirProj.continuous_dirProj θ).fun_add (by fun_prop)
    obtain ⟨p, hp, x3⟩ := hK.exists_isMaxOn h6 hc.continuousOn
    refine ⟨p, abcSetup hp hη x3, NSAbsDirProj.le206 h6 fun q hq => ?_⟩
    have h1 : dirProj θ q + δ / R ^ 2 * ‖q‖ ^ 2 ≤ dirProj θ p + δ / R ^ 2 * ‖p‖ ^ 2 := x3 hq
    have h2 : δ / R ^ 2 * ‖p‖ ^ 2 ≤ δ / R ^ 2 * R ^ 2 := by gcongr; exact hR p hp
    have h3 : 0 ≤ δ / R ^ 2 * ‖q‖ ^ 2 := by positivity
    rw [div_mul_cancel₀ _ (by positivity)] at h2
    linarith
  have hE : IsBounded {p | AbcSetup K p} := hK.isBounded.subset fun p hp => hp.1
  have h9 : mul6 K ≤ mul6 {p | AbcSetup K p} + Real.pi * δ := NSAbsDirProj.mul_le_mul_add_mul hK.isBounded hE 0 δ fun θ => by
    obtain ⟨p, hp, hle⟩ := hmax θ
    rw [NSAbsDirProj.dirProj_zero_eq_zero]
    linarith [NSAbsDirProj.dirProj_le hE hp θ]
  obtain ⟨P, h11, hP, x4⟩ := nonempty_and_set_plane hE ⟨_, (hmax 0).choose_spec.1⟩ (half_pos hε)
  rw [hδ, mul_div_cancel₀ _ hπ.ne'] at h9
  exact ⟨P, h11, fun p hp => hP hp, by linarith⟩

variable {B : Type} [Fintype B]

structure R_posZeroLt (K : B → Set Plane) (ε : ℝ) (P : B → Finset Plane) (r γ₀ : ℝ) : Prop where
  r_pos : 0 < r
  zeroLt3 : 0 < γ₀
  mem : ∀ b, (P b : Set Plane) ⊆ K b
  point : ∀ b, (K b).Subsingleton → P b = ∅
  full : ∀ b, ¬(K b).Subsingleton → (P b).Nonempty ∧ mul6 (K b) - ε ≤ mul6 (P b)
  field16 : ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q
  out : ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty
  field32 : ∀ b, ∀ p ∈ P b, 2 * γ₀ ≤ mul6 (K b) - mul6 (K b \ Metric.ball p r)
  small : (∑ b, ((P b).card : ℝ)) * (Real.pi * r) ≤ ε

private theorem mul_le7 (c : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ≤ d := by
  have hc : Continuous fun r : ℝ => c * r := by fun_prop
  exact nhdsWithin_le_nhds (hc.continuousAt.eventually_le_const (by simpa using hd))

theorem rPos (K : B → Set Plane) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P r γ₀, R_posZeroLt K ε P r γ₀ := by
  classical
  choose P₀ h6 h10 h9 using fun b => nonempty_and_mem_abcSetup (hK b).2 (hK b).1 hε
  let P : B → Finset Plane := fun b => if (K b).Subsingleton then ∅ else P₀ b
  have hP : ∀ b, ∀ p ∈ P b, ¬(K b).Subsingleton ∧ AbcSetup (K b) p := fun b p hp => by
    by_cases hb : (K b).Subsingleton
    · simp [P, hb] at hp
    · exact ⟨hb, h10 b p (by simpa [P, hb] using hp)⟩
  have h11 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, ∀ q ∈ P b, p ≠ q → 2 * r ≤ dist p q := by
    simp only [eventually_all, eventually_all_finset]
    exact fun b p _ q _ hpq => mul_le7 2 (dist_pos.2 hpq)
  have hout : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, (K b \ Metric.ball p r).Nonempty := by
    simp only [eventually_all, eventually_all_finset]
    intro b p hp
    obtain ⟨q, hq, hqp⟩ := (Set.not_subsingleton_iff.1 (hP b p hp).1).exists_ne p
    filter_upwards [mul_le7 1 (dist_pos.2 hqp)] with r hr
    exact ⟨q, hq, by simpa using hr⟩
  obtain ⟨r, ⟨hr1, x2, x3⟩, hr⟩ := ((h11.and (hout.and
    (mul_le7 ((∑ b, ((P b).card : ℝ)) * Real.pi) hε))).and self_mem_nhdsWithin).exists
  have h8 : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ b, ∀ p ∈ P b, 2 * γ ≤ mul6 (K b) - mul6 (K b \ Metric.ball p r) := by
    simp only [eventually_all, eventually_all_finset]
    exact fun b p hp =>
      mul_le7 2 (sub_pos.2 ((hP b p hp).2.mul_ball_lt_mul (hK b).2.isBounded hr (x2 b p hp)))
  obtain ⟨γ₀, hγ, x4⟩ := (h8.and self_mem_nhdsWithin).exists
  refine ⟨P, r, γ₀, hr, x4, fun b p hp => (hP b p hp).2.1, fun b hb => ite_eq_left hb, fun b hb => ?_, hr1, x2, hγ,
    by rwa [← mul_assoc]⟩
  simp only [P, ite_eq_right hb]
  exact ⟨h6 b, h9 b⟩

theorem R_posZeroLt.nonempty_and_subset_and {K : B → Set Plane} {ε r γ₀ : ℝ} {P : B → Finset Plane} (h : R_posZeroLt K ε P r γ₀)
    (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b)) (S : B → Finset Plane) (hS : ∀ b, (S b : Set Plane) ⊆ K b) (b : B) :
    ∃ V : Finset Plane, V.Nonempty ∧ S b ⊆ V ∧ P b ⊆ V ∧ (V : Set Plane) ⊆ K b ∧ mul6 (K b) - γ₀ ≤ mul6 V ∧
      ∀ p ∈ P b, ∃ q ∈ V, q ∉ Metric.ball p r := by
  classical
  obtain ⟨N, x2, hN, h10⟩ := nonempty_and_set_plane (hK b).2.isBounded (hK b).1 h.zeroLt3
  choose! o ho using h.out b
  refine ⟨N ∪ S b ∪ P b ∪ (P b).image o, x2.mono fun q hq => by simp [hq], fun q hq => by simp [hq],
    fun q hq => by simp [hq], ?_, h10.trans (mul_le_mul10 (fun q hq => by simp [mem_coe.1 hq])
      (Finset.finite_toSet _).isBounded), fun p hp => ⟨o p, ?_, (ho p hp).2⟩⟩
  · simp only [coe_union, coe_image, Set.union_subset_iff, Set.image_subset_iff]
    exact ⟨⟨⟨hN, hS b⟩, h.mem b⟩, fun p hp => (ho p hp).1⟩
  · exact mem_union_right _ (mem_image_of_mem o hp)

end CoreLib.Networks.NSAbcSetup
