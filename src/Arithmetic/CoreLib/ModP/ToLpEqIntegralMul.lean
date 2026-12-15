module

public import Arithmetic.CoreLib.ModP.Eqv
public import Arithmetic.CoreLib.NSAnd.IndicEqIntegral

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators InnerProductSpace
noncomputable section
namespace CoreLib.ModP.NSEq20
open MetricCone Convexity VecImpCovec NSAnd5
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FinSystem.{0} K} {a : SysAction (GLfin p) M}

section Rep
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ι → VecImpCovec a) (e : ι → H)
inductive Struct41 : VecImpCovec a → H → Prop
  | gen (i) : Struct41 (E i) (e i)
  | sum {A B C f g} : Eq4 A B C → Struct41 A f → Struct41 B g → Struct41 C (f + g)
  | diff {A B C f g} : Eq4 A B C → Struct41 A f → Struct41 C g → Struct41 B (g - f)
  | smul {A f} (c : ℝ≥0) : Struct41 A f → Struct41 (c • A) ((c : ℝ) • f)
  | lim {A : ℕ → VecImpCovec a} {f : ℕ → H} {B g} : (∀ k, Struct41 (A k) (f k)) → ZeroEq A B →
      (∀ W, (∀ k, ZeroAndZero (A k) W) → ZeroAndZero B W) → Tendsto f atTop (𝓝 g) → Struct41 B g
variable {E e} {A B W : VecImpCovec a} {f g w : H}
theorem Struct41.zeroAnd11 (h : Struct41 E e A f) (hW : ∀ i, ZeroAndZero (E i) W) : ZeroAndZero A W := by
  induction h with
  | gen i => exact hW i
  | sum hs _ _ h₁ h₂ => exact hs.zeroAnd11 h₁ h₂
  | diff hs _ _ h₁ h₂ => exact hs.zeroAnd14 h₁ h₂
  | smul c _ h₁ => exact zeroAnd_smul h₁ c
  | lim _ _ hc _ h₁ => exact hc W h₁
theorem Struct41.eq260 (h : Struct41 E e A f) (hW : ∀ i, ZeroAndZero (E i) W) (hw : ∀ i, eq63 (E i) W = ⟪e i, w⟫_ℝ) :
    eq63 A W = ⟪f, w⟫_ℝ := by
  induction h with
  | gen i => exact hw i
  | sum hs r₁ r₂ h₁ h₂ => rw [hs.eq63 (r₁.zeroAnd11 hW) (r₂.zeroAnd11 hW), h₁, h₂, inner_add_left]
  | diff hs r₁ r₂ h₁ h₂ =>
    have := hs.eq63 (r₁.zeroAnd11 hW) (hs.zeroAnd14 (r₁.zeroAnd11 hW) (r₂.zeroAnd11 hW))
    rw [inner_sub_left]
    linarith
  | smul c _ h₁ => rw [smul_eq_mul10, h₁, real_inner_smul_left]
  | lim _ hl _ hf h₁ =>
    exact tendsto_nhds_unique (hl.eq63 W) (by simpa only [h₁] using hf.inner tendsto_const_nhds)
variable (hc : ∀ i j, ZeroAndZero (E i) (E j)) (he : ∀ i j, eq63 (E i) (E j) = ⟪e i, e j⟫_ℝ)
include hc he
theorem Struct41.paired (h : Struct41 E e A f) (h' : Struct41 E e B g) : ZeroAndZero A B ∧ eq63 A B = ⟪f, g⟫_ℝ := by
  have h₁ : ∀ i, ZeroAndZero (E i) B := fun i => (h'.zeroAnd11 fun j => hc j i).symm
  refine ⟨h.zeroAnd11 h₁, h.eq260 h₁ fun i => ?_⟩
  rw [eq535, h'.eq260 (fun j => hc j i) fun j => he j i, real_inner_comm]
theorem Struct41.dist_eq_dist10 (h : Struct41 E e A f) (h' : Struct41 E e B g) : dist (A.f 0) (B.f 0) = dist f g := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_zero_pow_eq, (h.paired hc he h).2, (h'.paired hc he h').2,
    (h.paired hc he h').2, dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring
theorem isClosed_abs_exists_struct : IsClosed {f | ∃ A, Struct41 E e A f} := by
  refine IsSeqClosed.isClosed fun f g hf hg => ?_
  choose A hA using hf
  have h6 : CauchySeq fun k => (A k).f 0 := by
    have := hg.cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [(hA _).dist_eq_dist10 hc he (hA _)] using this
  obtain ⟨B, h₁, h₂, h₃⟩ := aux363 A (fun m k => ((hA m).paired hc he (hA k)).1) h6
  exact ⟨B, .lim hA ⟨h₁, h₂⟩ h₃ hg⟩
end Rep

variable {n : Measure ℝ}
structure Integral (a : SysAction (GLfin p) M) (n : Measure ℝ) where
  I : (ℝ → ℝ) → VecImpCovec a
  compat : ∀ {φ ψ}, And2 n φ → And2 n ψ → ZeroAndZero (I φ) (I ψ)
  inner_ : ∀ {φ ψ}, And2 n φ → And2 n ψ → eq63 (I φ) (I ψ) = ∫ x, φ x * ψ x ∂n

theorem toLp_eq_integral_mul {φ ψ : ℝ → ℝ} (hφ : MemLp φ 2 n) (hψ : MemLp ψ 2 n) :
    ⟪hφ.toLp φ, hψ.toLp ψ⟫_ℝ = ∫ x, φ x * ψ x ∂n := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x h₁ h₂
  simp [h₁, h₂, mul_comm]

theorem of_exists_integral [IsFiniteMeasure n] (E : ℝ → VecImpCovec a) (hc : ∀ s t, ZeroAndZero (E s) (E t))
    (hle : ∀ s t, s ≤ t → Le (E s) (E t)) (hip : ∀ s t, s ≤ t → eq63 (E s) (E t) = n.real (Iic s)) :
    ∃ J : Integral a n, (∀ t, Eqv (J.I ((Iic t).indicator 1)) (E t)) ∧
      ∀ W, (∀ t, ZeroAndZero (E t) W) → ∀ φ, And2 n φ → ZeroAndZero (J.I φ) W := by
  let e : ℝ → Lp ℝ 2 n := fun t => indic n (measurableSet_Iic (a := t))
  have h6 : ∀ s t, s ≤ t → ⟪e s, e t⟫_ℝ = n.real (Iic s) := fun s t hst => by
    simp only [e, indic]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_eq_left.2 (Iic_subset_Iic.2 hst)]
  have he : ∀ s t, eq63 (E s) (E t) = ⟪e s, e t⟫_ℝ := fun s t => by
    rcases le_total s t with h | h
    · rw [hip s t h, h6 s t h]
    · rw [eq535, hip t s h, real_inner_comm, h6 t s h]
  have hex : ∀ f : Lp ℝ 2 n, 0 ≤ᵐ[n] f → ∃ A, Struct41 E e A f := fun f hf => by
    refine mem24 (isClosed_abs_exists_struct hc he) ?_ ?_ ?_ hf
    · rintro f ⟨A, hA⟩ g ⟨B, hB⟩
      exact ⟨_, .sum (box3 (hA.paired hc he hB).1) hA hB⟩
    · rintro c f ⟨A, hA⟩
      exact ⟨_, hA.smul c⟩
    · intro s t hst
      obtain ⟨V, hV⟩ := hle s t hst
      refine ⟨V, ?_⟩
      convert Struct41.diff hV (.gen s) (.gen t) using 1
      rw [eq_sub_iff_add_eq, add_comm]
      simp only [e, indic]
      rw [← indicatorConstLp_disjoint_union _ _ _ _ (Iic_disjoint_Ioc le_rfl)]
      congr 1
      exact Iic_union_Ioc_eq_Iic hst
  have hex' : ∀ φ, ∃ A, ∀ h : And2 n φ, Struct41 E e A (h.1.toLp φ) := fun φ => by
    by_cases h : And2 n φ
    · obtain ⟨A, hA⟩ := hex (h.1.toLp φ) (by filter_upwards [h.1.coeFn_toLp, h.2] with x h₁ h₂ using h₁ ▸ h₂)
      exact ⟨A, fun _ => hA⟩
    · exact ⟨E 0, fun h' => absurd h' h⟩
  choose I hI using hex'
  refine ⟨⟨I, fun hφ hψ => ((hI _ hφ).paired hc he (hI _ hψ)).1,
    fun hφ hψ => ((hI _ hφ).paired hc he (hI _ hψ)).2.trans (toLp_eq_integral_mul _ _)⟩, fun t => ?_,
    fun W hW φ hφ => (hI φ hφ).zeroAnd11 hW⟩
  have hφ : And2 n ((Iic t).indicator 1) := (And2.const zero_le_one).indicator2 measurableSet_Iic
  have r₁ : Struct41 E e (I _) (e t) := hI _ hφ
  have r₂ : Struct41 E e (E t) (e t) := .gen t
  refine eqv5 (r₁.paired hc he r₂).1 ?_
  rw [(r₁.paired hc he r₁).2, (r₂.paired hc he r₂).2, (r₁.paired hc he r₂).2]
  linarith

namespace Integral
variable (J : Integral a n) {φ ψ χ : ℝ → ℝ}
theorem aux402 (hφ : And2 n φ) (hψ : And2 n ψ) (hχ : And2 n χ) (h : ∀ᵐ x ∂n, χ x = φ x + ψ x) :
    Eq4 (J.I φ) (J.I ψ) (J.I χ) := by
  have key : ∀ {ω}, And2 n ω → eq63 (J.I χ) (J.I ω) = eq63 (J.I φ) (J.I ω) + eq63 (J.I ψ) (J.I ω) := fun hω => by
    rw [J.inner_ hχ hω, J.inner_ hφ hω, J.inner_ hψ hω, ← integral_add (hφ.integrable_eq_gt_mul2 hω) (hψ.integrable_eq_gt_mul2 hω)]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, add_mul]
  exact aux472 (J.compat hφ hψ) (J.compat hφ hχ) (J.compat hψ hχ) (key hφ) (key hψ) (key hχ)
theorem eqv_smul (c : ℝ≥0) (hφ : And2 n φ) (hψ : And2 n ψ) (h : ∀ᵐ x ∂n, ψ x = c * φ x) :
    Eqv (J.I ψ) (c • J.I φ) := by
  have key : ∀ {ω}, And2 n ω → eq63 (J.I ψ) (J.I ω) = c * eq63 (J.I φ) (J.I ω) := fun hω => by
    rw [J.inner_ hψ hω, J.inner_ hφ hω, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, mul_assoc]
  refine eqv5 (zeroAnd_smul2 (J.compat hψ hφ) c) ?_
  rw [smul_eq_mul10, smul_eq_mul8, smul_eq_mul8, key hψ, eq535 (J.I φ) (J.I ψ), key hφ]
  linarith
theorem eqv2 (hφ : And2 n φ) (hψ : And2 n ψ) (h : ψ =ᵐ[n] φ) : Eqv (J.I ψ) (J.I φ) := by
  simpa only [VecImpCovec.one_ge_zero_smul] using J.eqv_smul 1 hφ hψ (h.mono fun x hx => by simpa using hx)
end Integral

end CoreLib.ModP.NSEq20
