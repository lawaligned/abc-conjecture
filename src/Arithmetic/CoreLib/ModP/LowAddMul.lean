module

public import Arithmetic.CoreLib.ModP.DistPushforwardEqInjectiveCompMass
public import Arithmetic.CoreLib.ModP.InjectiveCompAnd
public import Arithmetic.CoreLib.ModP.LamInvAddMulLam

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.Pred28
open MetricCone NSAbsAverageAbs

variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {C₀ : ℕ}

structure LowAddMul (d : DegreeFn A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ) (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * s.t ≤ r * s.fn55 16
  high : (r : ℝ) * s.fn55 16 ≤ R + 3 * s.lam * s.t + s.lamInvPow 16
  fin : A.RangeStepFinite z₀
  fn130 : StepEqStepMulDiv z₀ (s.fn55 16) (r * s.fn55 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.average| ≤ 2 * s.lamInvPow 16
  imp2 : dist z₀ (y ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • G) ≤ 3 * s.lamInvPow 16
  red : AlmostAll (s.lamInvPow 16) fun p : PrimeWindow C₀ s.J =>
    dist (A.pushforwardEqRes p.1 z₀) (A.pushforwardEqRes p.1 y ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • A.pushforwardEqRes p.1 G) ≤ 3 * s.lamInvPow 16

theorem IsRat.zero_le33 {y : A.M.F} {R D : ℝ} (h : IsRat d y R D) : 0 ≤ R :=
  (zero_le_nrm y).trans (h.range.nrm_le2 A.mass).1

theorem of_exists_abs (hA : Struct65 d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C₁ : ℕ, ∀ᶠ s : Sc in abs5, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G (s.t + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, LowAddMul d C₀ s y G R (D + s.lam ^ C₁) r z₀ := by
  obtain ⟨C', box⟩ := isRat_add_add_abs hA h₀ 16
  refine ⟨c + C' + 2, ?_⟩
  filter_upwards [box, le254 5, mul_pow_le_lam 2 1, le_lam 4, mul_lam_pow_le 2 (c + 1), le269 1, zero_lt_invPow_and_antitone_invPow_and]
    with s box ht hl x2 tendstoAtTop hJ₁ anti y G R D hy hG hR hD
  have l₁ : 1 ≤ s.lam := by linarith
  have ϱ := upperEnd_invPow_lam_le_mul_lam (zero_le_one.trans l₁) (by linarith)
  have powerOf : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have mulAddMulDefCardMul : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ₁ (by norm_num)
  have range : (upperEndToNNRealDefToNNGe s.invPow s.lam : ℝ) * (s.t + 1) ≤ 2 * s.lam * (s.t + 1) := by gcongr
  have eqGt23 : 2 * s.lam * (s.t + 1) ≤ s.lam ^ 3 :=
    calc 2 * s.lam * (s.t + 1) ≤ 2 * s.lam * s.lam := by gcongr; linarith
      _ ≤ s.lam * s.lam * s.lam := by gcongr; linarith
      _ = s.lam ^ 3 := by ring
  have height : (upperEndToNNRealDefToNNGe s.invPow s.lam : ℝ) * s.lam ^ c ≤ 2 * s.lam ^ (c + 1) := by
    rw [pow_succ', ← mul_assoc]
    gcongr
  obtain ⟨w, hw, imp2, red⟩ := box y _ R _ D _ hy (hG.smul hA (upperEndToNNRealDefToNNGe s.invPow s.lam)) (hR.trans (powerOf (by norm_num)))
    (range.trans (eqGt23.trans (powerOf (by norm_num)))) (hD.trans mulAddMulDefCardMul) (height.trans (tendstoAtTop.trans mulAddMulDefCardMul))
  have pos : 0 < s.lamInvPow 16 := anti.2.2.1 16
  have one : s.lamInvPow 16 ≤ 1 := anti.2.2.2 (Nat.zero_le 16)
  have R₀ := IsRat.zero_le33 hy
  have top : 0 ≤ R + 3 * s.lam * s.t := by positivity
  set r := ⌈(R + 3 * s.lam * s.t) / s.lamInvPow 16⌉₊
  have low : R + 3 * s.lam * s.t ≤ r * s.lamInvPow 16 := (div_le_iff₀ pos).1 (Nat.le_ceil _)
  have high : (r : ℝ) * s.lamInvPow 16 ≤ R + 3 * s.lam * s.t + s.lamInvPow 16 := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg top pos.le)).le pos.le
    rwa [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at this
  obtain ⟨z₀, fin, fn130, ht', x3, mean⟩ := hw.aux26 hA pos (R' := r * s.lamInvPow 16) (by nlinarith)
  rw [← eq354 (zero_le_one.trans l₁)] at low fn130
  refine ⟨r, z₀, low, (eq354 (zero_le_one.trans l₁) 16).symm ▸ high, fin, fn130, ht'.trans ?_, mean, ?_,
    red.mono le_rfl fun p hp => ?_⟩
  · have : s.lam ^ (c + C' + 1) * 4 ≤ s.lam ^ (c + C' + 2) := by rw [pow_succ _ (c + C' + 1)]; gcongr
    linarith [powerOf (show c + 1 ≤ c + C' + 1 by omega), powerOf (show C' ≤ c + C' + 1 by omega),
      pow_nonneg (zero_le_one.trans l₁) C']
  · linarith [dist_triangle z₀ w (y ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • G)]
  · rw [GlobalSystem.pushforwardEq_smul_eq_smul] at hp
    linarith [dist_triangle (A.pushforwardEqRes p.1 z₀) (A.pushforwardEqRes p.1 w) (A.pushforwardEqRes p.1 y ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • A.pushforwardEqRes p.1 G),
      pushforwardEq p.1 z₀ w]

theorem dist_pushforwardEq_one_injectiveComp (hA : Struct65 d C) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in abs5, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.powMulDef C₀ + 1) → Ren) (σ : Fin (2 * r) → Fin (s.powMulDef C₀ + 1)), A.RangeStepFinite z₀ →
    StepEqStepMulDiv z₀ (s.fn55 16) (r * s.fn55 16) → (r : ℝ) * s.fn55 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (addOneDefBoxOmega ℚ ∘ σ) →
    A.RangeStepFinite (injectiveCompSmul A.mass (addOneDefBoxOmega ℚ) (s.fn55 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (injectiveCompSmul A.mass (addOneDefBoxOmega ℚ) (s.fn55 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    AlmostAll (s.lamInvPow 21) fun p : PrimeWindow C₀ s.J => Function.Injective (addOneDefBoxOmega (AlgebraicClosureZModOne p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : AlgebraicClosureZModOne p.1) ≠ addOneDefBoxOmega _ (σ v)) →
      dist (A.pushforwardEqRes p.1 (injectiveCompSmul A.mass (addOneDefBoxOmega ℚ) (s.fn55 16) r (fun i => g i • z₀) σ x))
        (injectiveCompSmul (A.res p.1).mass (addOneDefBoxOmega _) (s.fn55 16) r (fun i => g i • A.pushforwardEqRes p.1 z₀) σ x) ≤ s.lamInvPow 21 := by
  filter_upwards [dist_pushforwardEq_one_oneNamespace_of_abs hA h₀ 21, pow_of_abs h₀, le_lam 2, le_lam (4 * C), mul_lam_pow_le 1 16, le269 1, zero_lt_invPow_and_antitone_invPow_and]
    with s fib sizes hl hC tendstoAtTop hJ₁ anti r z₀ g σ fin fn130 hr hD h
  obtain ⟨count, log, -, -⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have pos : 0 < s.fn55 16 := by rw [← NNReal.coe_pos, eq354 l₀.le]; exact anti.2.2.1 16
  have one : (s.fn55 16 : ℝ) ≤ 1 := by rw [eq354 l₀.le]; exact anti.2.2.2 (Nat.zero_le 16)
  obtain ⟨x2, ht⟩ := rangeStep_injectiveComp_mass_addOne g hA pos fin fn130 h
  refine ⟨x2, ht.trans (add_le_add_right ?_ _), ?_⟩
  · have C₀ := hA.nonneg
    calc _ ≤ s.fn55 16 * (C * (2 * r) ^ 2 * s.lam) := by gcongr
      _ ≤ 1 * (C * (2 * s.lam ^ 20) ^ 2 * s.lam) := by gcongr
      _ = 4 * C * s.lam ^ 41 := by ring
      _ ≤ s.lam * s.lam ^ 41 := by gcongr
      _ = s.lam ^ 42 := by ring
  obtain ⟨h₁, h₂⟩ := rangeStep_indic_eq_gt g (σ := σ) hA pos fin fn130
  obtain ⟨E, hE, hH, hg⟩ := tov999155_eq_eqPt_and h h₁
  have eq_add : E.eq_add = 2 * r := by simp [hE, ProjLine.Data2.eq_add, eqPtMatrixOnePoint]
  have sum : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := by
    have e : ∑ v, d.D (E.z v) = d.D z₀ * s.lam ^ 16 := by
      have inv : (s.fn55 16 : ℝ) * s.lam ^ 16 = 1 := by rw [eq354 l₀.le]; exact lamInv_add_mul_lam l₀ 0 16
      rw [← h₂, mul_right_comm, inv, one_mul, hE]
      rfl
    calc _ = d.D z₀ * s.lam ^ 16 := e
      _ ≤ s.J ^ 2 * s.J := by gcongr; linarith
      _ ≤ s.J ^ 4 := by rw [← pow_succ]; exact pow_le_pow_right₀ hJ₁ (by norm_num)
  refine (fib E ?_ ?_ sum).mono le_rfl fun p hp h' x hx => (dist_pushforwardEq_injectiveComp_mass g p.1 h h' hE hg hp x hx).trans ?_
  · rw [eq_add, pow_succ']
    push_cast
    gcongr
  · rw [eq_add, hH]
    push_cast
    exact log.trans (le_self_pow₀ (by linarith) (by norm_num))
  · exact mul_le_of_le_one_left (anti.2.2.1 21).le one

theorem aux276 {K ι : Type} [Field K] [Infinite K] [Fintype ι] [Nonempty ι] {W : FieldSystem K} (ν : ι → K)
    (ϑ : ℝ≥0) (r : ℕ) (g : ι → Ren) (z₀ : W.M.F) (σ : Fin (2 * r) → ι) :
    let ξ := injectiveCompSmul W.mass ν ϑ r (fun i => g i • z₀) σ
    (𝔼 i, dist (g i • z₀) (ξ (ν i)) ^ 2) =
      nrm z₀ ^ 2 - nrm (ξ 0) ^ 2 + 2 * (nrm (ξ 0) ^ 2 - 𝔼 i, inner_ (g i • z₀) (ξ (ν i))) := by
  intro ξ
  have term : ∀ i, dist (g i • z₀) (ξ (ν i)) ^ 2 = nrm z₀ ^ 2 + nrm (ξ 0) ^ 2 - 2 * inner_ (g i • z₀) (ξ (ν i)) :=
    fun i => by rw [dist_pow_eq_pow_add, ← inner__eq_nrm_pow2 (g i • z₀), inner_SmulEqInner_, inner__eq_nrm_pow2, nrm_injectiveComp_eq_nrm W.mass σ (ν i) 0]
  simp only [term, Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const]
  ring

theorem dist_smul_pushforwardEq_le (P : Nat.Primes) {m k : ℕ} (hk : 8 * k ≤ (P : ℕ)) (hm : 4 * (P : ℕ) ≤ m + 1) {g : ℕ → Ren}
    (hg : ∀ v v', g (v + v') = g v * g v') (z₀ : A.M.F) (ξ : ℚ → A.M.F) (field47 : AlgebraicClosureZModOne P → (A.res P).M.F)
    (c : Fin k → AlgebraicClosureZModOne P) {δ : ℝ} (h : ∀ x : ℕ, (∀ v, (x : AlgebraicClosureZModOne P) ≠ c v) → dist (A.pushforwardEqRes P (ξ x)) (field47 x) ≤ δ) :
    dist (g P • A.pushforwardEqRes P z₀) (A.pushforwardEqRes P z₀) ≤
      3 * √(𝔼 i : Fin (m + 1), dist (g (i + 1) • z₀) (ξ (addOneDefBoxOmega ℚ i)) ^ 2) + 2 * δ := by
  obtain ⟨i, i', off, e, sum⟩ := add_one_ne_and (K := AlgebraicClosureZModOne P) P P.2.pos hk hm c
    fun i => dist (g (i + 1) • z₀) (ξ (addOneDefBoxOmega ℚ i))
  have statement_eq : (((i' : ℕ) + 1 : ℕ) : AlgebraicClosureZModOne P) = (((i : ℕ) + 1 : ℕ) : AlgebraicClosureZModOne P) := by
    rw [e, add_right_comm, Nat.cast_add _ (P : ℕ), CharP.cast_eq_zero (AlgebraicClosureZModOne P) P, add_zero]
  have h₁ : dist (A.pushforwardEqRes P (ξ (addOneDefBoxOmega ℚ i))) (field47 _) ≤ δ := h _ off
  have h₂ : dist (A.pushforwardEqRes P (ξ (addOneDefBoxOmega ℚ i'))) (field47 _) ≤ δ := h _ (statement_eq ▸ off)
  have d₁ := pushforwardEq P (ξ (addOneDefBoxOmega ℚ i)) (g (i + 1) • z₀)
  have d₂ := pushforwardEq P (g (i' + 1) • z₀) (ξ (addOneDefBoxOmega ℚ i'))
  have shift : dist (g (i' + 1) • A.pushforwardEqRes P z₀) (g (i + 1) • A.pushforwardEqRes P z₀) = dist (g P • A.pushforwardEqRes P z₀) (A.pushforwardEqRes P z₀) := by
    rw [e, add_right_comm, hg, mul_smul, _root_.dist_smul]
  rw [statement_eq] at h₂
  rw [pushforwardEq_smul_eq_smul_pushforwardEq, dist_comm (ξ _)] at d₁
  rw [pushforwardEq_smul_eq_smul_pushforwardEq] at d₂
  have t₁ := dist_triangle4 (g (i' + 1) • A.pushforwardEqRes P z₀) (A.pushforwardEqRes P (ξ (addOneDefBoxOmega ℚ i'))) (field47 ((i : ℕ) + 1 : ℕ))
    (g (i + 1) • A.pushforwardEqRes P z₀)
  have t₂ := dist_triangle_left (field47 ((i : ℕ) + 1 : ℕ)) (g (i + 1) • A.pushforwardEqRes P z₀) (A.pushforwardEqRes P (ξ (addOneDefBoxOmega ℚ i)))
  linarith

end CoreLib.ModP.Pred28
