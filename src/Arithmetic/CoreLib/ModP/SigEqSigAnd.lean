module

public import Arithmetic.CoreLib.ModP.AndInnerField
public import Arithmetic.CoreLib.ModP.UnitTheoremGSuccSuccEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSAndInner
open MetricCone Convexity VecImpCovec NSAnd3

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} {Y G W Y₁ Y₂ : VecImpCovec a} {Φ : Imp2 Y 0}

theorem sig_eq_sig_and {ε : ℝ} (h : Y₁ = Y₂) (Φ : Imp2 Y₁ ε) : ∃ Ψ : Imp2 Y₂ ε, Ψ.sig = Φ.sig ∧ Ψ.zero5 = Φ.zero5 := by
  subst h
  exact ⟨Φ, rfl, rfl⟩
theorem pred41 {n n' : M.F} (h : RFiltration.Opposite n n') (hn : Y.PredDefEqv 0 n) (hn' : Y.PredDefEqv 0 n')
    (hs : ∀ s, RFiltration.Pred64 n n' (Y.F (absInftyEqGtOne s))) (h₁ : Φ.Pred63 0 n) (h₂ : Φ.Pred63 0 n') : RFiltration.Pred64 n n' Φ.H₀ := by
  have sum : ∑ s, inner_ (Y.F (absInftyEqGtOne s)) n + ∑ s, inner_ (Y.F (absInftyEqGtOne s)) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => h.aux19 (hs s)
  exact h.pred18 (by linarith [h₁ hn, h₂ hn'])
theorem predDef5 (hc : ZeroAndZero G Y) (h₁ : Φ.Pred63 0 (G.f 2)) (h₂ : Φ.Pred63 0 (G.h 2)) : G.PredDefEqv 2 Φ.H₀ :=
  pred41 (opposite9 G 2) (predDef4 hc 0 2) (predDef hc 0 2)
    (fun s => hc.symm.pred44 (isFinCovec_coordFn 2) (by simp) (absInfty_ne_zero2 s) (.inl (by
      induction s using OnePoint.rec <;> simp [absInftyEqGtOne]))) h₁ h₂
theorem pred88 (hc : ZeroAndZero G Y) (h₁ : Φ.Pred63 0 G.V) (h₂ : Φ.Pred63 0 G.V') : RFiltration.Pred64 G.V G.V' Φ.H₀ :=
  pred41 G.opposite7 ((opposite9 Y 0).pred83 (predDef4 hc 0 0) (predDef4 hc 0 1))
    ((opposite9 Y 0).pred83 (predDef hc 0 0) (predDef hc 0 1)) (fun s => (hc.symm.pred_and_pred_absInfty s).2.1) h₁ h₂
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem predDef_one {z : M.F} (h₀ : G.PredDefEqv 0 z) (hV : RFiltration.Pred64 G.V G.V' z) : G.PredDefEqv 1 z := by
  have o := opposite9 G 0
  have h₁ := o.inner__add_inner__inner_ (predDef4 G.zeroAnd13 0 1) h₀
  have h₂ := o.symm.inner__add_inner__inner_ (predDef G.zeroAnd13 0 1).symm h₀.symm
  have h₃ : inner_ z G.V + inner_ z G.V' = 0 := G.opposite7.aux19 hV
  rw [V, V', eq70, eq70 (G.h 0), h₁, h₂] at h₃
  exact (opposite9 G 1).pred18 (by linarith [o.inner__eq_sub_inner_ h₀])
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem sub_le_zero3 {i : ℕ} {z : M.F} (h : G.PredDefEqv i z) : sub5 (G.f i) (G.h i) z ≤ 0 :=
  (neg_eq_zero.2 ((opposite9 G i).aux19 h)).le

theorem pow_add_pow_sub [IsAlgClosed K] (hM : M.totalOf = 1) (h₁ : Eq4 Y W Y₁) (h₂ : Eq4 W Y₂ Y)
    (v₁ : Φ.VarT 0 Y₁) (v₂ : Φ.VarT 0 Y₂) : Y₁.S ^ 2 + Y₂.S ^ 2 - 2 * Y.S ^ 2 ≤
      -(2 * (p + 1)) * sub5 (W.f 0) (W.h 0) Φ.H₀ + 4 * ((p + 1) * nrm (W.f 0)) ^ 2 := by
  have o := opposite9 Y 0
  have x2 := h₁.1.symm
  have e₂ : Y₂.f 0 ⊞₂ Y.h 0 = W.h 0 := by rw [h₂.aux251.1, eq70 (Y.f 0), o.eq528 (predDef x2 0 0)]
  have w₁ := v₁ (predDef4 (h₁.zeroAnd11 Y.zeroAnd13 x2) 0 0)
  have w₂ := v₂ (predDef4 (h₂.zeroAnd14 x2 Y.zeroAnd13) 0 0)
  have n₁ : nrm (Y₁.f 0) ^ 2 = _ := h₁.2.1 ▸ nrm_pow_eq_nrm_pow_add_nrm (Y.f 0) (W.f 0)
  have n₂ : nrm (Y₂.f 0) ^ 2 = _ := h₂.aux251.1 ▸ nrm_pow_eq_nrm_pow_add_nrm (Y.f 0) (W.h 0)
  rw [(opposite9 W 0).inner__eq_sub_inner_ (predDef4 h₁.1 0 0), (opposite9 W 0).nrm_eq_nrm] at n₂
  rw [← h₁.aux251.1, eq_add_one_pow hM, eq_add_one_pow hM, n₁] at w₁
  rw [e₂, eq_add_one_pow hM, eq_add_one_pow hM, n₂, (opposite9 W 0).nrm_eq_nrm] at w₂
  rw [sub5]
  nlinarith [sq_nonneg (((p : ℝ) + 1) * nrm (W.f 0))]

theorem le_zero3 {u : ℝ≥0 → ℝ} {c D : ℝ} (hu : Tendsto (fun ε => u ε / ε) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), u ε ≤ -(ε * c) + ε ^ 2 * D) : c ≤ 0 := by
  have lim : Tendsto (fun ε : ℝ≥0 => -c + ε * D) (𝓝[>] 0) (𝓝 (-c + (0 : ℝ≥0) * D)) :=
    Tendsto.mono_left (Continuous.tendsto (by fun_prop) _) nhdsWithin_le_nhds
  have le := le_of_tendsto_of_tendsto hu lim (by
    filter_upwards [h, self_mem_nhdsWithin] with ε h₁ h₂
    have h₃ : (0 : ℝ) < ε := h₂
    rw [div_le_iff₀ h₃]
    linarith)
  simpa using le

end CoreLib.ModP.NSAndInner
