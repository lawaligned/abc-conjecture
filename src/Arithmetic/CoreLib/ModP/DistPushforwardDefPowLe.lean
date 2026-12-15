module

public import Arithmetic.CoreLib.ModP.DistGeZeroEqGt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.FintypeZeroIsValidImp
open MetricCone

variable {K : Type} [Field K] [Infinite K] {W : FieldSystem K} [W.IsDense] {L : ValLatticeTotalOfEq W.M W.mass}
  {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] {ν : ι → K} {E : Omega → Γ} {Z : Omega → Δ}

private theorem le_mul5 {ϑ P d B : ℝ} (hP : 0 ≤ P) (h6 : 1 ≤ ϑ * P) (hd : 0 ≤ d) (h : ϑ * d ≤ B) :
    d ≤ B * P := by nlinarith [mul_le_mul_of_nonneg_right h hP, mul_le_mul_of_nonneg_right h6 hd]

private theorem add_pow_le_mul {a b m : ℝ} (hm : 0 ≤ m) (ha : a ^ 2 ≤ 8 * m + 20) (hb : b ^ 2 ≤ 12 * m + 1) :
    (a + b + 3) ^ 2 ≤ 100 * (m + 1) := by nlinarith [sq_nonneg (a - b), sq_nonneg (a - 3), sq_nonneg (b - 3)]

theorem dist_pushforwardDef_pow_le {π P τ ϑ R m : ℝ} {N : ℕ} {x field112 z : ι → W.M.F} {x₀ : W.M.F} {c₀ : K} {χ r3 ξ : RFiltration L.S}
    (hν : Pred16 ν π) (hπ : 0 ≤ π) (hP : 1 ≤ P) (h6 : 1 ≤ ϑ * P) (h8 : R ≤ P) (hτ : P * τ ≤ 1 / 20) (hN : 0 < N)
    (hκ : P ^ 2 ≤ N * τ ^ 2) (hε : 16 * π * N ^ 2 * P ^ 4 ≤ τ ^ 2) (hE : IsUniform E) (hi : Indep E Z)
    (hx : ∀ i, InPolar (x i) ∧ DependsOnRV E (x i) ∧ StepSubEq (field112 i) R ∧ dist (field112 i) (x i) ≤ τ) (n₀ : InPolar x₀) (f₀ : DependsOnRV E x₀)
    (hz : ∀ i, DependsOnRV Z (z i) ∧ StepSubEq (z i) R ∧ nrm (z i) ≤ m) (hχ : StepSubEq χ R) (fin : L.integralStepTheorem χ ≠ ∞)
    (h9 : ϑ * (L.integralStepTheorem χ).toReal ≤ 1) (imp2 : ∀ i, dist (L.pushforwardDefRFiltration (ν i) χ) (x i) ≤ 3) (dist_le_mul5 : dist (L.pushforwardDefRFiltration c₀ χ) x₀ ≤ 3)
    (h₀ : L.NeAndNe ν ϑ z r3) (r₀ : StepSubEq r3 R) (h10 : ∀ c, DependsOnRV Z (L.pushforwardDefRFiltration c r3))
    (h : L.NeAndNe ν ϑ (fun i => field112 i ⊞₂ z i) ξ) (r : StepSubEq ξ (2 * R)) :
    dist (L.pushforwardDefRFiltration c₀ ξ) (x₀ ⊞₂ L.pushforwardDefRFiltration c₀ r3) ^ 2 ≤ 100 * (m + 1) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hP₀ : 0 ≤ P := by linarith
  have h11 : 0 ≤ ϑ := by nlinarith
  have h14 : 0 ≤ τ := dist_nonneg.trans (hx i₀).2.2.2
  have hτ₁ : τ ≤ 1 / 20 := by nlinarith
  have hm : 0 ≤ m := (zero_le_nrm _).trans (hz i₀).2.2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h15 : ∀ i, nrm (z i) ≤ P := fun i => ((hz i).2.1.nrm_le2 W.mass).1.trans h8
  have hR : 0 ≤ R := (zero_le_nrm _).trans ((hz i₀).2.1.nrm_le2 W.mass).1
  have h16 : ∀ i, nrm (field112 i ⊞₂ z i) ≤ 2 * P := fun i => by
    linarith [nrm_le_nrm_add_nrm (field112 i) (z i), ((hx i).2.2.1.nrm_le2 W.mass).1, h15 i]
  have x2 := le_mul5 hP₀ h6 ENNReal.toReal_nonneg h9
  have d₀ := le_mul5 hP₀ h6 ENNReal.toReal_nonneg (field_le_and_mul h₀ h11 h15).2
  have d := le_mul5 hP₀ h6 ENNReal.toReal_nonneg (field_le_and_mul h h11 h16).2
  have drop : 2 * (π * (2 * R * ((L.integralStepTheorem χ).toReal + (L.integralStepTheorem r3).toReal))) ≤ (1 / 2) ^ 2 :=
    calc _ ≤ 2 * (π * (2 * P * (P ^ 3 + P ^ 3))) := by
          have : P ≤ P ^ 3 := le_self_pow₀ hP (by norm_num)
          gcongr <;> nlinarith
      _ ≤ 16 * π * 1 ^ 2 * P ^ 4 := by nlinarith [show 0 ≤ π * P ^ 4 by positivity]
      _ ≤ 16 * π * N ^ 2 * P ^ 4 := by gcongr
      _ ≤ (1 / 2) ^ 2 := by nlinarith
  have up := fn216 (β := 7 / 2) hν h11 hR (by norm_num) (fun i => (hz i).2.2) hχ fin (x := field112) (fun i => by
    linarith [dist_triangle_right (field112 i) (L.pushforwardDefRFiltration (ν i) χ) (x i), (hx i).2.2.2, imp2 i]) h₀ r₀ (by norm_num) drop
  obtain ⟨ζ, x3, low⟩ := fn45 L (κ := 3 * τ) (ε := τ) hν hπ h11 (by linarith) hE hi
    (fun i => ⟨(hx i).1, (hx i).2.1, (hx i).2.2.2⟩) (fun i => (hz i).1) h16 h r hN (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith) h14 <|
    calc _ ≤ 4 * π * N ^ 2 * (2 * P) * ((2 * P) ^ 2 / 2 * P) := by gcongr
      _ = 16 * π * N ^ 2 * P ^ 4 := by ring
      _ ≤ τ ^ 2 := hε
  have close : dist (χ ⊞₂ r3) ξ ^ 2 ≤ 8 * m + 20 := by
    have h₁ := h.2 _ (integralStep_ne_and_integralStep hχ r₀ fin h₀.1).1
    have h₂ := h₀.2 ζ x3
    nlinarith [sq_nonneg (dist ζ r3)]
  have fib := dist_pushforwardDef_pow_le_mul_add_pow hν hR hχ fin r₀ h₀.1 (nrm_le h₀ h11 fun i => (hz i).2.2) imp2 dist_le_mul5
    (fun i => (inner__eq_inner_ _ _).trans (inner__eq_zero8 hi (hx i).1 (hx i).2.1 (h10 _)))
    ((inner__eq_inner_ _ _).trans (inner__eq_zero8 hi n₀ f₀ (h10 _))) drop
  refine le_trans (pow_le_pow_left₀ dist_nonneg ?_ 2) (add_pow_le_mul hm close (fib.trans (by linarith)))
  have last : dist (L.pushforwardDefRFiltration c₀ χ ⊞₂ L.pushforwardDefRFiltration c₀ r3) (x₀ ⊞₂ L.pushforwardDefRFiltration c₀ r3) ≤ 3 :=
    (dist_dist2 _ _ _ _).trans (by simpa using dist_le_mul5)
  linarith [dist_triangle4 (L.pushforwardDefRFiltration c₀ ξ) (L.pushforwardDefRFiltration c₀ (χ ⊞₂ r3)) (L.pushforwardDefRFiltration c₀ χ ⊞₂ L.pushforwardDefRFiltration c₀ r3) (x₀ ⊞₂ L.pushforwardDefRFiltration c₀ r3),
    L.dist_pushforwardDef_le_dist c₀ ξ (χ ⊞₂ r3), dist_comm ξ (χ ⊞₂ r3)]

end CoreLib.ModP.FintypeZeroIsValidImp
