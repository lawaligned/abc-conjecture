module

public import Arithmetic.CoreLib.ModP.IntegralStepNeAndIntegralStep
public import Arithmetic.CoreLib.ModP.CondProjEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.FintypeZeroIsValidImp
open MetricCone

variable {K : Type} [Field K] [Infinite K]

section Sums
variable {M : FinSystem.{0} K} {hM : M.totalOf = 1} {L : ValLatticeTotalOfEq M hM} {u : ℕ → RFiltration L.S} {R D : ℝ}

theorem stepSub_zero_rFiltration {S : Type*} [ValLattice S] : StepSubEq (0 : RFiltration S) 0 :=
  ⟨RFiltration.const_rFiltration_step_eq_top neg_zero.le, fun _ ha => RFiltration.const_rFiltration_step_eq ha⟩

theorem pushforwardDef_zero_eq_zero (L : ValLatticeTotalOfEq M hM) (s : K) : L.pushforwardDefRFiltration s 0 = 0 := by simpa using L.pushforwardDef_smul_eq_smul s 0 0

theorem integralStep_zero_eq_zero (L : ValLatticeTotalOfEq M hM) : L.integralStepTheorem 0 = 0 := by simpa using L.integralStep_smul_eq_mul 0 0

theorem stepSub_aux_mul_and (hR : 0 ≤ R) (hu : ∀ l, StepSubEq (u l) R ∧ L.integralStepTheorem (u l) ≠ ∞ ∧ (L.integralStepTheorem (u l)).toReal ≤ D) (k : ℕ) :
    StepSubEq (aux14 u k) (k * R) ∧ L.integralStepTheorem (aux14 u k) ≠ ∞ ∧ (L.integralStepTheorem (aux14 u k)).toReal ≤ k * D := by
  induction k with
  | zero => simpa [aux14, integralStep_zero_eq_zero] using stepSub_zero_rFiltration
  | succ k ih =>
    have h6 : 0 ≤ k * R := by positivity
    have dg := integralStep_ne_and_integralStep (R := k * R + R) (ih.1.mono (by linarith)) ((hu k).1.mono (by linarith)) ih.2.1
      (hu k).2.1
    rw [aux14, Nat.cast_succ, add_one_mul, add_one_mul]
    exact ⟨ih.1.box (hu k).1, dg.1, dg.2.trans (add_le_add ih.2.2 (hu k).2.2)⟩

variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π ε : ℝ}

theorem sqrtPow_eq_gt_dist (hν : Pred16 ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, StepSubEq (u l) R ∧ L.integralStepTheorem (u l) ≠ ∞ ∧ (L.integralStepTheorem (u l)).toReal ≤ D) {N : ℕ} (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) {k : ℕ} (hk : k ≤ N) :
    sqrtPowTheorem (fun i => dist (L.pushforwardDefRFiltration (ν i) (aux14 u k)) (aux14 (fun l => L.pushforwardDefRFiltration (ν i) (u l)) k)) ≤ k * ε := by
  induction k with
  | zero => simp [aux14, pushforwardDef_zero_eq_zero, sqrtPowTheorem]
  | succ k ih =>
    have h6 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (hu 0).2.2
    obtain ⟨range, fin, dg⟩ := stepSub_aux_mul_and hR hu k
    have step := sqrtPow_eq_gt_dist_pushforwardDef_le (R := N * R) (ε := ε) hν (by positivity) (range.mono (by gcongr; linarith))
      ((hu k).1.mono (le_mul_of_one_le_left hR (by linarith [k.cast_nonneg (α := ℝ)]))) fin (hu k).2.1 hε₀ <| by
        have : (L.integralStepTheorem (aux14 u k)).toReal + (L.integralStepTheorem (u k)).toReal ≤ N * D := by nlinarith [(hu k).2.2]
        calc _ ≤ 2 * (π * (2 * (N * R) * (N * D))) := by gcongr
          _ = 4 * π * N ^ 2 * R * D := by ring
          _ ≤ ε ^ 2 := hε
    refine ((sqrtPow_le_sqrtPow (fun _ => dist_nonneg) fun i => ?_).trans (sqrtPow_eq_gt_add _ _)).trans
      ((add_le_add step (ih (by omega))).trans_eq (by push_cast; ring))
    refine (dist_triangle _ (L.pushforwardDefRFiltration (ν i) (aux14 u k) ⊞₂ L.pushforwardDefRFiltration (ν i) (u k)) _).trans (add_le_add le_rfl ?_)
    simpa [aux14] using dist_dist2 (L.pushforwardDefRFiltration (ν i) (aux14 u k)) (L.pushforwardDefRFiltration (ν i) (u k))
      (aux14 (fun l => L.pushforwardDefRFiltration (ν i) (u l)) k) (L.pushforwardDefRFiltration (ν i) (u k))

theorem integralStep_geZero_ne_and (hν : Pred16 ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, StepSubEq (u l) R ∧ L.integralStepTheorem (u l) ≠ ∞ ∧ (L.integralStepTheorem (u l)).toReal ≤ D) {N : ℕ} (hN : 0 < N) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) : L.integralStepTheorem (geZeroInv u N) ≠ ∞ ∧ (L.integralStepTheorem (geZeroInv u N)).toReal ≤ D ∧
    sqrtPowTheorem (fun i => dist (L.pushforwardDefRFiltration (ν i) (geZeroInv u N)) (geZeroInv (fun l => L.pushforwardDefRFiltration (ν i) (u l)) N)) ≤ ε := by
  obtain ⟨-, fin, dg⟩ := stepSub_aux_mul_and hR hu N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [geZeroInv, L.integralStep_smul_eq_mul, L.pushforwardDef_smul_eq_smul, MetricCone.dist_smul_eq_mul_dist, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv,
    NNReal.coe_natCast]
  refine ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top fin, (inv_mul_le_iff₀ hN').2 dg, ?_⟩
  rw [sqrtPow_eq_gt_mul (by positivity), inv_mul_le_iff₀ hN']
  exact sqrtPow_eq_gt_dist hν hπ hR hu hε₀ hε le_rfl
end Sums

variable {W : FieldSystem K}

theorem app_eq7 (L : ValLatticeTotalOfEq W.M W.mass) (g : Ren) : ∃ Ψ : RFiltration L.S → RFiltration L.S,
    (∀ ζ s, L.pushforwardDefRFiltration s (Ψ ζ) = g • L.pushforwardDefRFiltration s ζ) ∧ (∀ ζ, L.integralStepTheorem (Ψ ζ) ≤ L.integralStepTheorem ζ) ∧ (∀ ζ R, StepSubEq ζ R → StepSubEq (Ψ ζ) R) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → W.M.F) (ζ ζ' : RFiltration L.S), 0 ≤ ϑ →
      L.NeAndNe ν ϑ z ζ → L.NeAndNe ν ϑ (fun i => g • z i) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, -, h⟩ := L.eq_of_exists_rFiltration (W.act.hom g) (W.act.hom g⁻¹) (W.fintypeSubDimOf g) (W.fintypeSubDimOf g⁻¹) fun A => by
    rw [← W.act.mul, inv_mul_cancel, W.act.one]
  exact ⟨Ψ, h⟩

variable [W.IsDense] {Γ Δ : Type} {E : Omega → Γ} {Z : Omega → Δ}

omit [Infinite K] in
theorem dist_geZero_eq_gt {f3 : ℕ → Omega → Γ} {g : ℕ → Ren} (h : KeepPermuteEq Z f3 g) (hi : Indep (f3 0) Z) {x z : W.M.F}
    (hN : InPolar x) (hx : DependsOnRV (f3 0) x) (hz : DependsOnRV Z z) {N : ℕ} (hN₀ : 0 < N) :
    dist (geZeroInv (fun l => g l • (x ⊞₂ z)) N) z ^ 2 ≤ nrm (x ⊞₂ z) ^ 2 / N := by
  have fix : DependsOnRV (paired Z (f3 0)) (x ⊞₂ z) :=
    dependsOnRV2 (hx.mono fun _ _ e => congrArg Prod.snd e) (hz.mono fun _ _ e => congrArg Prod.fst e)
  have mean := (zero_lt_imp_dist h fix).1 N hN₀
  rwa [condProj_eq_condProj4 hi (fun _ _ e => e) hN hx hz, condProj_eq hz] at mean

theorem fn45 [Fintype Γ] (L : ValLatticeTotalOfEq W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ π R A τ κ ε : ℝ} {x field112 z : ι → W.M.F} {ξ : RFiltration L.S} (hν : Pred16 ν π) (hπ : 0 ≤ π) (h6 : 0 ≤ ϑ) (hR : 0 ≤ R)
    (hE : IsUniform E) (hi : Indep E Z) (hx : ∀ i, InPolar (x i) ∧ DependsOnRV E (x i) ∧ dist (field112 i) (x i) ≤ τ) (hz : ∀ i, DependsOnRV Z (z i))
    (hA : ∀ i, nrm (field112 i ⊞₂ z i) ≤ A) (h : L.NeAndNe ν ϑ (fun i => field112 i ⊞₂ z i) ξ) (hξ : StepSubEq ξ R) {N : ℕ}
    (hN : 0 < N) (h8 : 0 ≤ κ) (hκ : (A + τ) ^ 2 / N ≤ κ ^ 2) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * (L.integralStepTheorem ξ).toReal ≤ ε ^ 2) : ∃ ζ, L.integralStepTheorem ζ ≠ ∞ ∧
      L.distPowDiv ν ϑ z ζ ≤ L.distPowDiv ν ϑ (fun i => field112 i ⊞₂ z i) ξ + A * (τ + κ + ε) + (τ + κ + ε) ^ 2 / 2 := by
  obtain ⟨f3, g, rfl, x2⟩ := keepPermute_zero_eq hE hi
  choose Ψ ev dg range _ using fun l => app_eq7 L (g l)
  obtain ⟨fin, x3, fib⟩ := integralStep_geZero_ne_and (u := fun l => Ψ l ξ) hν hπ hR (fun l => ⟨range l ξ R hξ,
    ne_top_of_le_ne_top h.1 (dg l ξ), ENNReal.toReal_mono h.1 (dg l ξ)⟩) hN hε₀ hε
  have hτ : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2
  have h9 : ∀ i, dist (x i ⊞₂ z i) (field112 i ⊞₂ z i) ≤ τ := fun i =>
    (dist_dist2 _ _ _ _).trans (by simpa [dist_comm] using (hx i).2.2)
  refine ⟨_, fin, ?_⟩
  have fn103 : field32 L ν z (geZeroInv (fun l => Ψ l ξ) N) ≤ field32 L ν (fun i => field112 i ⊞₂ z i) ξ + (τ + κ + ε) := by
    refine (sqrtPow_le_sqrtPow_add (add_nonneg hτ h8) (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right fib _) _)
    have long : nrm (x i ⊞₂ z i) ≤ A + τ := by linarith [nrm_le_dist_add (x i ⊞₂ z i) (field112 i ⊞₂ z i), h9 i, hA i]
    have fn127 : dist (geZeroInv (fun l => g l • (x i ⊞₂ z i)) N) (z i) ≤ κ := by
      refine (abs_le_of_sq_le_sq' ((dist_geZero_eq_gt x2 hi (hx i).1 (hx i).2.1 (hz i) hN).trans (le_trans ?_ hκ)) h8).2
      gcongr
      exact zero_le_nrm _
    have h10 : dist (geZeroInv (fun l => g l • (x i ⊞₂ z i)) N) (geZeroInv (fun l => L.pushforwardDefRFiltration (ν i) (Ψ l ξ)) N) ≤
        τ + dist (field112 i ⊞₂ z i) (L.pushforwardDefRFiltration (ν i) ξ) := dist_geZero_le _ _ _ (by positivity) fun l _ => by
      rw [ev, _root_.dist_smul]
      linarith [dist_triangle (x i ⊞₂ z i) (field112 i ⊞₂ z i) (L.pushforwardDefRFiltration (ν i) ξ), h9 i]
    beta_reduce
    linarith [dist_triangle4_left (geZeroInv (fun l => g l • (x i ⊞₂ z i)) N) (geZeroInv (fun l => L.pushforwardDefRFiltration (ν i) (Ψ l ξ)) N) (z i)
      (L.pushforwardDefRFiltration (ν i) (geZeroInv (fun l => Ψ l ξ) N)), dist_comm (L.pushforwardDefRFiltration (ν i) (geZeroInv (fun l => Ψ l ξ) N))
      (geZeroInv (fun l => L.pushforwardDefRFiltration (ν i) (Ψ l ξ)) N)]
  have sq := pow_le_pow_left₀ (zero_le_sqrtPow _) fn103 2
  have cross := mul_le_mul_of_nonneg_right (field_le_and_mul h h6 hA).1 (show 0 ≤ τ + κ + ε by positivity)
  have x4 := mul_le_mul_of_nonneg_left x3 h6
  rw [distPow_eq_pow_div, distPow_eq_pow_div]
  linarith

end CoreLib.ModP.FintypeZeroIsValidImp
