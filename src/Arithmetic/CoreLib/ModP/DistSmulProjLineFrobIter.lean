module

public import Arithmetic.CoreLib.ModP.SpreadZeroMulPowZero
public import Arithmetic.CoreLib.RFiltration.InnerConstEqMul

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSImpIdemMul
open MetricCone ProjLine
variable {K : Type} [Field K] [Infinite K] {M : FinSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem dist_aux_eq_dist_aux {L L' : Type*} [ValLattice L] [ValLattice L'] {x : RFiltration L} {y : RFiltration L'} (h : x.lawOn = y.lawOn) (A : ℝ≥0) :
    dist x (x.aux11 A) = dist y (y.aux11 A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, RFiltration.dist_aux_pow_eq_integral_max_abs, RFiltration.dist_aux_pow_eq_integral_max_abs, h]

theorem eqPt_step_mapEnd_le (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (R : ℕ) (u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem')
    (hu : ∀ v ∈ T, ∀ a, ((z v).step a).mapEnd u ≤ (z v).step a) (a : ℝ) (q : ℕ) :
    (((eqPtMatrixSymm T z R).eqGtTheoremPred.step a).b q).mapEnd u ≤ ((eqPtMatrixSymm T z R).eqGtTheoremPred.step a).b q := by
  refine (mapEnd_le_and_add _ u fun v b => ?_).2.1 _ q
  simp only [eqPtMatrixSymm, fn54, RFiltration.aux_step_eq_step_add_mul_sub, RFiltration.aux_step_eq_le]
  split_ifs
  · exact le_top
  · exact hu _ (T.equivFin.symm v).2 _
  · exact pred_one_iff_mapEnd.1 fun _ hx =>
      LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero.2 (funext fun i => by rw [LatticeSystem.Sub.mem_bot_sub_one_iff_eq_zero.1 hx]; exact map_zero _)
theorem eqGt_frobIter_step_mapEnd (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem')
    (hu : ∀ v ∈ T, ∀ a, ((z v).step a).mapEnd u ≤ (z v).step a) (a : ℝ) (q : ℕ) :
    (((eqGtSmulEq (Struct34.frobIter K p) T z f).eqGtTheoremPred.step a).b q).mapEnd u ≤ ((eqGtSmulEq (Struct34.frobIter K p) T z f).eqGtTheoremPred.step a).b q := by
  refine eqPt_step_mapEnd_le _ _ _ u (fun v fn94 b => ?_) a q
  simp only [Finset.mem_image] at fn94
  obtain ⟨w, hw, rfl⟩ := fn94
  rw [Struct34.eq196, RFiltration.smul_step_step ((Struct34.frobIter K p).zero_lt26 f).ne']
  exact hu w hw _

theorem dist_smul_projLine_frobIter (hM : M.totalOf = 1) {α α' : M.F} (h : RFiltration.Opposite α α') (ϱ f : ℕ) (b : Struct21 M) {t : ℝ≥0} (ht : t ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ (e c : ProjLine.OppositePair M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toLatticeSystem.carrierEqAbsExistsMemMul_mem', (∀ S, RFiltration.Pred37 e.z e.z' S → S.mapEnd u ≤ S) →
        ∀ a q, ((b.step a).b q).mapEnd u ≤ (b.step a).b q) →
      RFiltration.Pred64 e.z e.z' α → RFiltration.Pred64 e.z e.z' α' → AndStepEq e c (fun m => mulPowDefOppositePairSub p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        dist (DefEqEq.fn275 (t • b.projLineCoreLib (Struct34.frobIter K p) f) j' (0 : K) (mulPowDefOppositePairSub p h j' 0 ϱ))
          ((mulPowDefOppositePairSub p h j' 0 ϱ).eq54.unit2 (DefEqEq.fn275 (t • b.projLineCoreLib (Struct34.frobIter K p) f) j (0 : K) c)) ≤ ε := by
  obtain ⟨A, hA⟩ := ((RFiltration.tendsto_eq_gt_dist_aux_atTop_zero (t • b.projLineCoreLib (Struct34.frobIter K p) f)).eventually_le_const
    (show 0 < ε / 4 by positivity)).exists
  have hη : 0 < ε / (4 * (A + 1)) := by positivity
  have := b.fin.to_subtype
  have all := eventually_all.2 fun X : Set.range b.step =>
    spread_zero_mulPow_zero (p := p) h ϱ f (X := X) (X.2.elim fun a ha => ha ▸ b.deg a) (pow_pos hη 2)
  filter_upwards [all] with j hj e c τ hτ hb h₁ h₂ hc
  have all' := eventually_all.2 fun X : Set.range b.step =>
    hj X e c τ hτ (fun u hu => X.2.elim fun a ha => ha ▸ hb u hu a) h₁ h₂ hc
  filter_upwards [all'] with j' hj'
  refine (dist_le_dist_aux hM (η := (ε / (4 * (A + 1))) ^ 2) (fun a => ?_) A).trans ?_
  · have step : (t • b.projLineCoreLib (Struct34.frobIter K p) f).step a = Pred36.gen _ f (b.step (a / t)) (b.deg _) := RFiltration.smul_step_step ht _ a
    have := hj' ⟨_, a / t, rfl⟩
    rw [← step] at this
    exact this
  · rw [dist_aux_eq_dist_aux (DefEqEq.lawOn_eq_lawOn8 ..),
      dist_aux_eq_dist_aux (x := FinSystem.FintypeSubImp.unit2 ..) ((RFiltration.pushforward_lawOn_eq_lawOn ..).trans (DefEqEq.lawOn_eq_lawOn8 ..)),
      Real.sqrt_sq hη.le]
    have : 2 * (A : ℝ) * (ε / (4 * (A + 1))) ≤ ε / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    simp only [NNReal.coe_natCast]
    linarith
end CoreLib.ModP.NSImpIdemMul
