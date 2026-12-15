module

public import Arithmetic.CoreLib.ModP.DistGeZeroPow
import Arithmetic.CoreLib.ModP.DistSmulProjLineFrobIter

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
open ProjLine
variable {K : Type} [Field K] [Infinite K] {M N : FinSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem dist_zero_mulPow_zero (hM : M.totalOf = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {α α' : M.F}
    (h : RFiltration.Opposite α α') (ϱ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀, ∀ j ≥ j₀, ∀ (e c : ProjLine.OppositePair M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ v ∈ T, RFiltration.Pred64 e.z e.z' (z v)) → RFiltration.Pred64 e.z e.z' α → RFiltration.Pred64 e.z e.z' α' →
      AndStepEq e c (fun m => mulPowDefOppositePairSub p h j (τ m) ϱ) → ∃ j₁, ∀ j' ≥ j₁,
        dist ((zero7 p T z).fn275 j' (0 : K) (mulPowDefOppositePairSub p h j' 0 ϱ))
          ((mulPowDefOppositePairSub p h j' 0 ϱ).eq54.unit2 ((zero7 p T z).fn275 j (0 : K) c)) ≤ ε := by
  obtain ⟨f, hf⟩ := ((Metric.tendsto_nhds.1 (tendsto_eq_gt_frobIter p T z)) (ε / 3) (by positivity)).exists
  obtain ⟨j₀, x2⟩ := eventually_atTop.1 (NSImpIdemMul.dist_smul_projLine_frobIter hM h ϱ f (eqGtSmulEq (Struct34.frobIter K p) T z f).eqGtTheoremPred
    (inv_ne_zero ((Struct34.frobIter K p).zero_lt26 f).ne') (show 0 < ε / 3 by positivity))
  refine ⟨j₀, fun j hj e c τ hτ hz h₁ h₂ hc => ?_⟩
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (x2 j hj e c τ hτ
    (fun u hu => NSImpIdemMul.eqGt_frobIter_step_mapEnd T z f u fun v fn94 a => hu _ (hz v fn94 a)) h₁ h₂ hc)
  refine ⟨j₁, fun j' hj' => (dist_triangle4 _ _ _ _).trans ((add_le_add_three
    ((DefEqEq.dist_le_dist6 ..).trans ((dist_comm ..).trans_le hf.le)) (hj₁ j' hj')
    (((RFiltration.lipschitzWith_one_pushforward _ _ _).dist_le_mul _ _).trans ?_)).trans (add_thirds ε).le)⟩
  rw [NNReal.coe_one, one_mul]
  exact (DefEqEq.dist_le_dist6 ..).trans hf.le
theorem dist_zero_mulPow_field (hM : M.totalOf = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {α α' β β' : M.F}
    (H : OppositeAndModP α α' β β') (hβ : RFiltration.Opposite β' β) (hz : ∀ v ∈ T, RFiltration.Pred64 (α ⊞₂ β) (α' ⊞₂ β') (z v)) {ε : ℝ}
    (hε : 0 < ε) (j₀ h6 : ℕ) : ∃ ϱ ≥ h6, ∃ j ≥ j₀, ∃ j' ≥ j₀, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      dist ((zero7 p T z).fn275 j' (0 : K) (mulPowDefOppositePairSub p H.field78 j' 0 ϱ))
        ((mulPowDefOppositePairSub p H.field78 j' 0 ϱ).eq54.unit2 ((zero7 p T z).fn275 j (0 : K) (mulPowDefOppositePairSub p hβ j θ' ϱ))) ≤ ε := by
  obtain ⟨x2, x3⟩ := pred_and_pred2 H.opposite H.field78 H.pred5.1 H.pred5.2
  obtain ⟨x4, x5⟩ := aux447 H.opposite H.field78 (H.opposite.pred_iff_struct.1 x2) (H.opposite.pred_iff_struct.1 x3)
  have x4 : RFiltration.Opposite (α ⊞₂ β) (α' ⊞₂ β') := x4
  have x6 {x} (h₁ : RFiltration.Pred64 α α' x) (h₂ : RFiltration.Pred64 β β' x) : RFiltration.Pred64 (α ⊞₂ β) (α' ⊞₂ β') x :=
    x4.pred_iff_struct.2 (x5 x (H.opposite.pred_iff_struct.1 h₂) (H.field78.pred_iff_struct.1 h₁))
  have fib (t) : RFiltration.Pred64 (α ⊞₂ β) (α' ⊞₂ β') ((zero7 p T z).eq20 t) := zero_eq_frobLimit p T z t ▸ pred_frobLimit2 p T z t x4 hz
  obtain ⟨x7, J, tendstoAtTop, imp2⟩ := zero_lt_and_ge_exists_oppositePair_fin hM H hβ (zero7 p T z) fib (0 : K) (half_pos hε)
  obtain ⟨j₁, refine⟩ := dist_zero_mulPow_zero (p := p) hM T z H.field78 (max h6 x7) (half_pos hε)
  obtain ⟨e, c, pred5, -, fn199, sum⟩ := imp2 (max h6 x7) (le_max_right _ _) (max j₀ j₁)
  have : Nonempty (Fin J) := ⟨⟨0, tendstoAtTop⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (g := fun _ => ε / 2) Finset.univ_nonempty
    (sum.trans_eq (by simp))
  obtain ⟨j₂, ofCoords⟩ := refine (max j₀ j₁) (le_max_right _ _) e (c i) _
    (fun _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun v fn94 t => pred5 _ (hz v fn94 t))
    (fun t => pred5 _ (x6 H.field78.pred87 x2 t)) (fun t => pred5 _ (x6 H.field78.pred81 x3 t)) (fn199 i)
  have pos : (0 : ℝ) < J := Nat.cast_pos.2 tendstoAtTop
  refine ⟨max h6 x7, le_max_left _ _, max j₀ j₁, le_max_left _ _, max j₀ j₂, le_max_left _ _, (i : ℕ) / J,
    ⟨by positivity, (div_lt_one pos).2 (Nat.cast_lt.2 i.2)⟩, ?_⟩
  have cut := (lipschitzWith_one_unit2 (mulPowDefOppositePairSub p H.field78 (max j₀ j₂) 0 (max h6 x7)).eq54).dist_le_mul_of_le hi
  rw [NNReal.coe_one, one_mul] at cut
  exact (dist_triangle _ _ _).trans ((add_le_add (ofCoords _ (le_max_right _ _)) cut).trans_eq (add_halves ε))

end CoreLib.ModP
