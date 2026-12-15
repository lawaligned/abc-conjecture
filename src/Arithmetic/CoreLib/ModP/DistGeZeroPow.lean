module

public import Arithmetic.CoreLib.ModP.MulPowDefOppositePairSub
import Arithmetic.CoreLib.ModP.InnerUnitMulPowSubLeInnerUnit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
open ProjLine
variable {K : Type} [Field K] {M N : FinSystem.{0} K} {p : ℕ} [Fact p.Prime]
variable {n n' : M.F} (h : RFiltration.Opposite n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ)
theorem mulPow_eq_mul_pow_ge_zero_pow : (mulPowDefOppositePairSub p h j θ ϱ).z = fn54 (ϱ * p ^ j) ((((p : ℝ≥0) ^ j) • n).aux30 θ) :=
  (oppositeRange_ge_zero_pow p h j θ ϱ).z
theorem pred_mulPow {x} (hx : RFiltration.Pred64 n n' x) : RFiltration.Pred64 (mulPowDefOppositePairSub p h j θ ϱ).z (mulPowDefOppositePairSub p h j θ ϱ).z' x :=
  (oppositeRange_ge_zero_pow p h j θ ϱ).pred5 hx
theorem pred_mulPow_and_pred_mulPow : RFiltration.Pred64 n n' (mulPowDefOppositePairSub p h j θ ϱ).z ∧ RFiltration.Pred64 n n' (mulPowDefOppositePairSub p h j θ ϱ).z' :=
  (oppositeRange_ge_zero_pow p h j θ ϱ).aux25
theorem pred_mulPow_and_pred {u u'} (hu : RFiltration.Opposite u u') (h₁ : RFiltration.Pred64 u u' n) (h₂ : RFiltration.Pred64 u u' n') :
    RFiltration.Pred64 u u' (mulPowDefOppositePairSub p h j θ ϱ).z ∧ RFiltration.Pred64 u u' (mulPowDefOppositePairSub p h j θ ϱ).z' :=
  (oppositeRange_ge_zero_pow p h j θ ϱ).pred_and_pred6 hu h₁ h₂
theorem mulPow_eq_mulPow_and (φ : M.toLatticeSystem.Hom N.toLatticeSystem) (hφ : ∀ A : M.Sub Unit, FinSystem.dimOf (M := N) (φ.app Unit A) = FinSystem.dimOf A)
    (h' : RFiltration.Opposite (FinSystem.fn101 φ hφ n) (FinSystem.fn101 φ hφ n')) :
    (mulPowDefOppositePairSub p h' j θ ϱ).z = FinSystem.fn101 φ hφ (mulPowDefOppositePairSub p h j θ ϱ).z ∧
      (mulPowDefOppositePairSub p h' j θ ϱ).z' = FinSystem.fn101 φ hφ (mulPowDefOppositePairSub p h j θ ϱ).z' := by
  have hz : (mulPowDefOppositePairSub p h' j θ ϱ).z = FinSystem.fn101 φ hφ (mulPowDefOppositePairSub p h j θ ϱ).z := by
    rw [mulPow_eq_mul_pow_ge_zero_pow, mulPow_eq_mul_pow_ge_zero_pow]
    exact (pushforward_smul_aux_eq _ _ _ _ _ θ n).symm
  exact ⟨hz, (oppositeRange_ge_zero_pow p h' j θ ϱ).eq391 (hz ▸ (opposite10 φ hφ).2 (mulPowDefOppositePairSub p h j θ ϱ).opposite2)
    ((pred82 φ hφ).2 (pred_mulPow_and_pred_mulPow h j θ ϱ).2)⟩
theorem dist_ge_zero_pow (hM : M.totalOf = 1) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    dist (((p : ℝ≥0) ^ j)⁻¹ • (mulPowDefOppositePairSub p h j θ ϱ).z) n ≤ dist n (n.aux11 ϱ) + 2 / p ^ j ∧
      dist (((p : ℝ≥0) ^ j)⁻¹ • (mulPowDefOppositePairSub p h j θ ϱ).z') n' ≤ dist n (n.aux11 ϱ) + 2 / p ^ j := by
  simpa using (oppositeRange_ge_zero_pow p h j θ ϱ).dist_le4 hM (inv_ne_zero (ge_zero_pow_inv p j) ∘ (inv_inv _).trans)
    (abs_le.2 ⟨by linarith [hθ.1], hθ.2.le⟩) (ϱ := ϱ) (by rw [mul_comm]; simp)
theorem dist_le_dist_aux (h8 : M.totalOf = 1) {x y : M.F} {η : ℝ} (hxy : ∀ t, ModularVal.spread (x.step t) (y.step t) ≤ η)
    (A : ℝ≥0) : dist x y ≤ dist x (x.aux11 A) + dist y (y.aux11 A) + 2 * A * √η :=
  RFiltration.dist_le_dist_aux_add_dist_aux hxy A
variable [Infinite K] [CharP K p] [PerfectRing K p]
variable {α α' β β' : M.F}
theorem zero_lt_and_ge_exists_oppositePair_fin (hM : M.totalOf = 1) (H : OppositeAndModP α α' β β') (hβ : RFiltration.Opposite β' β) (ξ : CurveReduction p M)
    (hξ : ∀ t, RFiltration.Pred64 (α ⊞₂ β) (α' ⊞₂ β') (ξ.eq20 t)) (s : OnePoint K) {ε : ℝ} (hε : 0 < ε) :
    ∃ n2 J : ℕ, 0 < J ∧ ∀ ϱ ≥ n2, ∀ j, ∃ (e : ProjLine.OppositePair M) (c : Fin J → ProjLine.OppositePair M),
      (∀ S, RFiltration.Pred37 (α ⊞₂ β) (α' ⊞₂ β') S → RFiltration.Pred37 e.z e.z' S) ∧
      (∃ (κ : ℝ≥0) (R : ℕ), e.z = fn54 R (κ • (α ⊞₂ β))) ∧
      (∀ i, AndStepEq e (c i) fun m => mulPowDefOppositePairSub p H.field78 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.fn275 j s (c i)) (ξ.fn275 j s (mulPowDefOppositePairSub p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  obtain ⟨n2, J, tendstoAtTop, main⟩ := zero_lt_and_ge (p := p) hM H hβ ξ hξ s hε
  refine ⟨n2, J, tendstoAtTop, fun ϱ h6 j => ?_⟩
  obtain ⟨e, c, κ, R, -, he, hc, imp2⟩ := main ϱ h6 j
  exact ⟨e, c, he.pred6, ⟨κ, R, by rw [he.z, RFiltration.aux_zero_eq2]⟩, hc, imp2⟩
theorem inner__unit_mulPow_sub (hM : M.totalOf = 1) (H : OppositeAndModP α α' β β') (hβ : RFiltration.Opposite β' β) (ξ : CurveReduction p M)
    (hξ : ∀ t, RFiltration.Pred64 (α ⊞₂ β) (α' ⊞₂ β') (ξ.eq20 t)) (s : OnePoint K) (d : FinSystem.FintypeSubImp M N)
    (hd : RFiltration.Opposite (d.unit2 (α ⊞₂ β)) (d.unit2 (α' ⊞₂ β'))) (z : N.F)
    (hz : RFiltration.Pred64 (d.unit2 (α ⊞₂ β)) (d.unit2 (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ n2 : ℕ, ∀ ϱ ≥ n2, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      inner_ (d.unit2 (ξ.fn275 j s (mulPowDefOppositePairSub p hβ j θ' ϱ))) z - ε ≤ inner_ (d.unit2 (ξ.fn275 j s (mulPowDefOppositePairSub p H.field78 j θ ϱ))) z := by
  obtain ⟨n2, main⟩ := inner__unit_mulPow_sub_le_inner__unit (p := p) hM H hβ ξ hξ s d hd z hz hε
  exact ⟨n2, fun ϱ h6 j => (main ϱ h6 j).imp fun θ hθ => ⟨hθ.1, θ, hθ⟩⟩

end CoreLib.ModP
