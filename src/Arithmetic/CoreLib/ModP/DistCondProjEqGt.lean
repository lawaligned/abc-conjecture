import Arithmetic.CoreLib.ModP.LamLeUpperEndInvPow
import Arithmetic.NSDef.PowLeLam
import Arithmetic.CoreLib.ModP.Lam
import Arithmetic.CoreLib.ModP.CondProjSmulEqGtEqGt2

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSLam
variable [Arithmetic2.NSDef.Def2]
open MetricCone
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : Arithmetic2.NSDef.Lam s n C₀ p)
include h
theorem _root_.Arithmetic2.NSDef.dist_condProj_eq_gt {x x' : (Omega → ZMod (p ^ n)) → W.M.F} {X Y : Omega → ℤ} {Q : ℤ} {E' L₀ : Omega → ZMod (p ^ n)} (hx : EqvIsUniformImp x)
    (hx' : EqvIsUniformImp x') (le : Le x (ofRV W)) (i1 : IsUniform L₀)
    (h6 : prOf (fun ω => L₀ ω ≠ zModDefOmega _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (i2 : IsUniform E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (h8 : prOf (fun ω => E' ω ≠ zModDefOmega _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, IsUniform (paired E₁ E₂) ∧ prOf (fun ω => E₁ ω ≠ zModDefOmega _ X ω ∨ E₂ ω ≠ zModDefOmega _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, IsUniformEqGtAnd s E (fun ω => X ω + Q * Y ω) →
        dist (condProj (fun ω => X ω + Q * Y ω) (x (addMul E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * pow2 s := by
  obtain ⟨x2, x3⟩ := h.fn71 4
  obtain ⟨x4, x5⟩ := h.fn71 3
  set V := fun ω => X ω + Q * Y ω with hV
  have f3 : FactorsThru (zModDefOmega (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, x6, iL, h9⟩ := isUniform_and_indep_paired hi.symm f3 i1
  replace h9 := h9.trans h6
  obtain ⟨u₁, i₁⟩ := isUniform_eq_gt_sub (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) x6 (indep7 iL (factorsThru_paired3 _ _))
    (by tac4)
  refine ⟨_, E', isUniform_paired3 u₁ i2 i₁, ?_, fun E hE => ?_⟩
  · refine (prOf_le_prOf_add_prOf h9 h8 fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, zModDefOmega, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show addMul (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L from funext fun ω => by simp [addMul], eq70,
    condProj_eq_condProj4 iL.symm (factorsThru_paired _ _) (hx'.inPolar _ i2) (hx'.eqv.dependsOnRV i2) ((hx.eqv.dependsOnRV x6).mono (factorsThru_paired3 _ _))]
  have d₁ := dist_condProj_le_mul h.le232 h.log_card_zMod_pow_le hx.eqv (isUniform_zero_eq_gt_one_ge_zero le) x6 hi.2.1 f3 h9 (by linarith)
  have d₂ := imp2 h.le232 h.log_card_zMod_pow_le hx.eqv (isUniform_zero_eq_gt_one_ge_zero le) x6 hE.1
    ((prOf_le_prOf_add_prOf h9 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (condProj V (x L)) (x E) (x L)]
end CoreLib.ModP.NSLam
