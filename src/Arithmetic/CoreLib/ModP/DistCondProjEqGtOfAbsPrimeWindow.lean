import Arithmetic.CoreLib.ModP.DistLeMulAddMulSqrtBinEntropy
import Arithmetic.CoreLib.ModP.DistEqGtSubMulToIntUpperEnd
import Arithmetic.CoreLib.ModP.CondProjSmulEqGtEqGt2
import Arithmetic.CoreLib.ModP.NrmSmulOfRVLe
import Arithmetic.NSDef.PowLeLam
import Arithmetic.CoreLib.ModP.DistCondProjEqGt
import Arithmetic.CoreLib.ModP.Lam
import Arithmetic.CoreLib.ModP.DistCondProjSmulOfRVOfExistsAbs

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
variable [Arithmetic2.NSDef.Def2]
open MetricCone NSLam
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.Arithmetic2.NSDef.dist_condProj_eq_gt_of_abs_primeWindow (c : ℕ)
    [Arithmetic2.NSDef.Pred12 (n : ℝ)] [Arithmetic2.NSDef.Pred12 (C₀ : ℝ)] (h6 : 4 * c + 5 ≤ Arithmetic2.NSDef.Def2.be) : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ (p : PrimeWindow C₀ s.J) (W : ModPSystem p.1) [W.IsDense]
    (x x' : (Omega → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : Omega → ℤ) (Q : ℤ) (E' : Omega → ZMod ((p.1 : ℕ) ^ n)),
    EqvIsUniformImp x → EqvIsUniformImp x' → Le x (ofRV W) → Le x' (ofRV W) → Loc X → Loc Y → Pred4 s n C₀ (fun ω => X ω + Q * Y ω) →
    IsUniform E' → Indep E' (fun ω => X ω + Q * Y ω) → prOf (fun ω => E' ω ≠ zModDefOmega _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, IsUniform (paired E₁ E₂) ∧ prOf (fun ω => E₁ ω ≠ zModDefOmega _ X ω ∨ E₂ ω ≠ zModDefOmega _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, IsUniformEqGtAnd s E (fun ω => X ω + Q * Y ω) →
        dist (condProj (fun ω => X ω + Q * Y ω) (x (addMul E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.lamInvPow c := by
  filter_upwards [Arithmetic2.NSDef.lam_one n h₀,
    Arithmetic2.NSDef.lam_pow_mul_pow_le_lamInv (c + 1) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.mul_lam_pow_mul_lamInv_add_one 8 0 c (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.le_lam 1 (Arithmetic2.NSDef.le204 (by norm_num))]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ fn218 x2 hi x3
  clear h6
  obtain ⟨L₀, x4, x5⟩ := fn218.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := Arithmetic2.NSDef.dist_condProj_eq_gt (num p) hx hx' le x4 x5 x2 hi x3
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (zero_le_pow2 s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end CoreLib.ModP
