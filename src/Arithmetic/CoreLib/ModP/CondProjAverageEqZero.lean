module

public import Arithmetic.CoreLib.ModP.AlmostAllLamInvPrimeWindowEq
public import Arithmetic.CoreLib.ModP.InPolarOfRV
public import Arithmetic.CoreLib.RFiltration.AverageEqZero
import Arithmetic.CoreLib.RFiltration.StepLeStepAdd
import Arithmetic.CoreLib.RFiltration.DistAuxEqAbs

@[expose] public section

open scoped NNReal
noncomputable section
namespace CoreLib.ModP.Pred28
open MetricCone Convexity

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] {𝒦 : Set X}

theorem nrm_proj_pow_eq (h : ZeroZero 𝒦) (hc : IsClosed 𝒦) (z : X) :
    nrm (proj 𝒦 z) ^ 2 = nrm z ^ 2 - dist z (proj 𝒦 z) ^ 2 := by
  rw [dist_pow_eq_pow_add, (proj_mem_and_inner_ h hc z).2.1]
  ring

theorem nrm_proj_le_nrm (h : ZeroZero 𝒦) (hc : IsClosed 𝒦) (z : X) : nrm (proj 𝒦 z) ≤ nrm z :=
  (sq_le_sq₀ (zero_le_nrm _) (zero_le_nrm _)).1 (by rw [nrm_proj_pow_eq h hc]; exact sub_le_self _ (sq_nonneg _))

omit [Convexity X] in
theorem nrm_le_nrm_add_dist (x y : X) : nrm x ≤ nrm y + dist x y := (dist_triangle x y 0).trans_eq (add_comm _ _)

theorem nrm_le_nrm_add_nrm (x y : X) : nrm (x ⊞₂ y) ≤ nrm x + nrm y := by
  simpa [nrm] using dist_dist2 x y 0 0

theorem pow_mul_nrm_pow (h : ZeroZero 𝒦) (hc : IsClosed 𝒦) {u g : X} (hg : g ∈ 𝒦) {ϱ κ : ℝ} (h6 : 0 ≤ ϱ) (hκ : 0 ≤ κ)
    (low : ϱ * nrm g ^ 2 - κ * nrm g ≤ inner_ u g) : ϱ ^ 2 * nrm g ^ 2 - 2 * κ * ϱ * nrm g ≤ nrm (proj 𝒦 u) ^ 2 := by
  have up : inner_ u g ≤ nrm (proj 𝒦 u) * nrm g :=
    ((proj_mem_and_inner_ h hc u).2.2.1 g hg).trans ((le_abs_self _).trans (abs_inner__abs_le_nrm_mul_nrm _ _))
  rcases (zero_le_nrm g).eq_or_lt with h₀ | pos
  · simp [← h₀, sq_nonneg]
  have lin : ϱ * nrm g - κ ≤ nrm (proj 𝒦 u) := le_of_mul_le_mul_right (by linarith) pos
  have : 0 ≤ ϱ * nrm g := by positivity
  rcases le_total (ϱ * nrm g) κ with hle | hle
  · nlinarith [sq_nonneg (nrm (proj 𝒦 u))]
  · nlinarith [sq_nonneg κ, pow_le_pow_left₀ (sub_nonneg.2 hle) lin 2]
end Cone

variable {K : Type} [Field K] {W : FieldSystem K} {Γ : Type}

theorem totalOf_eq_one (W : FieldSystem K) : totalOf (W.M.Sub Unit) = 1 := W.mass

theorem dist_average_eq_abs_average_abs (x : W.M.F) : dist x.average2 x = |x.average| := by
  rw [RFiltration.average2, RFiltration.dist_aux_eq_abs (totalOf_eq_one W), abs_neg]

theorem dist_condProj_le_dist2 (Z : Omega → Γ) (x y : W.M.F) : dist (condProj Z x) (condProj Z y) ≤ dist x y := by
  simpa [condProj] using (lipschitzWith_one_proj ((zeroZero_abs_dependsOnRV_and Z).1.isClosedConvex (zeroZero_abs_dependsOnRV_and Z).2)).dist_le_mul x y

theorem dependsOnRV_condProj (Z : Omega → Γ) (x : W.M.F) : DependsOnRV Z (condProj Z x) := (proj_mem_and_inner_ (zeroZero_abs_dependsOnRV_and Z).1 (zeroZero_abs_dependsOnRV_and Z).2 x).1

theorem condProj_average_eq_zero (Z : Omega → Γ) {x : W.M.F} (hx : x.average = 0) : (condProj Z x).average = 0 := by
  have fix : DependsOnRV Z (condProj Z x).average2 := fun g hg => by
    rw [RFiltration.average2, W.smul_eq11, W.eqEq_aux_eq_eqEq_aux, ← W.smul_eq11, dependsOnRV_condProj Z x g hg]
  have imp2 : dist x (condProj Z x).average2 ≤ dist x (condProj Z x) := by
    rw [dist_comm, dist_comm x]
    exact (dist_average_le_dist_average (totalOf_eq_one W) _ hx).1
  have e : (condProj Z x).average2 = condProj Z x := eq_proj ((zeroZero_abs_dependsOnRV_and Z).1.isClosedConvex (zeroZero_abs_dependsOnRV_and Z).2) fix imp2
  rw [← e, RFiltration.average_eq_zero5 (totalOf_eq_one W)]

theorem nrm_projAbs_le_nrm_projAbs {A : GlobalSystem} (u : A.M.F) : nrm (projAbsRenSmul u) ≤ |u.average| := by
  obtain ⟨inv, self, -⟩ := proj_mem_and_inner_ (X := A.M.F) zeroZero_abs_renSmul_and.1 zeroZero_abs_renSmul_and.2 u
  change inner_ u (projAbsRenSmul u) = nrm (projAbsRenSmul u) ^ 2 at self
  have average2 : inner_ u.average2 (projAbsRenSmul u) ≤ 0 := inPolar3 (RFiltration.average_eq_zero5 (totalOf_eq_one _) u) _ inv
  rw [RFiltration.average2, RFiltration.inner__aux_eq_inner_, self] at average2
  have mean : u.average * (projAbsRenSmul u).average ≤ |u.average| * nrm (projAbsRenSmul u) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (RFiltration.abs_average_abs_le_nrm (totalOf_eq_one _) _) (abs_nonneg _)
  rcases (zero_le_nrm (projAbsRenSmul u)).eq_or_lt with h₀ | pos
  · exact h₀ ▸ abs_nonneg _
  · exact le_of_mul_le_mul_right (by linarith) pos

end CoreLib.ModP.Pred28
