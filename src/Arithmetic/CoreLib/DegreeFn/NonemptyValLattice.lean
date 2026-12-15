module

public import Arithmetic.CoreLib.DegreeFn.OneNamespaceGlobalSystem
import Arithmetic.CoreLib.ImpSubFin.FamEqEqLamAddFamEqEqLam

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace DegreeFn
variable {A : GlobalSystem} (d : DegreeFn A)

theorem tendsto_eq_gt {𝒰 : Filter ℕ} {u lam : ℕ → ℕ} (isHomogeneousSubOne2 : Tendsto lam 𝒰 atTop)
    (hu : ∃ c : ℝ, ∀ᶠ J in 𝒰, (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Tendsto (fun J => lam J * Real.log (u J)) 𝒰 atTop := by
  obtain ⟨c, hc⟩ := hu
  have h₁ : Tendsto (fun J => (lam J : ℝ) * (1 / (|c| + 1))) 𝒰 atTop :=
    (tendsto_natCast_atTop_atTop.comp isHomogeneousSubOne2).atTop_mul_const (by positivity)
  refine tendsto_atTop_mono' _ ?_ h₁
  filter_upwards [hc, isHomogeneousSubOne2.eventually_ge_atTop 1] with J tendstoAtTop h1
  have h6 : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have hl : 0 ≤ Real.log (u J) := Real.log_natCast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self c]

theorem nonempty_valLattice (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (isHomogeneousSubOne2 : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.ValLatticePlace2Cls 𝒰 u lam) := by
  let σ : UltrafilterFilterLe := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), tendsto_eq_gt isHomogeneousSubOne2 hu⟩
  have hl : ImpSubFin.Struct11 σ lam := ⟨isHomogeneousSubOne2, hu.imp fun c hc => hc.mono fun J tendstoAtTop => by
    have := mul_le_mul_of_nonneg_left tendstoAtTop (Nat.cast_nonneg (α := ℝ) (lam J))
    change (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J))
    nlinarith⟩
  have e : ∀ J, (lam J : ℝ) ^ 2 * Real.log (u J) = lam J * σ.u J := fun J => by simp only [σ]; ring
  obtain ⟨R⟩ := (ImpSubFin.eqGtEq6 d σ).nonempty5
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ := ValLattice.nonempty_struct4 σ.𝒰 (fun _ => A.M.Sub Unit) 1 (ImpSubFin.totalOf_sub_unit_le A)
  obtain ⟨a, ha⟩ := ImpSubFin.app_eq7 R
  obtain ⟨mv, x2⟩ := a.mul_equiv_eq_appOne
  have field157 : ∀ c y (g : ℕ → RenamingGroup CoordIdx), A.Mul2 lam c y → ∀ n,
      (ImpSubFin.fam R 𝔘).eq55 (ImpSubFin.eqEq6 𝔘 lam fun J => A.toFieldSystem.eqEq9 (g J) (y J)) =
        a.appOneTheoremOne g ((ImpSubFin.fam R 𝔘).eq55 (ImpSubFin.eqEq6 𝔘 lam y)) ∧
      (ImpSubFin.fam R 𝔘).b (ImpSubFin.eqEq6 𝔘 lam fun J => A.toFieldSystem.eqEq9 (g J) (y J)) (a.appOneTheoremOne g n) =
        (ImpSubFin.fam R 𝔘).b (ImpSubFin.eqEq6 𝔘 lam y) n := fun c y g hy n => by
    obtain ⟨γ₀, γ, h₀, h₁, -, h₂⟩ := ImpSubFin.cls_eq_cls_eq_gt_app_unit R 𝔘 a ha g
    have : (ImpSubFin.eqEq6 𝔘 lam fun J => A.toFieldSystem.eqEq9 (g J) (y J)) = γ (ImpSubFin.eqEq6 𝔘 lam y) :=
      RFiltration.ext (funext fun β => by rw [h₁, ImpSubFin.eqEq_lam_eq_gt_eqEq_step_eq 𝔘 hl hy g h₀])
    rw [this]
    exact h₂ _ n
  refine ⟨{ 𝔏 := 𝔏, v := ImpSubFin.fam R 𝔘, cls := ImpSubFin.eqEq6 𝔘 lam, mv := mv
            mem3 := fun g n hn => (x2 g n).symm ▸ ImpSubFin.appOne_mem_closure_points2 R a ha g hn
            eq76 := fun g n => (x2 g n).symm ▸ a.fn269 g n.pt.2
            eq78 := fun g => (x2 g _).trans (a.appOne_eq2 g)
            lamLam := fun c y z => ImpSubFin.lamLam 𝔘 hl
            lamTendstoEq := fun c y => ImpSubFin.lamTendstoEq 𝔘 hl
            lamLam2 := fun c y z => ImpSubFin.lamLam2 𝔘 hl
            lam3 := fun c y z ξ hy hz => ImpSubFin.lam3 𝔘 hl hy hz ξ
            impRenamingGroupCoordIdx := fun c y g hy => (field157 c y g hy PosPath.o).1.trans (x2 g _).symm
            field154 := fun c y g n hy => (x2 g n).symm ▸ (field157 c y g hy n).2
            impGeZero := fun c y z r' r x ξ h hx => ?_
            mulLamImp := fun c y z κ hy hz h => ImpSubFin.fam_eqEq_lam_add_fam_eqEq_lam R 𝔘 hl hy hz (by simpa only [e] using h) }⟩
  simp only [e]
  refine ImpSubFin.tendsto_eq_gt_div_lam_mul R 𝔘 hl h (hx.congr' ?_)
  filter_upwards [isHomogeneousSubOne2.eventually_ge_atTop 1] with J h1
  have : (lam J : ℝ) ≠ 0 := by positivity
  simp only [σ]
  rw [mul_div_mul_left _ _ this]

end DegreeFn
end CoreLib
