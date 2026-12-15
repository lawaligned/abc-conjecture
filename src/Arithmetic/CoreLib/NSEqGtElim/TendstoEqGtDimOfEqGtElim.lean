module

public import Arithmetic.CoreLib.FiniteEqEqGt

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace CoreLib.NSEqGtElim
universe u

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {A : Type}

private theorem eq_gt_elim_top (Z : A → Prop) (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    ∃ (v' : Matrix ρ κ ℤ) (a' : κ → Option ({a // ¬Z a} × ℝ)), ∀ (P : FinSystem.{u} ℚ) (y : A → P.F),
      (∀ a, Z a → y a = 0) → LatticeSystem.Sub.fn46 v (fun k => (a k).elim ⊤ (oneStepCoreLib y)) =
        iSupAlongEq v' fun k => (a' k).elim ⊤ (oneStepCoreLib fun a => y a.1) := by
  classical
  obtain ⟨w, hw⟩ := eq_castMat.{u} v
  refine ⟨fun j k => if ∃ p ∈ a k, Z p.1 ∧ 0 < p.2 then 0 else w j k,
    fun k => (a k).bind fun p => if h : Z p.1 then none else some (⟨p.1, h⟩, p.2), fun P y hy => ?_⟩
  rw [hw, ← iSup_eq_castMat]
  refine iSup_congr fun k => ?_
  beta_reduce
  rcases a k with _ | ⟨x, b⟩
  · simp
  by_cases hx : Z x
  · rcases le_or_gt b 0 with hb | hb
    · simp [hx, hb, hb.not_gt, oneStepCoreLib, hy x hx, RFiltration.zero_rFiltration_step_zero]
    · simp only [hx, hb, hb.not_ge, oneStepCoreLib, hy x hx, RFiltration.zero_rFiltration_step_zero, Option.elim_some, Option.mem_def,
        Option.some.injEq, exists_eq_left', and_self, ite_true, ite_false, Int.cast_zero, LatticeSystem.Sub.along,
        LatticeSystem.Sub.bot_sub_map_eq]
      exact (LatticeSystem.Sub.map_zero_matrix_eq _).symm
  · simp [hx, oneStepCoreLib]

theorem tendsto_eq_gt_dimOf_eq_gt_elim {I : Type*} (l : Filter I) (M : I → FinSystem.{u} ℚ) (hM : ∀ i, (M i).totalOf = 1)
    (y : ∀ i, A → (M i).F) (N : FinSystem.{u} ℚ) (hN : N.totalOf = 1) (z : A → N.F) (Z : A → Prop) {a₀ : A} (h₀ : Z a₀)
    (hy : ∀ i a, Z a → y i a = 0) (hz : ∀ a, Z a → z a = 0) (field57 : ∀ a, ¬Z a → ∀ b, (z a).lawOn {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A) (β : κ → ℝ),
      ExistsEqOne v → Tendsto (fun i => fn254 v (fun k => y i (a k)) β) l (𝓝 (fn254 v (fun k => z (a k)) β)))
    (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => FinSystem.dimOf (M := M i) (LatticeSystem.Sub.fn46 v fun k => (a k).elim ⊤ (oneStepCoreLib (y i)))) l
      (𝓝 (FinSystem.dimOf (M := N) (LatticeSystem.Sub.fn46 v fun k => (a k).elim ⊤ (oneStepCoreLib z)))) := by
  obtain ⟨v', a', e⟩ := eq_gt_elim_top.{u} Z v a
  rw [e N z hz]
  refine (tendsto_eq_gt_dimOf2 (A := {a // ¬Z a}) l M hM (fun i a => y i a.1) N hN (fun a => z a.1)
    (fun a => field57 a.1 a.2) (fun w c β hw => ?_) v' a').congr fun i => by rw [e (M i) (y i) (hy i)]
  have read : ∀ {P : FinSystem.{u} ℚ} (x : A → P.F), x a₀ = 0 →
      (fun k => (c k).elim 0 fun a => x a.1) = fun k => x ((c k).elim a₀ Subtype.val) := fun x hx =>
    funext fun k => by cases c k <;> simp [hx]
  rw [read z (hz a₀ h₀)]
  exact (h w _ β hw).congr fun i => by rw [read (y i) (hy i a₀ h₀)]

theorem eq_gt_unit_eq2 {K : Type} [Field K] {M N : FinSystem.{u} K} {φ : M.toLatticeSystem.Hom N.toLatticeSystem} (hφ : FinSystem.FintypeSubDimOf φ)
    (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) :
    fn254 v (fun k => FinSystem.fn101 φ (hφ Unit) (y k)) β = fn254 v y β := by
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [dimOfEqGt, iSup_eq_castMat, LatticeSystem.Sub.fn46, FinSystem.step_eq_app_unit, ← φ.app_along_eq_app, ← φ.app_sup_eq_sup, hφ ρ]

end CoreLib.NSEqGtElim
