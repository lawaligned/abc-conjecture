module

public import Arithmetic.CoreLib.ProjLine.CarrierEqLeCarrierEqIff
public import Arithmetic.CoreLib.RFiltration.IffConstSubRFiltration
public import Arithmetic.CoreLib.RFiltration.StepLeStepAdd

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ProjLine
open MetricCone
variable {K : Type} [Field K] {M : FinSystem.{0} K}

section Res
variable (A B : M.Sub Unit) (h : B ≤ A)

theorem mem_carrierEq_unit_one (S : M.Sub Unit) (x : Unit × Unit → M.W) :
    x ∈ LatticeSystem.carrierEqAbsExists A B (eq52 A B h Unit S).1 ↔ (fun i => x (i, ())) ∈ (S ⊓ A ⊔ B).1 := by
  have := (aux180 A B h).choose_spec Unit S x
  rwa [boxProd_unit_eq_gt_eq, boxProd_unit_eq_gt_eq] at this
theorem unit_eq_unit2 (S : M.Sub Unit) : eq52 A B h Unit (S ⊓ A) = eq52 A B h Unit S := by
  refine le_antisymm ((eq52 A B h Unit).mono inf_le_left) (carrierEq_le_carrierEq_iff.1 fun x hx => ?_)
  rwa [mem_carrierEq_unit_one, inf_assoc, inf_idem, ← mem_carrierEq_unit_one A B h]
theorem unit_top_eq_top : eq52 A B h Unit ⊤ = ⊤ := by
  obtain ⟨S, hS⟩ := surjective6 A B h Unit ⊤
  exact top_unique (hS ▸ (eq52 A B h Unit).mono le_top)
theorem unit_bot_eq_bot : eq52 A B h Unit ⊥ = ⊥ :=
  ValLattice.eq_bot6 (by rw [FinSystem.eq_dimOf, dimOf_eq_dimOf_eq_eq, bot_inf_eq, bot_inf_eq, sub_self])
theorem theoremSub_step_eq_unit (x : M.F) (a : ℝ) : (theoremSubUnit A B h x).step a = eq52 A B h Unit (x.step a) := rfl
theorem theoremSub {x : M.F} {R : ℝ} (hx : x.Eq5 R) : (theoremSubUnit A B h x).Eq5 R :=
  ⟨fun a ha => by rw [theoremSub_step_eq_unit, hx.low a ha, unit_top_eq_top], fun a ha => by rw [theoremSub_step_eq_unit, hx.high a ha, unit_bot_eq_bot]⟩

end Res

section Chain
variable (C : M.FinAddOne)

theorem mem_carrierEq_defFin_unit (S : M.Sub Unit) (x : Unit × Unit × Fin C.n → M.W) :
    x ∈ LatticeSystem.carrierEqAbsExists _ _ (C.defFinAddEq Unit S).1 ↔
      ∀ j, (fun i => x (i, (), j)) ∈ (S ⊓ C.c j.castSucc ⊔ C.c j.succ).1 := by
  refine ((C.sub_eq_and_top Unit).choose_spec.2.2 S x).trans ?_
  simp only [LatticeSystem.Sub.pow_unit_eq2]

def eqOneZeroTheoremFin (K : Type) [Field K] {n : ℕ} (j : Fin n) : Matrix (Unit × Fin n) Unit K :=
  fun q _ => if q.2 = j then 1 else 0
theorem actOn_eqOne_eq_zero {n : ℕ} (j : Fin n) (y : Unit → M.W) (q : Unit × Fin n) :
    actOn M.W (eqOneZeroTheoremFin K j) y q = if q.2 = j then y () else 0 := by
  simp [actOn_eq_sum_smul, eqOneZeroTheoremFin, ite_smul]

theorem appFintype_castSucc_bot_bot_le : ∃ ρ : ∀ j : Fin C.n, AppFintypeSub (fn148 (C.c j.castSucc) ⊥ bot_le) C.eq53, ∀ S H,
    C.defFinAddEq Unit S ≤ H ↔ ∀ j, (ρ j).app Unit (eq52 (C.c j.castSucc) ⊥ bot_le Unit S) ≤ H := by
  have hA : ∀ j : Fin C.n, (C.c j.castSucc).map (eqOneZeroTheoremFin K j) ≤ LatticeSystem.Sub.piProd fun j : Fin C.n => C.c j.castSucc := by
    rintro j _ ⟨y, hy, rfl⟩
    refine LatticeSystem.Sub.mem_piProd_one_iff_eq_gt.2 fun k => ?_
    simp only [actOn_eqOne_eq_zero]
    split_ifs with hk
    exacts [hk ▸ hy, Submodule.zero_mem _]
  choose ρ hρ using fun j => mem_carrierEq_app_one bot_le C.piProd_fin_eq_gt (eqOneZeroTheoremFin K j) (hA j) (by simp)
  refine ⟨ρ, fun S H => ⟨fun h j => le_trans (carrierEq_le_carrierEq_iff.1 fun x hx => ?_) h,
    fun h => carrierEq_le_carrierEq_iff.1 fun x hx => ?_⟩⟩
  · obtain ⟨y, hy, hx⟩ := (hρ j _ x).1 hx
    rw [mem_carrierEq_unit_one, sup_bot_eq] at hy
    refine (mem_carrierEq_defFin_unit C S x).2 fun k => Submodule.mem_sup.2
      ⟨fun _ => actOn M.W (eqOneZeroTheoremFin K j) (fun u => y ((), u)) ((), k), ?_, _, LatticeSystem.Sub.mem_piProd_one_iff_eq_gt.1 hx k, ?_⟩
    · simp only [actOn_eqOne_eq_zero]
      split_ifs with hk
      exacts [hk ▸ hy, Submodule.zero_mem _]
    · funext i
      simp
  · choose a ha b hb e using fun j => Submodule.mem_sup.1 ((mem_carrierEq_defFin_unit C S x).1 hx j)
    have sum : x = ∑ j, fun q => actOn M.W (eqOneZeroTheoremFin K j) (a j + b j) q.2 := by
      funext q
      simp [actOn_eqOne_eq_zero, e]
    rw [sum]
    refine Submodule.sum_mem _ fun j _ => carrierEq_le_carrierEq_iff.2 (h j) ((hρ j _ _).2
      ⟨fun q => a j q.1, (mem_carrierEq_unit_one _ ⊥ bot_le S _).2 (Submodule.mem_sup_left (ha j)), ?_⟩)
    refine LatticeSystem.Sub.mem_piProd_one_iff_eq_gt.2 fun k => ?_
    simp only [Pi.sub_apply, actOn_eqOne_eq_zero]
    split_ifs with hk
    · simpa [hk] using hb j
    · rw [sub_self]
      exact Submodule.zero_mem _
end Chain

end CoreLib.ProjLine
