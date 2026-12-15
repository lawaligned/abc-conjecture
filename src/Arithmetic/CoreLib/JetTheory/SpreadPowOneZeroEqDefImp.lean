module

public import Arithmetic.CoreLib.JetTheory.CardOneDepEq
import Arithmetic.CoreLib.JetTheory.AbsMulDimOfLe

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.TransferProp
open FinSystem LatticeSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace Struct47
variable (S : Struct47 dep)
theorem alg_le_eqGt_and (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.X.Alg S.P ≤ S.eqGtOneDepZero z T θ ∧ S.eqGtOneDepZero z T θ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.alg_le⟩
theorem alg_le_zeroEq_and (ω : ι → ℝ≥0) (γ : ℝ) : S.X.Alg S.P ≤ S.zeroEqGtOneAlg ω γ ∧ S.zeroEqGtOneAlg ω γ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.alg_le⟩
theorem along_equivFun_le_powOne {t C₀} (h : S.GeneralPosition t C₀) (φ : Jet.Alg (Fpbar S.p) dep) {Z : S.Ω.Sub Unit} (eqGt5 : S.X.Alg S.P ≤ Z)
    (hφ : (S.fn237 t).mapEnd (S.h.ϱ φ) ≤ S.m.lift Z) :
    (S.fn237 t).along (S.h.bas.equivFun (S.h.π S.P.N φ)) ≤ S.powOneComapLift t Z := by
  set v := S.h.bas.equivFun (S.h.π S.P.N φ)
  have statement_eq : S.h.π S.P.N (∑ a, v a • MvPolynomial.monomial a.1 1) = S.h.π S.P.N φ := by
    simp only [map_sum, map_smul, ← S.h.basEqMonomial]
    exact S.h.bas.sum_equivFun _
  have field35 : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ NSGroupRing.carrierEqAbs7 S t (S.m.lift (S.X.Alg S.P)) := by
    refine NSGroupRing.dep_fpbar_one_le h ((S.h.dist.ker _ S.le233).le ?_)
    rw [LinearMap.mem_ker, map_sub, statement_eq, sub_self]
  have φ1 : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ NSGroupRing.carrierEqAbs7 S t (S.m.lift Z) := le_trans field35 (S.m.mono eqGt5)
  exact NSGroupRing.along_le_powOne (((NSGroupRing.carrierEqAbs7 S t (S.m.lift Z)).sub_mem_iff_right hφ).1 φ1)
private theorem defImp_map_le_powOne {t C₀} (h : S.GeneralPosition t C₀) {U : Submodule (Fpbar S.p) (Jet.Alg (Fpbar S.p) dep)}
    {Z : S.Ω.Sub Unit} (eqGt5 : S.X.Alg S.P ≤ Z) (hU : U ≤ NSGroupRing.carrierEqAbs7 S t (S.m.lift Z)) :
    S.defImp t (U.map (S.h.π S.P.N)) ≤ S.powOneComapLift t Z := by
  refine le_iff_mem_along.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.along_equivFun_le_powOne h φ eqGt5 (hU hφ)
theorem defImp_annihDep_sub_mul {t C₀} (h : S.GeneralPosition t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.defImp t (S.annihDepFpbarVanishAtDep z T (θ - 3 * Fintype.card (Jet.VarT dep) * S.P.Δ)) ≤ S.powOneComapLift t (S.eqGtOneDepZero z T θ) := by
  rw [annihDepFpbarVanishAtDep, ← S.h.dist.leImpFinset _ S.le233]
  exact S.defImp_map_le_powOne h (S.alg_le_eqGt_and z T θ).1 (NSGroupRing.restrictSupport_dep_fpbar_indWt h z T θ)
theorem defImp_annihDep_le_powOne {t C₀} (h : S.GeneralPosition t C₀) (ω : ι → ℝ≥0) (γ : ℝ) : S.defImp t (S.annihDepFpbar ω γ) ≤ S.powOneComapLift t (S.zeroEqGtOneAlg ω γ) := by
  rw [annihDepFpbar, ← S.h.dist.field35 _ S.le233 _ fun l => (ω l).coe_nonneg]
  exact S.defImp_map_le_powOne h (S.alg_le_zeroEq_and ω γ).1 (NSGroupRing.dep_fpbar_eq_gt h ω γ)
theorem dimOf_eqGt_sub_dimOf_alg_le_one (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : dimOf (S.eqGtOneDepZero z T θ) - dimOf (S.X.Alg S.P) ≤ (fn61 (one11 dep) S.κ).real
    (S.P.interAbsEq (absZeroLeAndSum (fun β => fn126 (fn216 dep T) β) (θ + Fintype.card (Jet.VarT dep) * S.P.Δ) S.P.N)) :=
  NSGroupRing.dimOf_zero_card_mul S.X S.P (by linarith [S.le235]) _ _ θ
theorem dimOf_zeroEq_sub_dimOf (ω : ι → ℝ≥0) (γ : ℝ) : dimOf (S.zeroEqGtOneAlg ω γ) - dimOf (S.X.Alg S.P) ≤
    S.X.relAlgDef S.P - (fn61 (one11 dep) S.κ).real (S.P.interAbsEq (absZeroLeAndSum (fun β => ω β.1.1) (γ - 1) S.P.N)) :=
  NSGroupRing.dimOf_zero_alg_sub S.X S.P _ γ
end Struct47
theorem spread_powOne_eqGt_defImp (dep : ι → ℕ) (C₀ : ℝ) : ExistsZeroLeAndZero dep fun S C => ∀ t, S.GeneralPosition t C₀ → ∀ z T θ, (fn216 dep T).Nonempty →
    ModularVal.spread (S.powOneComapLift t (S.eqGtOneDepZero z T θ)) (S.defImp t (S.annihDepFpbarVanishAtDep z T θ)) ≤ C * S.P.ε * S.X.relAlgDef S.P := by
  obtain ⟨C₁, ε₀, hC₁, hε₀, powOneComapLift⟩ := of_existsZero_eq dep C₀
  obtain ⟨C₂, hC₂, eqGt8⟩ := NSGroupRing.add9 dep
  obtain ⟨C₃, arg43, count⟩ := NSGroupRing.abs_mul_dimOf_le dep C₀
  refine ⟨C₁ + 20 * Fintype.card (Jet.VarT dep) + C₂ + C₃ + 4 * |C₀|, ε₀, by positivity, hε₀,
    fun S hε t h z T θ hT => ?_⟩
  have hτ := NSGroupRing.groupRing_eq_gt_dep hT
  have wide : (Fintype.card (Jet.VarT dep) : ℝ) * 1 ≤ Fintype.card (Jet.VarT dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.le235]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (Jet.VarT dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (Jet.VarT dep) * S.P.Δ with x2
  have below := S.defImp_annihDep_sub_mul h z T θ
  have x3 := NSGroupRing.defImp_le_defImp S t (NSGroupRing.annihDep_le_annihDep S z T (show θ' ≤ θ by linarith))
  have fn103 := ModularVal.le_add18 (S.powOneComapLift t (S.eqGtOneDepZero z T θ)) (S.defImp t (S.annihDepFpbarVanishAtDep z T θ')) (S.defImp t (S.annihDepFpbarVanishAtDep z T θ))
  rw [ModularVal.spread_eq_spread2 _ (S.defImp t (S.annihDepFpbarVanishAtDep z T θ')), ModularVal.spread_eq_sub below, ModularVal.spread_eq_sub x3] at fn103
  simp only [eq_dimOf, NSGroupRing.dimOf_defImp_eq_finrank_fpbar_mul_dimOf, NSGroupRing.finrank_fpbar_annihDep_eq] at fn103
  have len := (abs_le.1 (powOneComapLift S hε t h _ (S.alg_le_eqGt_and z T θ).1 (S.alg_le_eqGt_and z T θ).2)).2
  have fn158 := S.dimOf_eqGt_sub_dimOf_alg_le_one z T θ
  have flat := (abs_le.1 (NSGroupRing.aux483 S (fun β => fn126 (fn216 dep T) β) (θ + Fintype.card (Jet.VarT dep) * S.P.Δ))).2
  have cut := (NSGroupRing.le223 S _ (c := θ + Fintype.card (Jet.VarT dep) * S.P.Δ) (N₁ := S.P.N) (by linarith)
    (by linarith)).trans (eqGt8 S _ θ' hτ)
  have low := NSGroupRing.le_abs_mul_dimOf h hτ θ'
  have high := count S t h _ θ θ' hτ (by linarith)
  linarith
theorem spread_powOne_zeroEq_defImp (dep : ι → ℕ) (C₀ : ℝ) : ExistsZeroLeAndZero dep fun S C => ∀ t, S.GeneralPosition t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : Jet.VarT dep, 1 / 2 ≤ ω β.1.1) →
    ModularVal.spread (S.powOneComapLift t (S.zeroEqGtOneAlg ω γ)) (S.defImp t (S.annihDepFpbar ω γ)) ≤ C * S.P.ε * S.X.relAlgDef S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, powOneComapLift⟩ := of_existsZero_eq dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, all⟩ := fn20 dep C₀
  obtain ⟨C₃, arg43, count⟩ := NSGroupRing.abs_mul_dimOf_le dep C₀
  refine ⟨C₁ + 20 * Fintype.card (Jet.VarT dep) + C₂ + C₃, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂,
    fun S hε t h ω γ hω fn230 => ?_⟩
  have hτ : NSGroupRing.GroupRing fun β : Jet.VarT dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, fn230.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (Jet.VarT dep) : ℝ) * 1 ≤ Fintype.card (Jet.VarT dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.le235]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (Jet.VarT dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨fn230.choose⟩)
  rw [ModularVal.spread_eq_spread2, ModularVal.spread_eq_sub (S.defImp_annihDep_le_powOne h ω γ), eq_dimOf, eq_dimOf, NSGroupRing.dimOf_defImp_eq_finrank_fpbar_mul_dimOf]
  have len := (abs_le.1 (powOneComapLift S (hε.trans (min_le_left _ _)) t h _ (S.alg_le_zeroEq_and ω γ).1 (S.alg_le_zeroEq_and ω γ).2)).2
  have fn158 := S.dimOf_zeroEq_sub_dimOf ω γ
  have flat := (abs_le.1 (NSGroupRing.aux483 S (fun β => ω β.1.1) (γ - 1))).1
  have mulAddTheoremComm := (abs_le.1 (all S (hε.trans (min_le_right _ _)) t h)).1
  have dim := mul_le_mul_of_nonneg_right (NSGroupRing.card_one_dep_le S ω γ) (ValLattice.zero_le28 (S.fn237 t))
  have high := count S t h _ γ (γ - 1) hτ (by linarith)
  rw [eq_dimOf] at dim
  linarith

end CoreLib.JetTheory.TransferProp
