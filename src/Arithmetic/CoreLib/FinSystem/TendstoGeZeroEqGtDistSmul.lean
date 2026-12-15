module

public import Arithmetic.CoreLib.FinSystem.IInfGeZeroDist
public import Arithmetic.CoreLib.FinSystem.GtZeroEqGtUnit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
universe u
open MetricCone

theorem RFiltration.Opposite.dist_aux {L : Type*} [ValLattice L] {x x' : RFiltration L} (h : RFiltration.Opposite x x') (A : ℝ≥0) :
    dist x' (x'.aux11 A) = dist x (x.aux11 A) := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [RFiltration.dist_aux_pow_eq_integral_max_abs, RFiltration.dist_aux_pow_eq_integral_max_abs, h.lawOn, integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_neg]

section Lattice
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, ValLattice (L i)] {N : Type u} [ValLattice N]
  {x x' : ∀ i, RFiltration (L i)}

theorem RFiltration.GtZeroExistsZero.opposite2 (hx : RFiltration.GtZeroExistsZero 𝒰 x) (h : ∀ i, RFiltration.Opposite (x i) (x' i)) : RFiltration.GtZeroExistsZero 𝒰 x' := fun ε hε =>
  (hx ε hε).imp fun A e => e.mono fun i hi => ((h i).dist_aux A).trans_le hi

theorem RFiltration.GtZeroExistsZero.gtZero12 (hx : RFiltration.GtZeroExistsZero 𝒰 x) (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) :
    RFiltration.GtZeroExistsZero 𝒰 x' := .aux474 fun _ hε =>
  ⟨x, hx, (h.eventually_le_const hε).mono fun _ hi => (dist_comm _ _).trans_le hi⟩

namespace ValLattice.Struct29
variable (U : ValLattice.Struct29 𝒰 L N)
theorem eq523 (hx : RFiltration.GtZeroExistsZero 𝒰 x) (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) :
    U.eq25 x = U.eq25 x' :=
  dist_eq_zero.1 (tendsto_nhds_unique (U.tendsto_eq_gt_dist2 hx (hx.gtZero12 h)) h)

theorem opposite16 (hx : RFiltration.GtZeroExistsZero 𝒰 x) (h : ∀ i, RFiltration.Opposite (x i) (x' i)) : RFiltration.Opposite (U.eq25 x) (U.eq25 x') := by
  rw [RFiltration.Opposite, ← (U.eq_gt_eq_gt_eq2 hx (hx.opposite2 h)).2, U.eq470 (y := fun _ => RFiltration.const 0) (.of_forall h),
    (U.eq_gt9 0).2, RFiltration.zero_eq_zero15]

theorem pred_cls (hx : RFiltration.GtZeroExistsZero 𝒰 x) (hx' : RFiltration.GtZeroExistsZero 𝒰 x') {S : ∀ i, L i}
    (h : ∀ i, RFiltration.Pred37 (x i) (x' i) (S i)) : RFiltration.Pred37 (U.eq25 x) (U.eq25 x') (U.cls S) := by
  rw [RFiltration.Pred37, ← (U.gtZero_eq_gt_indic S).2]
  exact tendsto_nhds_unique ((U.tendsto_eq_gt_inner__inner_ (U.gtZero_eq_gt_indic S).1 hx).add (U.tendsto_eq_gt_inner__inner_ (U.gtZero_eq_gt_indic S).1 hx'))
    (tendsto_const_nhds.congr fun i => Eq.symm (h i))
end ValLattice.Struct29
end Lattice

namespace FinSystem
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]

theorem aux_eq_aux12 {M : FinSystem.{u} R} (x : M.F) (A : ℝ≥0) : (eq61 ι x).aux11 A = eq61 ι (x.aux11 A) := by
  refine RFiltration.ext (funext fun a => ?_)
  simp only [RFiltration.aux_step_eq_le, step_eq_step_pow, apply_ite (LatticeSystem.Sub.pow ι), LatticeSystem.Sub.pow_top_sub_unit_eq_top, LatticeSystem.Sub.bot_sub_unit_pow]

theorem iInf_pow_sub_eq {M : FinSystem.{u} R} {J : Sort*} (U : J → M.Sub Unit) :
    ((⨅ j, U j).pow ι : M.Sub ι) = ⨅ j, ((U j).pow ι : M.Sub ι) := by
  refine le_antisymm (le_iInf fun j => LatticeSystem.Sub.pow_le_pow6 (iInf_le U j)) ?_
  rw [LatticeSystem.Sub.pow_eq_eq]
  refine Finset.le_inf fun i _ => ?_
  rw [iInf_pullback_sub_eq]
  exact iInf_mono fun j => by rw [LatticeSystem.Sub.pow_eq_eq]; exact Finset.inf_le (Finset.mem_univ i)

section Pow
variable {I : Type} {𝒰 : Ultrafilter I} {P : I → FinSystem.{u} R} {N : FinSystem.{u} R} {x : ∀ i, (P i).F}
theorem gtZero_eq_gt (hx : RFiltration.GtZeroExistsZero 𝒰 x) : RFiltration.GtZeroExistsZero 𝒰 fun i => eq61 ι (x i) := fun ε hε => by
  have pos : 0 < √(Fintype.card ι : ℝ) + 1 := by positivity
  obtain ⟨A, hA⟩ := hx (ε / (√(Fintype.card ι : ℝ) + 1)) (by positivity)
  refine ⟨A, hA.mono fun i hi => ?_⟩
  rw [aux_eq_aux12]
  refine (RFiltration.dist_ofData_le_sqrt_mul_dist _ _ _ _ _ _ _).trans ?_
  rw [le_div_iff₀ pos] at hi
  linarith [dist_nonneg (x := x i) (y := (x i).aux11 A)]

theorem Struct29.eq_clsEq_eq_gt (U : Struct29 𝒰 P N) (hx : RFiltration.GtZeroExistsZero 𝒰 x) :
    eq61 ι (U.eq25 x) = (U.clsEqEqEqMap_sup'Eq ι).eq25 fun i => eq61 ι (x i) := by
  refine RFiltration.ext (funext fun a => ?_)
  rw [step_eq_step_pow, ValLattice.Struct29.stepEq _ hx, ValLattice.Struct29.stepEq _ (gtZero_eq_gt hx)]
  simp only [iInf_pow_sub_eq, Struct29.clsEq_cls_eq_eqEq, step_eq_step_pow, U.eqEq_pow_eqEq_pow]
end Pow

theorem FintypeSubImp.dist_unit_le_dist_smul {M N : FinSystem.{u} R} {d : FintypeSubImp M N} {V : M.F} {V' : N.F} (opposite2 : RFiltration.Opposite (d.unit2 V) V')
    (pred5 : ∀ x, RFiltration.Pred64 (d.unit2 V) V' (d.unit2 x)) (inner__eq : ∀ x, inner_ (d.unit2 x) (d.unit2 V) = inner_ x V) (x y : M.F)
    (t : ℝ≥0) : dist (d.unit2 x) (d.unit2 y) ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  have box : ∀ z, d.unit2 (z ⊞₂ t • V) = d.unit2 z ⊞₂ t • d.unit2 V := fun z => by
    rw [d.unit_eq_unit8, d.unit_smul_eq_smul_unit]
    rw [d.unit_smul_eq_smul_unit, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, inner__eq]
  rw [← (opposite2.smul t).dist_dist2 (opposite2.pred_smul7 (pred5 x) t) (opposite2.pred_smul7 (pred5 y) t), ← box, ← box]
  simpa using d.lipschitzWith_one_unit.dist_le_mul _ _

theorem tendsto_ge_zero_eq_gt_dist_smul {M : FinSystem.{u} R} (V x y : M.F) : Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y))
    atTop (𝓝 (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V))) := by
  simp only [eq70 _ x, eq70 _ y]
  exact tendsto_atTop_ciInf (antitone_ge_zero_eq_gt_dist_smul V x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

section Limit
variable {M N : FinSystem.{u} R} {I : Type} {𝒰 : Ultrafilter I} {C : I → M.FinAddOne} (U : Struct29 𝒰 (fun i => (C i).eq53) N)
  {V : M.F} {v : ∀ i, Fin (C i).n → ℝ}
  (imp2 : Tendsto (fun i => dist ((C i).fn239 V) ((C i).univEqGtUnitEq (v i))) 𝒰 (𝓝 0))
include imp2

theorem gtZero_eq_gt_univEq2 : RFiltration.GtZeroExistsZero 𝒰 fun i => (C i).univEqGtUnitEq (v i) :=
  (Struct29.gtZero_eq_gt_unit (fun i => (C i).eq54) V).gtZero12 imp2

theorem gtZero_eq_gt_univEq : RFiltration.GtZeroExistsZero 𝒰 fun i => (C i).univEqGtUnitEq fun j => -v i j :=
  (gtZero_eq_gt_univEq2 imp2).opposite2 fun i => (C i).opposite_univEq_eq_gt (v i)

theorem Struct29.eq_gt_unit_eq_gt_univEq : (U.eq54 fun i => (C i).eq54).unit2 V = U.eq25 fun i => (C i).univEqGtUnitEq (v i) :=
  (U.unit_eq_unit6 _ V).trans ((U.clsEqEqEqMap_sup'Eq Unit).eq523 (Struct29.gtZero_eq_gt_unit _ V) imp2)

theorem Struct29.pred_eq_gt_unit (S : M.Sub ι) : RFiltration.Pred37 (eq61 ι ((U.eq54 fun i => (C i).eq54).unit2 V))
    (eq61 ι (U.eq25 fun i => (C i).univEqGtUnitEq fun j => -v i j)) ((U.eq54 fun i => (C i).eq54).eq53 ι S) := by
  rw [U.eq_gt_unit_eq_gt_univEq imp2, U.eq_clsEq_eq_gt (gtZero_eq_gt_univEq2 imp2), U.eq_clsEq_eq_gt (gtZero_eq_gt_univEq imp2)]
  exact (U.clsEqEqEqMap_sup'Eq ι).pred_cls (gtZero_eq_gt (gtZero_eq_gt_univEq2 imp2)) (gtZero_eq_gt (gtZero_eq_gt_univEq imp2))
    fun i => (C i).pred_univEq_eq_gt_sub_defFin (v i) S

theorem Struct29.oppositeInner_eq_gt_eq (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) :
    OppositeInner_Eq (U.eq54 fun i => (C i).eq54) V (U.eq25 fun i => (C i).univEqGtUnitEq fun j => -v i j) := by
  have gtZero := Struct29.gtZero_eq_gt_unit (𝒰 := 𝒰) fun i => (C i).eq54
  have opposite2 : RFiltration.Opposite ((U.eq54 fun i => (C i).eq54).unit2 V) (U.eq25 fun i => (C i).univEqGtUnitEq fun j => -v i j) := by
    rw [U.eq_gt_unit_eq_gt_univEq imp2]
    exact (U.clsEqEqEqMap_sup'Eq Unit).opposite16 (gtZero_eq_gt_univEq2 imp2) fun i => (C i).opposite_univEq_eq_gt (v i)
  have pred5 : ∀ x, RFiltration.Pred64 ((U.eq54 fun i => (C i).eq54).unit2 V) (U.eq25 fun i => (C i).univEqGtUnitEq fun j => -v i j)
      ((U.eq54 fun i => (C i).eq54).unit2 x) := fun x a => by
    rw [U.eq_gt_unit_eq_gt_univEq imp2]
    exact (U.clsEqEqEqMap_sup'Eq Unit).pred_cls (gtZero_eq_gt_univEq2 imp2) (gtZero_eq_gt_univEq imp2)
      fun i => (C i).pred_univEq_eq_gt (v i) (x.step a)
  have inner__eq : ∀ x, inner_ ((U.eq54 fun i => (C i).eq54).unit2 x) ((U.eq54 fun i => (C i).eq54).unit2 V) = inner_ x V :=
    fun x => by
      rw [U.unit_eq_unit6, U.unit_eq_unit6]
      exact tendsto_nhds_unique ((U.clsEqEqEqMap_sup'Eq Unit).tendsto_eq_gt_inner__inner_ (gtZero x) (gtZero V))
        (tendsto_const_nhds.congr fun i => ((C i).inner__eq_inner_2 (hC i) x).symm)
  refine ⟨opposite2, pred5, inner__eq, fun x y => ?_⟩
  convert tendsto_ge_zero_eq_gt_dist_smul V x y using 2
  refine le_antisymm (le_ciInf (FintypeSubImp.dist_unit_le_dist_smul opposite2 pred5 inner__eq x y)) ?_
  rw [U.unit_eq_unit6, U.unit_eq_unit6]
  exact ge_of_tendsto' ((U.clsEqEqEqMap_sup'Eq Unit).tendsto_eq_gt_dist2 (gtZero x) (gtZero y)) fun i => (C i).iInf_ge_zero_dist2 (hC i) x y
end Limit

theorem eq_top_or_eq2 (M : FinSystem.{u} R) (V : M.F) {G : Type} [Group G] (a : SysAction G M)
    (hV : ∀ g, a.unit2 g V = V) : ∃ (C : ℕ → M.FinAddOne) (𝒰 : Ultrafilter ℕ) (N : FinSystem.{u} R)
      (U : Struct29 𝒰 (fun i => (C i).eq53) N) (V' : N.F) (b : SysAction G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      OppositeInner_Eq (U.eq54 fun i => (C i).eq54) V V' ∧ (U.eq54 fun i => (C i).eq54).FintypeSubAppEqApp a b ∧
      (∀ g, b.unit2 g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), RFiltration.Pred37 (eq61 ι ((U.eq54 fun i => (C i).eq54).unit2 V)) (eq61 ι V')
        ((U.eq54 fun i => (C i).eq54).eq53 ι S) := by
  choose C v hC lt using fun i : ℕ => eq_top_or_eq V (Nat.one_div_pos_of_nat (α := ℝ) (n := i))
  have le : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have imp2 : Tendsto (fun i => dist ((C i).fn239 V) ((C i).univEqGtUnitEq (v i))) (hyperfilter ℕ) (𝓝 0) :=
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (lt i).le) tendsto_one_div_add_atTop_nhds_zero_nat).mono_left le
  obtain ⟨N, ⟨U⟩⟩ := nonempty_struct4 (hyperfilter ℕ) (fun i => (C i).eq53) M.totalOf fun i => (C i).eq54.totalOf.le
  have fix : ∀ i g j, (a.hom g).app Unit ((C i).c j) = (C i).c j := fun i g j => by
    rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [(a.hom g).app_top_eq_top, (a.hom g).appBotEqBot, congrArg (·.step t) (hV g)]
  choose b field157 lift using fun i => (C i).app_eq7 a (fix i)
  obtain ⟨β, hβ⟩ := U.app_eqEq_eq_eqEq b
  refine ⟨C, hyperfilter ℕ, N, U, _, β, hC, le, U.oppositeInner_eq_gt_eq imp2 hC, U.fintypeSub5 _ field157 hβ, fun g => ?_,
    fun ι _ => U.pred_eq_gt_unit imp2⟩
  rw [U.unit_eq_gt_unit3 (fun i => (b i).fintypeSub4 g) (hβ g Unit) (gtZero_eq_gt_univEq imp2)]
  exact congrArg U.eq25 (funext fun i => (C i).unit_univEq_eq_univEq (fix i) (lift i) g _)
end FinSystem

end CoreLib
