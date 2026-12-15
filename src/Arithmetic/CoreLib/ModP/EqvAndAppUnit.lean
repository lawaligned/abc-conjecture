module

public import Arithmetic.CoreLib.ModP.UnitTheoremGSuccSuccZeroEqZero
public import Arithmetic.CoreLib.FinSystem.DimOfEqAppEqApp
public import Arithmetic.CoreLib.FinSystem.ActOnEqGtEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

section Lift
variable {K : Type} [Field K] {G : Type} [Group G] {M N P : FinSystem.{0} K}

theorem app_eq_app3 (j : N.toLatticeSystem.Hom M.toLatticeSystem) (hj : ∀ ι [Fintype ι], Function.Injective (j.app ι))
    (φ : P.toLatticeSystem.Hom M.toLatticeSystem) (h : ∀ ι [Fintype ι] A, φ.app ι A ∈ Set.range (j.app ι)) :
    ∃ ψ : P.toLatticeSystem.Hom N.toLatticeSystem, ∀ ι [Fintype ι] A, j.app ι (ψ.app ι A) = φ.app ι A := by
  choose f hf using h
  refine ⟨⟨fun ι _ => ⟨⟨⟨f ι, fun A B => hj ι ?_⟩, fun A B => hj ι ?_⟩, hj ι ?_, hj ι ?_⟩,
    fun t A => hj _ ?_, fun t A => hj _ ?_⟩, hf⟩
  · rw [j.appEqApp2, hf, hf, hf, φ.appEqApp2]
  · exact (hf ι _).trans (by rw [j.app_eq_app, φ.app_eq_app]; exact congrArg₂ _ (hf ι A).symm (hf ι B).symm)
  · exact (hf ι _).trans (by rw [j.app_top_eq_top, φ.app_top_eq_top])
  · exact (hf ι _).trans (by rw [j.appBotEqBot, φ.appBotEqBot])
  · exact (hf _ _).trans (by rw [j.fintypeMatrix2, φ.fintypeMatrix2]; exact congrArg _ (hf _ A).symm)
  · exact (hf _ _).trans (by rw [j.fintypeMatrix3, φ.fintypeMatrix3]; exact congrArg _ (hf _ A).symm)

theorem eq_appEq (a : SysAction G M) (𝒰 : Set (M.Sub Unit)) (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ 𝒰) :
    ∃ (a₀ : SysAction G (M.gen 𝒰)) (j : HomTov747052DimOf a₀ a), j.hom = M.appEqOneMap_sup'Eq 𝒰 := by
  have inj : ∀ ι [Fintype ι], Function.Injective ((M.appEqOneMap_sup'Eq 𝒰).app ι) :=
    fun ι _ => FinSystem.injective_app _ (M.dimOf_eq_appEq_app 𝒰)
  choose ψ hψ using fun g => app_eq_app3 (M.appEqOneMap_sup'Eq 𝒰) inj ((a.hom g).comp (M.appEqOneMap_sup'Eq 𝒰)) fun ι _ A =>
    (M.mem_range_appEq_app 𝒰).2 (FinSystem.app_mem_exists (a.dimOf g ι) (h g) ((M.mem_range_appEq_app 𝒰).1 ⟨A, rfl⟩))
  refine ⟨⟨⟨ψ, fun ι _ A => inj ι ?_, fun g g' ι _ A => inj ι ?_⟩, fun g ι _ A => ?_⟩,
    ⟨M.appEqOneMap_sup'Eq 𝒰, fun ι _ => M.dimOf_eq_appEq_app 𝒰, hψ⟩, rfl⟩
  · rw [hψ, LatticeSystem.Hom.comp_app_eq_app, a.one]
  · rw [hψ, hψ, LatticeSystem.Hom.comp_app_eq_app, LatticeSystem.Hom.comp_app_eq_app, hψ, LatticeSystem.Hom.comp_app_eq_app, a.mul]
  · rw [← M.dimOf_eq_appEq_app 𝒰, hψ, LatticeSystem.Hom.comp_app_eq_app, a.dimOf, M.dimOf_eq_appEq_app]
end Lift

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}
open VecImpCovec

theorem VecImpCovec.aux345 (j : HomTov747052DimOf b a) (X : VecImpCovec a) (hF : ∀ v ≠ 0, X.F v ∈ Set.range j.unit2)
    (hH : ∀ φ, IsFinCovec p φ → X.H φ ∈ Set.range j.unit2) : ∃ Y : VecImpCovec b, Eqv (Y.fn266 j) X := by
  have : Nonempty N.F := ⟨0⟩
  have inj : Function.Injective j.unit2 := (isometry5 _ _).injective
  have h6 : ∀ {v}, v ≠ 0 → j.unit2 (Function.invFun j.unit2 (X.F v)) = X.F v :=
    fun fn94 => Function.invFun_eq (hF _ fn94)
  have mulAddPowAddOne : ∀ {φ}, IsFinCovec p φ → j.unit2 (Function.invFun j.unit2 (X.H φ)) = X.H φ :=
    fun hφ => Function.invFun_eq (hH _ hφ)
  have box : ∀ x y, j.unit2 (x ⊞₂ y) = j.unit2 x ⊞₂ j.unit2 y := eq551 _ _
  have h8 : ∀ x y, inner_ x y = inner_ (j.unit2 x) (j.unit2 y) := fun x y => (inner__eq_inner_15 _ _ x y).symm
  have e₀₁ : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (coordFn p 0) h
  have i1 : IsFinCovec p (coordFn p 0 + coordFn p 1) := by
    rw [← linearCombination_eq_coordFn, ← linearCombination_eq_coordFn, ← linearCombination_add_eq_linearCombination]
    exact isFinCovec_linearCombination e₀₁
  refine ⟨{ F v := Function.invFun j.unit2 (X.F v)
            H φ := Function.invFun j.unit2 (X.H φ)
            gLfinNeZeroImpUnit g d hd := inj ?_
            gLfinImpUnit g φ hφ := inj ?_
            zModNeZeroImpSmul c d hc := by rw [X.zModNeZeroImpSmul c d hc]
            zModNeZeroImpSmul2 c φ hc := by rw [X.zModNeZeroImpSmul2 c φ hc]
            mean := ?_
            opposite2 := (opposite10 j.hom (j.dimOf Unit)).1 ?_
            inner_ZeroOneEqZero := ?_
            inner_ZeroCoordFnOneEq := ?_
            inner_CoordFnZeroCoordFnOne := ?_
            zeroAddOneEqZero := inj ?_
            coordFnZeroAddCoordFnOne := inj ?_ }, h6 (ne_zero12 0), mulAddPowAddOne (isFinCovec_coordFn 0)⟩
  · rw [j.unit_eq_unit16, h6 hd, h6 (g.1.map_ne_zero_iff.2 hd), X.gLfinNeZeroImpUnit g d hd]
  · rw [j.unit_eq_unit16, mulAddPowAddOne hφ, mulAddPowAddOne (hφ.aux49 g), X.gLfinImpUnit g φ hφ]
  · exact (average_eq_average4 j.hom (j.dimOf Unit) _).symm.trans ((congrArg RFiltration.average (h6 (ne_zero12 0))).trans X.mean)
  · exact (congrArg₂ RFiltration.Opposite (h6 (ne_zero12 0)) (mulAddPowAddOne (isFinCovec_coordFn 0))).mpr X.opposite2
  · rw [h8, h6 (ne_zero12 0), h6 (ne_zero12 1), X.inner_ZeroOneEqZero]
  · rw [h8, h6 (ne_zero12 0), mulAddPowAddOne (isFinCovec_coordFn 1), X.inner_ZeroCoordFnOneEq]
  · rw [h8, mulAddPowAddOne (isFinCovec_coordFn 0), mulAddPowAddOne (isFinCovec_coordFn 1), X.inner_CoordFnZeroCoordFnOne]
  · rw [box, box, h6 e₀₁, h6 (ne_zero12 0), h6 (ne_zero12 1), X.zeroAddOneEqZero]
  · rw [box, box, mulAddPowAddOne i1, mulAddPowAddOne (isFinCovec_coordFn 0), mulAddPowAddOne (isFinCovec_coordFn 1), X.coordFnZeroAddCoordFnOne]

variable {ι : Type}
def fn143 (𝒢 : ι → VecImpCovec a) : Set (M.Sub Unit) :=
  {S | ∃ i t, (∃ v ≠ 0, S = ((𝒢 i).F v).step t) ∨ ∃ φ, IsFinCovec p φ ∧ S = ((𝒢 i).H φ).step t}

theorem app_unit_mem2 (𝒢 : ι → VecImpCovec a) (g : GLfin p) : ∀ U ∈ fn143 𝒢, (a.hom g).app Unit U ∈ fn143 𝒢 := by
  rintro _ ⟨i, t, ⟨v, fn94, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · exact ⟨i, t, .inl ⟨g.1 v, g.1.map_ne_zero_iff.2 fn94, by rw [← (𝒢 i).gLfinNeZeroImpUnit g v fn94]; rfl⟩⟩
  · exact ⟨i, t, .inr ⟨_, hφ.aux49 g, by rw [← (𝒢 i).gLfinImpUnit g φ hφ]; rfl⟩⟩

theorem eqv_and_app_unit (O : Struct25 K (GLfin p)) (𝒢 : ι → VecImpCovec O.a) :
    ∃ (s3 : Struct25 K (GLfin p)) (j : HomTov747052DimOf s3.a O.a) (f3 : ι → VecImpCovec s3.a), (∀ i, Eqv ((f3 i).fn266 j) (𝒢 i)) ∧
      (∀ S, j.hom.app Unit S ∈ O.M.exists2 (fn143 𝒢) Unit) ∧
      ∀ κ [Fintype κ], s3.M.exists2 {S | j.hom.app Unit S ∈ fn143 𝒢} κ = Set.univ := by
  obtain ⟨a₀, j, hj⟩ := eq_appEq O.a (fn143 𝒢) (app_unit_mem2 𝒢)
  have mem : ∀ U ∈ fn143 𝒢, U ∈ Set.range (j.hom.app Unit) := fun U hU => by
    rw [hj]
    exact (FinSystem.mem_range_appEq_app _ _).2 (FinSystem.mem_exists3 (.gen hU))
  choose f3 x2 using fun i => (𝒢 i).aux345 j
    (fun v fn94 => FinSystem.eq143 _ _ fun t => mem _ ⟨i, t, .inl ⟨v, fn94, rfl⟩⟩)
    fun φ hφ => FinSystem.eq143 _ _ fun t => mem _ ⟨i, t, .inr ⟨φ, hφ, rfl⟩⟩
  refine ⟨⟨_, a₀, O.one⟩, j, f3, x2, fun S => ?_, fun κ _ => FinSystem.gen_exists_eq_univ fun U hU => ?_⟩
  · rw [hj]
    exact (FinSystem.mem_range_appEq_app _ _).1 ⟨S, rfl⟩
  · obtain ⟨V, rfl⟩ := mem U hU
    exact ⟨V, hU, by rw [hj]⟩

theorem struct6 {α : Type*} {l : Filter α} {𝒰 : Set (M.Sub Unit)} {𝒱 : α → Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∀ᶠ n in l, U ∈ 𝒱 n) {κ : Type} [Fintype κ] {B : M.Sub κ} (hB : LatticeSystem.Struct70 𝒰 κ B) :
    ∀ᶠ n in l, LatticeSystem.Struct70 (𝒱 n) κ B := by
  induction hB with
  | gen hU => exact (h _ hU).mono fun _ => .gen
  | bot => exact .of_forall fun _ => .bot _
  | inf _ _ x y => exact (x.and y).mono fun _ z => z.1.inf z.2
  | sup _ _ x y => exact (x.and y).mono fun _ z => z.1.sup z.2
  | map t _ x => exact x.mono fun _ z => z.map t
  | comap t _ x => exact x.mono fun _ z => z.comap t

variable {𝒢 : ι → VecImpCovec a} {Y : VecImpCovec a} (h : ∀ i, ZeroAndZero (𝒢 i) Y)
include h

theorem pred37 : ∀ U ∈ fn143 𝒢, ∀ᶠ n in atTop, RFiltration.Pred37 (Y.f n) (Y.h n) U := by
  have one : ∀ n, coordFn p n (e p n) ≠ 0 := fun n => by simp
  rintro _ ⟨i, t, ⟨v, fn94, rfl⟩ | ⟨φ, hφ, rfl⟩⟩
  · have field35 : ∀ᶠ n in atTop, n ∉ v.support := Nat.cofinite_eq_atTop ▸ v.support.eventually_cofinite_notMem
    exact field35.mono fun n hn => (h i).pred44 (isFinCovec_coordFn n) (one n) fn94 (.inl (Finsupp.notMem_support_iff.1 hn)) t
  · exact hφ.2.mono fun n hn => (h i).pred35 (isFinCovec_coordFn n) (one n) hφ (.inl hn) t

theorem pred_zero11 {S : M.Sub Unit} (hS : S ∈ M.exists2 (fn143 𝒢) Unit) (fix : ∀ g, (a.hom g).app Unit S = S) :
    RFiltration.Pred37 (Y.f 0) (Y.h 0) S := by
  have fix' : ∀ g, a.unit2 g (RFiltration.indic S) = RFiltration.indic S := fun g => (indic_eq_indic_app _ _ S).trans (by rw [fix])
  refine (isClosed_abs_struct _ _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  obtain ⟨n, hn⟩ :=
    (struct6 (𝒱 := fun n => {U | RFiltration.Pred37 (Y.f n) (Y.h n) U}) (pred37 h) hB).exists
  have aux25 : RFiltration.Pred37 (Y.f n) (Y.h n) B := FinSystem.pred31 (Y.aux482 (isFinCovec_coordFn n) (by simp))
    (Y.average_eq_zero_eq (ne_zero12 n)) (fun _ hU => hU) (FinSystem.mem_exists3 hn)
  refine ⟨a.unit2 (theoremAtSwapTheorem p 0 n)⁻¹ (RFiltration.indic B), ?_, ?_⟩
  · have back : a.unit2 (theoremAtSwapTheorem p 0 n) (a.unit2 (theoremAtSwapTheorem p 0 n)⁻¹ (RFiltration.indic B)) = RFiltration.indic B := by
      rw [← SysAction.unit_mul_eq_unit, mul_inv_cancel, SysAction.unit_one_eq]
    rwa [Set.mem_ofPred_eq, Struct39, ← a.inner__unit_eq_inner_2 (theoremAtSwapTheorem p 0 n), ← a.inner__unit_eq_inner_2 (theoremAtSwapTheorem p 0 n) _ (Y.h 0), back, Y.unit_theoremAt_eq2,
      Y.unit_theoremAt_eq]
  · rw [← RFiltration.dist_indic_pow_eq_spread] at hd
    rw [← fix' (theoremAtSwapTheorem p 0 n)⁻¹]
    exact ((isometry5 _ _).dist_eq _ _).trans_lt (lt_of_pow_lt_pow_left₀ 2 hε.le hd)

end CoreLib.ModP
