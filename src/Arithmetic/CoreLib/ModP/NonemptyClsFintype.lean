module

public import Arithmetic.CoreLib.ModP.ClsFintypeSub

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSClsFintypeEq
open MetricCone Convexity
variable {K : Type} [Field K] {G : Type} [Group G]
variable {I : Type} {𝒰 : Ultrafilter I}

theorem cls_eq_cls {N : I → FinSystem.{0} K} {Ω : FinSystem.{0} K} (U : ClsFintypeSub 𝒰 N Ω) (h : ∀ i, (N i).totalOf = 1) {ι : Type} [Fintype ι]
    {S T : ∀ i, (N i).Sub ι} (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) : U.cls ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.eq_lim h
  rw [← cls, ← cls]
  exact V.eq405 e

structure ClsFintypeEqGt (𝒰 : Ultrafilter I) (O : I → Struct25 K G) (P : Struct25 K G) extends ClsFintypeSub 𝒰 (fun i => (O i).M) P.M where
  act : ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (cls ι A) = cls ι fun i => ((O i).a.hom g).app ι (A i)

theorem nonempty_clsFintype (𝒰 : Ultrafilter I) (O : I → Struct25 K G) : ∃ P, Nonempty (ClsFintypeEqGt 𝒰 O P) := by
  have one : ∀ i, (O i).M.totalOf = 1 := fun i => (O i).one
  obtain ⟨Ω, ⟨U⟩⟩ := nonempty_clsFintype2 𝒰 (fun i => (O i).M) one
  obtain ⟨a, ha⟩ := U.app_eq7 one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun i => (O i).a.comp (Subgroup.subtype ⊤)
  exact ⟨⟨Ω, a, U.totalOf one⟩, ⟨⟨U, fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm⟩⟩⟩

theorem aux290 {α : I → Type*} [∀ i, Nonempty (α i)] (s : Set I) (f : ∀ i ∈ s, α i) :
    ∃ F : ∀ i, α i, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else Classical.arbitrary _, fun i hi => dite_eq_left hi⟩

namespace ClsFintypeEqGt
variable {O : I → Struct25 K G} {P : Struct25 K G} (U : ClsFintypeEqGt 𝒰 O P)

theorem eq405 {ι : Type} [Fintype ι] {S T : ∀ i, (O i).M.Sub ι} (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) :
    U.cls ι S = U.cls ι T := cls_eq_cls U.toClsFintypeSub (fun i => (O i).one) e

theorem app_eq_app2 {Q : Struct25 K G} {s : Set I} {ι : Type} [Fintype ι]
    (f : ∀ i ∈ s, Q.M.Sub ι → (O i).M.Sub ι) (Φ : Q.M.Sub ι → P.M.Sub ι)
    (hΦ : ∀ A (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = f i hi A) → Φ A = U.cls ι T) (g : G)
    (hf : ∀ i hi A, f i hi ((Q.a.hom g).app ι A) = ((O i).a.hom g).app ι (f i hi A)) (A : Q.M.Sub ι) :
    Φ ((Q.a.hom g).app ι A) = (P.a.hom g).app ι (Φ A) := by
  obtain ⟨T, hT⟩ := aux290 (α := fun i => (O i).M.Sub ι) s fun i hi => f i hi A
  rw [hΦ A T hT, U.act]
  exact hΦ _ _ fun i hi => by rw [hT i hi, hf]

theorem pred_and_unit_eq_of_exists_fintypeSub {Q : Struct25 K G} {s : Set I} (hs : s ∈ 𝒰) (d : ∀ i ∈ s, FintypeSubApp Q.a (O i).a) :
    ∃ D : FintypeSubApp Q.a P.a, ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F), (∀ i (hi : i ∈ s), y i = (d i hi).unit2 x) →
      Pred31 𝒰 y ∧ D.unit2 x = U.lim y := by
  obtain ⟨D, eq53, unit2⟩ := U.toClsFintypeSub.eq_and2 (fun i => (O i).one) s hs fun i hi => (d i hi).toFintypeSubImp
  exact ⟨⟨D, fun g ι _ => U.app_eq_app2 (fun i hi => (d i hi).eq53 ι) (D.eq53 ι) (eq53 ι) g
    fun i hi => (d i hi).field157 g ι⟩, unit2⟩
end ClsFintypeEqGt

theorem pred_and_unit_eq_of_exists_hom {M Ω : FinSystem.{0} K} {N : I → FinSystem.{0} K} (U : ClsFintypeSub 𝒰 N Ω) (h : ∀ i, (N i).totalOf = 1) {s : Set I}
    (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toLatticeSystem.Hom (N i).toLatticeSystem)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), FinSystem.dimOf (M := N i) ((φ i hi).app ι S) = FinSystem.dimOf S) :
    ∃ (Φ : M.toLatticeSystem.Hom Ω.toLatticeSystem) (hΦ : ∀ ι [Fintype ι] (S : M.Sub ι), FinSystem.dimOf (M := Ω) (Φ.app ι S) = FinSystem.dimOf S),
      (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι), (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = FinSystem.fn101 (φ i hi) (hφ i hi Unit) x) →
        Pred31 𝒰 y ∧ FinSystem.fn101 Φ (hΦ Unit) x = U.lim y := by
  obtain ⟨Φ, hΦ⟩ := U.app_eq9 h s hs φ hφ
  refine ⟨Φ, fun ι _ S => (hΦ ι S).1, fun ι _ S => (hΦ ι S).2, fun x y e => ?_⟩
  have isValidImpAbsSome : Pred31 𝒰 y := RFiltration.GtZeroExistsZero.gtZero15 (μ := x.lawOn) (mem_of_superset hs fun i hi => by
    rw [Set.mem_ofPred_eq, e i hi, FinSystem.lawOn_eq_lawOn7])
  refine ⟨isValidImpAbsSome, RFiltration.ext (funext fun t => ?_)⟩
  rw [U.stepEq y isValidImpAbsSome, RFiltration.left]
  exact biInf_congr fun r _ => (hΦ Unit (x.step r)).2 _ fun i hi => by rw [e i hi]; rfl

theorem ClsFintypeEqGt.pred_and_unit_eq {O : I → Struct25 K G} {P Q : Struct25 K G} (U : ClsFintypeEqGt 𝒰 O P) {s : Set I} (hs : s ∈ 𝒰)
    (j : ∀ i ∈ s, HomTov747052DimOf Q.a (O i).a) : ∃ J : HomTov747052DimOf Q.a P.a,
      (∀ ι [Fintype ι] (S : Q.M.Sub ι) (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = (j i hi).hom.app ι S) →
        J.hom.app ι S = U.cls ι T) ∧
      ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F), (∀ i (hi : i ∈ s), y i = (j i hi).unit2 x) →
        Pred31 𝒰 y ∧ J.unit2 x = U.lim y := by
  obtain ⟨Φ, dimOf, app, unit2⟩ := pred_and_unit_eq_of_exists_hom U.toClsFintypeSub (fun i => (O i).one) hs (fun i hi => (j i hi).hom)
    fun i hi => (j i hi).dimOf
  exact ⟨⟨Φ, dimOf, fun g ι _ => U.app_eq_app2 (fun i hi => (j i hi).hom.app ι) (Φ.app ι) (app ι) g
    fun i hi => (j i hi).field157 g ι⟩, app, unit2⟩

theorem eq_gt_eq_gt10 {O P : Struct25 K G} (U : ClsFintypeEqGt 𝒰 (fun _ => O) P) (c : I → G) (ρ : G →* G)
    (hc : ∀ g, ∀ᶠ n in (𝒰 : Filter I), c n * g * (c n)⁻¹ = ρ g) :
    ∃ j : HomTov747052DimOf O.a (P.a.comp ρ), ∀ x, Pred31 𝒰 (N := fun _ => O.M) (fun n => O.a.unit2 (c n) x) ∧
      j.unit2 x = U.lim fun n => O.a.unit2 (c n) x := by
  obtain ⟨Φ, dimOf, app, unit2⟩ := pred_and_unit_eq_of_exists_hom U.toClsFintypeSub (fun _ => O.one) univ_mem (fun n _ => O.a.hom (c n))
    fun n _ => O.a.dimOf (c n)
  refine ⟨⟨Φ, dimOf, fun g ι _ A => ?_⟩, fun x => unit2 x _ fun _ _ => rfl⟩
  rw [app ι _ _ fun _ _ => rfl, app ι A _ fun _ _ => rfl]
  refine (U.eq405 ?_).trans (U.act (ρ g) ι _).symm
  filter_upwards [hc g] with n hn
  rw [← O.a.mul, ← O.a.mul, ← hn, inv_mul_cancel_right]

end CoreLib.ModP.NSClsFintypeEq
