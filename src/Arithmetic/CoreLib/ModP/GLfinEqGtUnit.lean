module

public import Arithmetic.CoreLib.ModP.OppositeUnitAndPred

@[expose] public section

open Filter Topology Module Submodule
open scoped NNReal
noncomputable section
namespace CoreLib.ModP.Top
open MetricCone
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

theorem filter_eq_and_fintype_app_eqEq_eq {I : Type} {𝒰 : Ultrafilter I} {P : I → FinSystem.{0} K} {N : FinSystem.{0} K} (U : FinSystem.Struct29 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, SysAction (H i) (P i)) : ∃ (B : FinSystem.SysAction Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.eqEq6 S) = U.eqEq6 fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨B, hB⟩ := U.app_eq7 fun i => ⟨(b i).toSysAction, (b i).dimOf⟩
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g => (hH g).mono fun i hi => by simp [π, hi]
  have germ : ∀ {σ τ : ∀ i, H i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := U.surjective_eqEq S
    rw [hB, hB]
    exact U.eq405 (e.mono fun i hi => by rw [hi])
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.dimOf (π g)⟩, π, hπ,
    fun g => hB (π g)⟩
  · exact (germ ((hπ 1).mono fun i hi => Subtype.ext hi) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hπ g, hπ g', hπ (g * g')] with i h₁ h₂ h₃
    exact Subtype.ext (by rw [h₃, Pi.mul_apply, Subgroup.coe_mul, h₁, h₂])

structure TowerConstants2 (O : Struct25 K (GLfin p)) (Q : Zero2 O.a) where
  N : ℕ → FinSystem.{0} K
  c : ∀ n, FinSystem.FintypeSubImp O.M (N n)
  V' : ∀ n, (N n).F
  fn164 : ∀ n, FinSystem.OppositeInner_Eq (c n) (fn149 Q (A p n)) (V' n)
  Ω : Struct25 K (GLfin p)
  U : FinSystem.Struct29 (hyperfilter ℕ) N Ω.M
  field157 : ∀ g ι [Fintype ι] (S : O.M.Sub ι),
    (U.eq54 c).eq53 ι ((O.a.hom g).app ι S) = (Ω.a.hom g).app ι ((U.eq54 c).eq53 ι S)
  impGtZeroHyperfilter : ∀ g (x : ℕ → O.M.F), (RFiltration.GtZeroExistsZero (hyperfilter ℕ) fun n => (c n).unit2 (x n) ⊞₂ V' n) →
    Ω.a.unit2 g (U.eq25 fun n => (c n).unit2 (x n) ⊞₂ V' n) = U.eq25 fun n => (c n).unit2 (O.a.unit2 g (x n)) ⊞₂ V' n

variable {O : Struct25 K (GLfin p)} {Q : Zero2 O.a}
private theorem field35 {s : ℕ → Prop} (h : ∀ᶠ n in atTop, s n) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), s n :=
  Nat.hyperfilter_le_atTop h

theorem aux475 (hQ : Q.Pred62) : Nonempty (TowerConstants2 O Q) := by
  choose O' c V' fn164 fix using fun n => oppositeInner_tow976979_and_unit_eq (O.eq52 (fn26 (A p n)).subtype) (fn149 Q (A p n))
    fun g => (unit_eq_map_one hQ g.1 _).trans (congrArg _ (map_one_toLinearMap_eq g.2))
  obtain ⟨Ω, ⟨U⟩⟩ := FinSystem.nonempty_struct4 (hyperfilter ℕ) (fun n => (O' n).M) 1 fun n => (O' n).one.le
  obtain ⟨B, π, hπ, hB⟩ := filter_eq_and_fintype_app_eqEq_eq U _ (fun g => field35 (mem40 g)) fun n => (O' n).a
  have field157 : ∀ g, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι] (S : O.M.Sub ι),
      ((O' n).a.hom (π g n)).app ι ((c n).eq53 ι S) = (c n).eq53 ι ((O.a.hom g).app ι S) :=
    fun g => (hπ g).mono fun n hn ι _ S =>
      ((c n).field157 (π g n) ι S).symm.trans (congrArg (fun γ => (c n).eq53 ι ((O.a.hom γ).app ι S)) hn)
  refine ⟨{
    N := fun n => (O' n).M
    c := fun n => (c n).toFintypeSubImp
    V' := V'
    fn164 := fn164
    Ω := ⟨Ω, ⟨B.toSysAction, B.dimOf⟩, (U.eq54 fun n => (c n).toFintypeSubImp).totalOf.trans O.one⟩
    U := U
    field157 := fun g ι _ S => ((hB g ι _).trans (U.eq405 ((field157 g).mono fun n hn => hn ι S))).symm
    impGtZeroHyperfilter := fun g x hx => ?_ }⟩
  refine (U.unit_eq_gt_unit3 (b := B) (fun n => (O' n).a.dimOf (π g n)) (hB g Unit) hx).trans ?_
  refine (U.clsEqEqEqMap_sup'Eq Unit).eq470 ((field157 g).mono fun n hn => ?_)
  rw [FinSystem.eq551]
  exact congrArg₂ _ (RFiltration.ext (funext fun t => hn Unit _)) (fix n (π g n))

namespace TowerConstants2
variable (T : TowerConstants2 O Q)
def d : FintypeSubApp O.a T.Ω.a := ⟨T.U.eq54 T.c, T.field157⟩
def low (φ : Covec p) (n : ℕ) : (T.N n).F := (T.c n).unit2 (fn149 Q (A p n ⊓ LinearMap.ker φ)) ⊞₂ T.V' n
def H (φ : Covec p) : T.Ω.M.F := T.U.eq25 (T.low φ)

theorem unit_eq_gt_unit (x : O.M.F) : T.d.unit2 x = T.U.eq25 fun n => (T.c n).unit2 x := T.U.unit_eq_unit6 T.c x
private theorem inner__eq_zero19 {x y : ∀ n, (T.N n).F} (hx : RFiltration.GtZeroExistsZero (hyperfilter ℕ) x) (hy : RFiltration.GtZeroExistsZero (hyperfilter ℕ) y)
    (h : ∀ᶠ n in atTop, inner_ (x n) (y n) = 0) : inner_ (T.U.eq25 x) (T.U.eq25 y) = 0 :=
  tendsto_nhds_unique ((T.U.clsEqEqEqMap_sup'Eq Unit).tendsto_eq_gt_inner__inner_ hx hy) (tendsto_const_nhds.congr' (field35 (h.mono fun _ => .symm)))

variable (hQ : Q.Pred62) {u v : Vec p} {φ ψ : Covec p}
include hQ
theorem opposite_unit (h : φ u ≠ 0) : ∀ᶠ n in atTop, RFiltration.Opposite ((T.c n).unit2 (Q.F u)) (T.low φ n) :=
  (mem16 u).mono fun n hn => Top.opposite_unit hQ (T.fn164 n) hn h
theorem gtZero_hyperfilter_low (h : φ ≠ 0) : RFiltration.GtZeroExistsZero (hyperfilter ℕ) (T.low φ) := by
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 h
  exact .gtZero15 (field35 ((T.opposite_unit hQ hu).mono fun n hn => by rw [hn.lawOn, unit_lawOn_eq_lawOn]))
theorem opposite2 (h : φ u ≠ 0) : RFiltration.Opposite (T.d.unit2 (Q.F u)) (T.H φ) := by
  have gtZero := T.gtZero_hyperfilter_low hQ (φ := φ) fun e => h (by rw [e, LinearMap.zero_apply])
  rw [RFiltration.Opposite, unit_eq_gt_unit, H, ← ((T.U.clsEqEqEqMap_sup'Eq Unit).eq_gt_eq_gt_eq2 (FinSystem.Struct29.gtZero_eq_gt_unit T.c _) gtZero).2,
    (T.U.clsEqEqEqMap_sup'Eq Unit).eq470 (y := fun _ => RFiltration.const 0) (field35 (T.opposite_unit hQ h)),
    ((T.U.clsEqEqEqMap_sup'Eq Unit).eq_gt9 0).2, RFiltration.zero_eq_zero15]
theorem inner__unit_eq_zero_and_inner__unit (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    inner_ (T.d.unit2 (Q.F u)) (T.d.unit2 (Q.F v)) = 0 ∧ inner_ (T.d.unit2 (Q.F u)) (T.H ψ) = 0 := by
  have level := ((mem16 u).and (mem16 v)).mono fun n hn =>
    Top.inner__unit_eq_zero_and_inner__unit hQ (T.fn164 n) hn.1 hn.2 u0 h₀ h₁
  rw [unit_eq_gt_unit, unit_eq_gt_unit]
  exact ⟨T.inner__eq_zero19 (FinSystem.Struct29.gtZero_eq_gt_unit T.c _) (FinSystem.Struct29.gtZero_eq_gt_unit T.c _) (level.mono fun _ => And.left),
    T.inner__eq_zero19 (FinSystem.Struct29.gtZero_eq_gt_unit T.c _) (T.gtZero_hyperfilter_low hQ fun e => h₁ (by rw [e, LinearMap.zero_apply]))
      (level.mono fun _ => And.right)⟩
theorem inner__eq_zero_eq_unit (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) : inner_ (T.H φ) (T.H ψ) = 0 ∧ T.H φ ⊞₂ T.H ψ =
    T.U.eq25 fun n => (T.c n).unit2 (fn149 Q (A p n ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ T.V' n := by
  have level := ((mem16 u).and (mem16 v)).mono fun n hn =>
    Top.inner__eq_zero_eq_unit hQ (T.fn164 n) hn.1 hn.2 hφ h₀ h₁
  have gtZero := T.gtZero_hyperfilter_low hQ (φ := φ) fun e => hφ (by rw [e, LinearMap.zero_apply])
  have h6 := T.gtZero_hyperfilter_low hQ (φ := ψ) fun e => h₁ (by rw [e, LinearMap.zero_apply])
  exact ⟨T.inner__eq_zero19 gtZero h6 (level.mono fun _ => And.left), ((T.U.clsEqEqEqMap_sup'Eq Unit).eq_gt_eq_gt_eq2 gtZero h6).2.symm.trans
    ((T.U.clsEqEqEqMap_sup'Eq Unit).eq470 (field35 (level.mono fun _ => And.right)))⟩
theorem unit_eq_aux (g : GLfin p) (h : φ ≠ 0) : T.Ω.a.unit2 g (T.H φ) = T.H (aux49 g φ) := by
  refine (T.impGtZeroHyperfilter g _ (T.gtZero_hyperfilter_low hQ h)).trans ((T.U.clsEqEqEqMap_sup'Eq Unit).eq470 (field35 ?_))
  filter_upwards [mem40 g] with n hn
  rw [unit_eq_map_one hQ, ker_map_one_toLinearMap hn, low]
theorem unit_eq_unit4 (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    T.d.unit2 (Q.F u ⊞₂ Q.F v) = T.d.unit2 (Q.F u) ⊞₂ T.d.unit2 (Q.F v) :=
  unit_eq_unit14 _ ((T.inner__unit_eq_zero_and_inner__unit hQ u0 h₀ h₁).1.trans_le (zero_le_inner_ Q u0 fun e => h₁ (by rw [e, map_zero])))

theorem gLfin_eq_gt_unit : GLfinNeZero T.Ω.a (fun v => T.d.unit2 (Q.F v)) T.H where
  gLfinNeZeroImpUnit g v fn94 := by rw [← T.d.unit_eq_unit16, Q.gLfinNeZeroImpUnit g v fn94]
  gLfinImpUnit g φ hφ := T.unit_eq_aux hQ g hφ.1
  zModNeZeroImpSmul c v hc := by rw [Q.zModNeZeroImpSmul c v hc]
  zModNeZeroImpSmul2 c φ hc := congrArg T.U.eq25 (funext fun n => by rw [low, low, LinearMap.ker_smul φ c hc])
  mean := (unit_average_eq_average4 _ _).trans Q.mean
  opposite2 := T.opposite2 hQ (by simp)
  inner_ZeroOneEqZero := (T.inner__unit_eq_zero_and_inner__unit hQ (ψ := coordFn p 1) (ne_zero12 0) (by simp) (by simp)).1
  inner_ZeroCoordFnOneEq := (T.inner__unit_eq_zero_and_inner__unit hQ (v := e p 1) (ne_zero12 0) (by simp) (by simp)).2
  inner_CoordFnZeroCoordFnOne := (T.inner__eq_zero_eq_unit hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).1
  zeroAddOneEqZero := by
    have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (coordFn p 0) h
    rw [← T.unit_eq_unit4 hQ (ψ := coordFn p 1 - coordFn p 0) ne (by simp) (by simp),
      ← T.unit_eq_unit4 hQ (ψ := coordFn p 1) (ne_zero12 0) (by simp) (by simp), Q.zeroAddOneEqZero]
  coordFnZeroAddCoordFnOne := by
    rw [(T.inner__eq_zero_eq_unit hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2,
      (T.inner__eq_zero_eq_unit hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2]
    refine congrArg T.U.eq25 (funext fun n => congrArg (fun B => (T.c n).unit2 (fn149 Q B) ⊞₂ T.V' n) ?_)
    ext v
    simp +contextual [mem_inf, and_assoc]

theorem pred5 {n n' : O.M.F} (ho : RFiltration.Opposite n n') (hk : ∀ i, RFiltration.Pred64 n n' (Q.F (e p i))) :
    RFiltration.Opposite (T.d.unit2 n) (T.d.unit2 n') ∧ ∀ i, RFiltration.Pred64 (T.d.unit2 n) (T.d.unit2 n') (T.H (coordFn p i)) := by
  have level := fun i m => opposite_unit_and_pred (T.fn164 m) ho (pred_coordOf hQ ho hk _)
    (coordOf_ker_coordFn_eq (p := p) (Finset.range m) i ▸ pred_coordOf hQ ho hk _)
  have opposite2 : RFiltration.Opposite (T.d.unit2 n) (T.d.unit2 n') := T.U.opposite_unit4 T.c (.of_forall fun m => (level 0 m).1)
  refine ⟨opposite2, fun i => (opposite2.eq_pred_iff _).2 ?_⟩
  have gtZero := T.gtZero_hyperfilter_low hQ (isFinCovec_coordFn i).1
  have lim := ((T.U.clsEqEqEqMap_sup'Eq Unit).tendsto_eq_gt_inner__inner_ gtZero (FinSystem.Struct29.gtZero_eq_gt_unit T.c n)).add
    ((T.U.clsEqEqEqMap_sup'Eq Unit).tendsto_eq_gt_inner__inner_ gtZero (FinSystem.Struct29.gtZero_eq_gt_unit T.c n'))
  rw [unit_eq_gt_unit, unit_eq_gt_unit]
  exact tendsto_nhds_unique lim
    (tendsto_const_nhds.congr fun m => (((level i m).1.eq_pred_iff _).1 (level i m).2).symm)
end TowerConstants2

theorem pred_and_zeroAnd_of_exists_struct (O : Struct25 K (GLfin p)) (Q : Zero2 O.a) (hQ : Q.Pred62) :
    ∃ (O' : Struct25 K (GLfin p)) (d : FintypeSubApp O.a O'.a) (P : VecImpCovec O'.a), (∀ v ≠ 0, P.F v = d.unit2 (Q.F v)) ∧
      ∀ G : VecImpCovec O.a, Q.Def4 G → ∃ G' : VecImpCovec O'.a, d.Pred10 G G' ∧ VecImpCovec.ZeroAndZero G' P := by
  obtain ⟨T⟩ := aux475 hQ
  refine ⟨T.Ω, T.d, (T.gLfin_eq_gt_unit hQ).fn279, fun _ _ => rfl, fun G hG => ?_⟩
  obtain ⟨opposite2, aux25⟩ := T.pred5 hQ G.opposite2 (predDef_zero hG)
  have x2 := fun i => (pred_unit_and_inner_ T.d.toFintypeSubImp opposite2 (predDef_zero hG i)).1
  exact ⟨G.map T.d opposite2, VecImpCovec.pred_map2 T.d opposite2, VecImpCovec.ZeroAndZero.symm ⟨x2 0, aux25 0, x2 1, aux25 1⟩⟩

end CoreLib.ModP.Top
