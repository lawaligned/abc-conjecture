module

public import Arithmetic.CoreLib.ModP.UnitEqUnit2
public import Arithmetic.CoreLib.ModP.ClsFintypeSub

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSEq10
open MetricCone Convexity
variable {K : Type} [Field K] {G : Type} [Group G]

section StepEqStep
variable {M : FinSystem.{0} K} {b b' : M.F} {c : ℕ → ProjLine.OppositePair M} (hc : ∀ n, Eq13 b b' (n + 1) (c n))
include hc

theorem tendsto_eq_gt_dist : Tendsto (fun n : ℕ => dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b) atTop (𝓝 0) := by
  have lim := ((tendsto_const_div_atTop_nhds_zero_nat (√M.totalOf)).add (RFiltration.tendsto_eq_gt_dist_aux_atTop_zero b)).comp
    (tendsto_add_atTop_nat 1)
  rw [add_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hc n).dist_le4 n.succ_ne_zero) lim

theorem tendsto_eq_gt_inner__unit_atTop_inner_ (h : RFiltration.Opposite b b') (x : M.F) :
    Tendsto (fun n => inner_ ((c n).eq54.unit2 x) b) atTop (𝓝 (inner_ x b)) ∧
      Tendsto (fun n => inner_ ((c n).eq54.unit2 x) b') atTop (𝓝 (-inner_ x b)) := by
  have lim := (tendsto_eq_gt_dist hc).const_mul (2 * nrm x)
  rw [mul_zero] at lim
  have h6 : ∀ n, |inner_ ((c n).eq54.unit2 x) b - inner_ x b| ≤ 2 * nrm x * dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b ∧
      |inner_ ((c n).eq54.unit2 x) b' - -inner_ x b| ≤ 2 * nrm x * dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b := fun n => by
    set δ : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹
    have h₁ := abs_le.1 (abs_inner__sub_inner_ ((c n).eq54.unit2 x) (δ • (c n).z) b)
    have h₂ := abs_le.1 (abs_inner__sub_inner_ ((c n).eq54.unit2 x) (δ • (c n).z') b')
    have h₃ := abs_le.1 (abs_inner__sub_inner_ x (δ • (c n).z) b)
    have h₄ := (((c n).opposite2.smul δ).eq_pred_iff _).1 ((c n).opposite2.pred_smul7 (pred_unit2 (c n) x) δ)
    have h₅ : inner_ ((c n).eq54.unit2 x) (δ • (c n).z) = inner_ x (δ • (c n).z) := by
      rw [inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, (c n).inner__unit_eq_inner_8]
    rw [(hc n).dist_le' h] at h₂
    rw [(c n).eq54.nrm_unit_eq_nrm4] at h₁ h₂
    exact ⟨abs_le.2 ⟨by linarith [h₁.2, h₃.1], by linarith [h₁.1, h₃.2]⟩,
      abs_le.2 ⟨by linarith [h₂.2, h₃.2], by linarith [h₂.1, h₃.1]⟩⟩
  exact ⟨tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (h6 n).1) lim),
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (h6 n).2) lim)⟩

theorem dist_unit_le_dist (h : RFiltration.Opposite b b') {N : FinSystem.{0} K} {g : FinSystem.FintypeSubImp M N} {V' : N.F} (hg : FinSystem.OppositeInner_Eq g b V')
    (n : ℕ) (x y : M.F) : dist (g.unit2 x) (g.unit2 y) ≤ dist ((c n).eq54.unit2 x) ((c n).eq54.unit2 y) := by
  obtain rfl := unit_eq5 hg h
  have factor := fun w => (hc n).unit_eq_unit17 n.succ_ne_zero g hg.opposite2 (hg.inner__eq w).le (hg.pred5 w)
  rw [← factor x, ← factor y]
  simpa using g.lipschitzWith_one_unit.dist_le_mul _ _
end StepEqStep

theorem oppositeInner2 {M N P : FinSystem.{0} K} {g : FinSystem.FintypeSubImp M N} {D : FinSystem.FintypeSubImp M P} {V : M.F} {V' : N.F} {W : P.F}
    (hg : FinSystem.OppositeInner_Eq g V V') (opposite2 : RFiltration.Opposite (D.unit2 V) W) (pred5 : ∀ x, RFiltration.Pred64 (D.unit2 V) W (D.unit2 x))
    (inner__eq : ∀ x, inner_ (D.unit2 x) (D.unit2 V) = inner_ x V)
    (le : ∀ x y, dist (g.unit2 x) (g.unit2 y) ≤ dist (D.unit2 x) (D.unit2 y)) : FinSystem.OppositeInner_Eq D V W := by
  refine ⟨opposite2, pred5, inner__eq, fun x y => ?_⟩
  have box : ∀ (r : ℝ≥0) w, D.unit2 (r • V ⊞₂ w) = D.unit2 w ⊞₂ r • D.unit2 V := fun r w => by
    rw [eq70, D.unit_eq_unit8, D.unit_smul_eq_smul_unit]
    rw [D.unit_smul_eq_smul_unit, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, inner__eq]
  have ge : dist (D.unit2 x) (D.unit2 y) ≤ dist (g.unit2 x) (g.unit2 y) := ge_of_tendsto' (hg.dist_eq x y) fun r => by
    rw [← (opposite2.smul r).dist_dist2 (opposite2.pred_smul7 (pred5 x) r) (opposite2.pred_smul7 (pred5 y) r), ← box, ← box]
    simpa using D.lipschitzWith_one_unit.dist_le_mul _ _
  rw [le_antisymm ge (le x y)]
  exact hg.dist_eq x y

theorem unit_eq_unit_of_exists_struct (S : Struct62 K G) (b b' : S.src.M.F) (h : RFiltration.Opposite (S.d.unit2 b) (S.d.unit2 b'))
    (hb : ∀ g, S.src.a.unit2 g b = b) (hb' : ∀ g, S.src.a.unit2 g b' = b') :
    ∃ (T : Struct62 K G) (E : Ext S T) (c : FintypeSubApp S.src.a T.src.a), FinSystem.OppositeInner_Eq c.toFintypeSubImp b (E.i.unit2 b') ∧
      (∀ x, RFiltration.Pred64 b b' x → c.unit2 x = E.i.unit2 x) ∧
      ∀ x, inner_ (S.d.unit2 x) (S.d.unit2 b) ≤ inner_ x b → RFiltration.Pred64 (S.d.unit2 b) (S.d.unit2 b') (S.d.unit2 x) →
        T.d.unit2 (c.unit2 x) = E.i'.unit2 (S.d.unit2 x) := by
  have ho : RFiltration.Opposite b b' := opposite12 S.d.toFintypeSubImp h
  choose c hc using fun n : ℕ => aux356 ho n.succ_ne_zero
  obtain ⟨T, ⟨E⟩⟩ := nonempty_extCls (hyperfilter ℕ) S
  have one : ∀ _ : ℕ, S.src.M.totalOf = 1 := fun _ => S.src.one
  obtain ⟨D, eq53, unit2⟩ := E.U.eq_and2 one Set.univ univ_mem fun n _ => (c n).eq54
  have isValidImpAbsSome := fun x => (unit2 x (fun n => (c n).eq54.unit2 x) fun _ _ => rfl).1
  have lim := fun x => (unit2 x (fun n => (c n).eq54.unit2 x) fun _ _ => rfl).2
  have field157 : ∀ g ι [Fintype ι] (A : S.src.M.Sub ι),
      D.eq53 ι ((S.src.a.hom g).app ι A) = (T.src.a.hom g).app ι (D.eq53 ι A) := fun g ι _ A => by
    rw [eq53 ι A _ fun _ _ => rfl, E.act]
    symm
    refine (eq53 ι _ _ fun n _ => ?_).symm
    obtain ⟨hz, hz'⟩ := (hc n).eq407 ho S.src.a g (hb g) (hb' g)
    exact (app_eq_app7 (c n) S.src.a g hz hz' ι A).symm
  have fix : ∀ x, RFiltration.Pred64 b b' x → D.unit2 x = E.i.unit2 x := fun x hx => by
    rw [lim, E.unit_eq_lim_eq2]
    exact congrArg _ (funext fun n => unit_eq3 (c n) ((hc n).pred5 x hx))
  have prod : ∀ x, inner_ (D.unit2 x) (E.i.unit2 b) = inner_ x b ∧ inner_ (D.unit2 x) (E.i.unit2 b') = -inner_ x b := fun x => by
    rw [lim, E.unit_eq_lim_eq2, E.unit_eq_lim_eq2]
    exact ⟨tendsto_nhds_unique (E.U.tendsto_eq_gt_inner__inner_ one (isValidImpAbsSome x) (Pred31.const b))
        ((tendsto_eq_gt_inner__unit_atTop_inner_ hc ho x).1.mono_left Nat.hyperfilter_le_atTop),
      tendsto_nhds_unique (E.U.tendsto_eq_gt_inner__inner_ one (isValidImpAbsSome x) (Pred31.const b'))
        ((tendsto_eq_gt_inner__unit_atTop_inner_ hc ho x).2.mono_left Nat.hyperfilter_le_atTop)⟩
  have opposite2 : RFiltration.Opposite (E.i.unit2 b) (E.i.unit2 b') := (opposite10 _ _).2 ho
  rw [← fix b ho.pred87] at prod opposite2
  obtain ⟨N, g, V', hg⟩ := S.src.M.oppositeInner b
  refine ⟨T, E.toExt, ⟨D, field157⟩, ?_, fix, fun x hip hx => ?_⟩
  · refine oppositeInner2 hg opposite2 (fun x => (opposite2.eq_pred_iff _).2 ?_) (fun x => (prod x).1) fun x y => ?_
    · rw [(prod x).1, (prod x).2, add_neg_cancel]
    · rw [lim, lim]
      exact ge_of_tendsto' (E.U.tendsto_eq_gt_dist2 one (isValidImpAbsSome x) (isValidImpAbsSome y)) fun n => dist_unit_le_dist hc ho hg n x y
  · refine (congrArg T.d.unit2 (lim x)).trans ?_
    rw [E.unit_lim_eq_lim (isValidImpAbsSome x), E.unit_eq_lim_eq_gt]
    exact congrArg _ (funext fun n => (hc n).unit_eq_unit17 n.succ_ne_zero S.d.toFintypeSubImp h hip hx)

theorem oppositeInner_tow976979_and_unit_eq (O : Struct25 K G) (V : O.M.F) (hV : ∀ g, O.a.unit2 g V = V) :
    ∃ (O' : Struct25 K G) (c : FintypeSubApp O.a O'.a) (V' : O'.M.F),
      FinSystem.OppositeInner_Eq c.toFintypeSubImp V V' ∧ ∀ g, O'.a.unit2 g V' = V' := by
  obtain ⟨N, d, V', a', eq53, field157, fix, -⟩ := O.M.oppositeInner_and_fintypeSub_and V ⟨O.a.toSysAction, O.a.dimOf⟩ hV
  exact ⟨⟨N, ⟨a'.toSysAction, a'.dimOf⟩, d.totalOf.trans O.one⟩, ⟨d, field157⟩, V', eq53, fix⟩

end CoreLib.ModP.NSEq10
