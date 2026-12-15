module

public import Arithmetic.CoreLib.ModP.ClsFintypeSub
public import Arithmetic.CoreLib.ModP.Box
import Arithmetic.CoreLib.ModP.LeRecMotiveEq
import Arithmetic.CoreLib.ModP.OppositeInner

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable {K : Type} [Field K] {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
def approx (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : ℕ → GLfin p := (and4 ι).choose
structure Eq11 (ι : ℕ ↪ ℕ) (S T : Struct62 K (GLfin p)) where
  E : Ext S T
  E' : Ext S (T.eq52 (theoremGLfinOne p ι))
  atTopInner_Unit : ∀ x y t, (∀ᶠ n in atTop, inner_ (S.src.a.unit2 (approx p ι n) x) y = t) → inner_ (E'.i.unit2 x) (E.i.unit2 y) = t
  atTopInner_UnitApproxEq : ∀ x y t, (∀ᶠ n in atTop, inner_ (S.tgt.a.unit2 (approx p ι n) x) y = t) → inner_ (E'.i'.unit2 x) (E.i'.unit2 y) = t
private theorem approx_one_eq_lmapDomain (ι : ℕ ↪ ℕ) (v) : ∀ᶠ n in atTop, (approx p ι n).1 v = lmapDomainDefCovec ι v :=
  (and4 ι).choose_spec.1 v
private theorem aux_approx_eq (ι : ℕ ↪ ℕ) {φ} (h : IsFinCovec p φ) : ∀ᶠ n in atTop, aux49 (approx p ι n) φ = fn174 ι φ :=
  (and4 ι).choose_spec.2.1 φ h
private theorem approx_mul_approx_inv (ι : ℕ ↪ ℕ) (g) :
    ∀ᶠ n in atTop, approx p ι n * g * (approx p ι n)⁻¹ = theoremGLfinOne p ι g := (and4 ι).choose_spec.2.2.1 g
theorem aux74 (ι : ℕ ↪ ℕ) (S : Struct62 K (GLfin p)) : ∃ T, Nonempty (Eq11 ι S T) := by
  obtain ⟨T, ⟨E⟩⟩ := nonempty_extCls (hyperfilter ℕ) S
  have conj := fun g => Nat.hyperfilter_le_atTop (approx_mul_approx_inv (p := p) ι g)
  obtain ⟨j, hj⟩ := NSClsFintypeEq.eq_gt_eq_gt10 ⟨E.U, E.act⟩ (approx p ι) (theoremGLfinOne p ι) conj
  obtain ⟨j', hj'⟩ := NSClsFintypeEq.eq_gt_eq_gt10 ⟨E.U', E.act'⟩ (approx p ι) (theoremGLfinOne p ι) conj
  have comm : ∀ x, T.d.unit2 (j.unit2 x) = j'.unit2 (S.d.unit2 x) := fun x => by
    rw [(hj x).2, (hj' _).2, E.unit_lim_eq_lim (hj x).1]
    exact congrArg _ (funext fun n => S.d.unit_eq_unit16 _ x)
  refine ⟨T, ⟨E.toExt, ⟨j, j', comm⟩, fun x y t h => ?_, fun x y t h => ?_⟩⟩
  · rw [(hj x).2, E.unit_eq_lim_eq2]
    exact tendsto_nhds_unique (E.U.tendsto_eq_gt_inner__inner_ (fun _ => S.src.one) (hj x).1 (Pred31.const y))
      (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop (h.mono fun _ e => e.symm)))
  · rw [(hj' x).2, E.unit_eq_lim_eq_gt]
    exact tendsto_nhds_unique (E.U'.tendsto_eq_gt_inner__inner_ (fun _ => S.tgt.one) (hj' x).1 (Pred31.const y))
      (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop (h.mono fun _ e => e.symm)))
section Sec13
variable {ι : ℕ ↪ ℕ} {O P : Struct25 K (GLfin p)} (i : HomTov747052DimOf O.a P.a) (j : HomTov747052DimOf O.a (P.a.comp (theoremGLfinOne p ι)))
  (h : ∀ x y t, (∀ᶠ n in atTop, inner_ (O.a.unit2 (approx p ι n) x) y = t) → inner_ (j.unit2 x) (i.unit2 y) = t)
include h
private theorem unit_eq_unit {x y} (e : ∀ᶠ n in atTop, O.a.unit2 (approx p ι n) x = y) : j.unit2 x = i.unit2 y := by
  have prod := h x y (nrm y ^ 2) (e.mono fun n hn => by rw [hn, inner__eq_nrm_pow2])
  obtain ⟨n, hn⟩ := e.exists
  have norm : nrm x = nrm y := hn ▸ (nrm_eq_nrm16 _ _ x).symm
  have sq := dist_pow_eq_pow_add (j.unit2 x) (i.unit2 y)
  rw [prod, HomTov747052DimOf.unit2, HomTov747052DimOf.unit2, nrm_eq_nrm16, nrm_eq_nrm16, norm] at sq
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (sq.trans (by ring)))
private theorem eqv11 (X : VecImpCovec O.a) : (X.fn266 j).Eqv ((X.fn266 i).eq52 ι) := by
  constructor
  · refine unit_eq_unit i j h ((approx_one_eq_lmapDomain ι (e p 0)).mono fun n hn => ?_)
    rw [X.gLfinNeZeroImpUnit _ _ (ne_zero12 0), hn]
  · refine unit_eq_unit i j h ((aux_approx_eq ι (isFinCovec_coordFn (p := p) 0)).mono fun n hn => ?_)
    exact (X.gLfinImpUnit _ _ (isFinCovec_coordFn 0)).trans (congrArg X.H hn)
end Sec13
private theorem inner__unit_eq_inner__unit_inv {M : FinSystem.{0} K} (a : SysAction G M) (g : G) (x y : M.F) :
    inner_ (a.unit2 g x) y = inner_ x (a.unit2 g⁻¹ y) := by
  conv_lhs => rw [← SysAction.unit_one_eq (a := a) y, ← mul_inv_cancel g, SysAction.unit_mul_eq_unit]
  exact inner__eq_inner_15 _ _ _ _
namespace Eq11
variable {ι : ℕ ↪ ℕ} {S T : Struct62 K (GLfin p)} (σ : Eq11 ι S T)
theorem eqv2 (X : VecImpCovec S.src.a) : (X.fn266 σ.E'.i).Eqv ((X.fn266 σ.E.i).eq52 ι) :=
  eqv11 σ.E.i σ.E'.i σ.atTopInner_Unit X
theorem eqv12 (X : VecImpCovec S.tgt.a) : (X.fn266 σ.E'.i').Eqv ((X.fn266 σ.E.i').eq52 ι) :=
  eqv11 σ.E.i' σ.E'.i' σ.atTopInner_UnitApproxEq X
theorem pred6 (X : VecImpCovec S.src.a) (n : ℕ) (A : S.src.M.Sub Unit)
    (h : ∀ v ψ, coordFn p n v = 0 → IsFinCovec p ψ → ψ v ≠ 0 → RFiltration.Pred37 (X.F v) (X.H ψ) A) (v ψ)
    (fn94 : coordFn p (ι n) v = 0) (hψ : IsFinCovec p ψ) (h' : ψ v ≠ 0) :
    RFiltration.Pred37 ((X.fn266 σ.E.i).F v) ((X.fn266 σ.E.i).H ψ) (σ.E'.i.hom.app Unit A) := by
  have ne : v ≠ 0 := fun e => h' (by rw [e, map_zero])
  have zero : ∀ᶠ m in atTop, inner_ (S.src.a.unit2 (approx p ι m) (RFiltration.indic A)) (X.F v) = 0 ∧
      inner_ (S.src.a.unit2 (approx p ι m) (RFiltration.indic A)) (X.H ψ) = 0 := by
    filter_upwards [aux_approx_eq ι (isFinCovec_coordFn (p := p) n)] with m hm
    rw [inner__unit_eq_inner__unit_inv, inner__unit_eq_inner__unit_inv, X.gLfinNeZeroImpUnit _ _ ne, X.gLfinImpUnit _ _ hψ]
    refine X.inner__indic_eq_zero_and_inner__indic (.inr (isFinCovec_coordFn n)) h ?_ (hψ.aux49 _) ?_
    · rw [← coordFn_eq_coordFn, ← hm] at fn94
      exact fn94
    · exact fun e => h' ((congrArg ψ (LinearEquiv.symm_apply_apply _ v)).symm.trans e)
  rw [RFiltration.Pred37, ← indic_eq_indic_app _ (σ.E'.i.dimOf Unit), VecImpCovec.eq_unit6, VecImpCovec.eq_unit7]
  exact (congrArg₂ (· + ·) (σ.atTopInner_Unit _ _ 0 (zero.mono fun _ e => e.1))
    (σ.atTopInner_Unit _ _ 0 (zero.mono fun _ e => e.2))).trans (add_zero 0)
end Eq11
def HomTov747052DimOf.eqEqEq4 {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N} (i : HomTov747052DimOf (a.comp (fn119 p)) b) :
    HomTov747052DimOf a (b.comp (fn119 p)) where
  hom := i.hom
  dimOf := i.dimOf
  field157 g ι _ S := by
    have h := i.field157 (fn119 p g) ι S
    simp only [SysAction.comp, eq557] at h
    exact h
def Ext.eqEqEq4 {S T : Struct62 K (GLfin p)} (E : Ext (S.eq52 (fn119 p)) T) : Ext S (T.eq52 (fn119 p)) :=
  ⟨E.i.eqEqEq4, E.i'.eqEqEq4, E.comm⟩
theorem oppositeInner_tow976979_and_unit_eq (O : Struct25 K G) (V : O.M.F) (hV : ∀ g, O.a.unit2 g V = V) :
    ∃ (O' : Struct25 K G) (c : FintypeSubApp O.a O'.a) (V' : O'.M.F),
      FinSystem.OppositeInner_Eq c.toFintypeSubImp V V' ∧ ∀ g, O'.a.unit2 g V' = V' := NSEq10.oppositeInner_tow976979_and_unit_eq O V hV
theorem opposite_unit_and_pred_unit_and_pred {M N : FinSystem.{0} K} {c : FinSystem.FintypeSubImp M N} {V V'} (h : FinSystem.OppositeInner_Eq c V V') {x x' : M.F}
    (ho : RFiltration.Opposite x x') (hk : RFiltration.Pred64 x x' V) : RFiltration.Opposite (c.unit2 x) (c.unit2 x') ∧
      RFiltration.Pred64 (c.unit2 x) (c.unit2 x') (c.unit2 V) ∧ RFiltration.Pred64 (c.unit2 x) (c.unit2 x') V' := NSEq10.opposite_unit_and_pred_unit_and_pred h ho hk
theorem unit_eq_unit_of_exists_struct (S : Struct62 K G) (b b' : S.src.M.F) (h : RFiltration.Opposite (S.d.unit2 b) (S.d.unit2 b'))
    (hb : ∀ g, S.src.a.unit2 g b = b) (hb' : ∀ g, S.src.a.unit2 g b' = b') :
    ∃ (T : Struct62 K G) (E : Ext S T) (c : FintypeSubApp S.src.a T.src.a), FinSystem.OppositeInner_Eq c.toFintypeSubImp b (E.i.unit2 b') ∧
      (∀ x, RFiltration.Pred64 b b' x → c.unit2 x = E.i.unit2 x) ∧
      ∀ x, inner_ (S.d.unit2 x) (S.d.unit2 b) ≤ inner_ x b → RFiltration.Pred64 (S.d.unit2 b) (S.d.unit2 b') (S.d.unit2 x) →
        T.d.unit2 (c.unit2 x) = E.i'.unit2 (S.d.unit2 x) := NSEq10.unit_eq_unit_of_exists_struct S b b' h hb hb'
theorem eq_of_exists6 (O : ℕ → Struct25 K G) (d : ∀ n, FintypeSubApp (O n).a (O (n + 1)).a) :
    ∃ (Ω : Struct25 K G) (l : ∀ n, FintypeSubApp (O n).a Ω.a), (∀ n x, (l (n + 1)).unit2 ((d n).unit2 x) = (l n).unit2 x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).unit2 (x m) ∧ y (m + 1) = (d m).unit2 (y m) ∧ inner_ (x m) (y m) = t) →
        inner_ ((l n).unit2 (x n)) ((l n).unit2 (y n)) = t := NSClsFintypeEq.eq_of_exists6 O d
theorem ext_fintype_add_one_app_eq_app (S : ℕ → Struct62 K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : Struct62 K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A :=
  NSClsFintypeEq.ext_fintype_add_one_app_eq_app S E

end CoreLib.ModP
