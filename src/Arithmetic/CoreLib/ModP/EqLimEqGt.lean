module

public import Arithmetic.CoreLib.ModP.UnitTheoremGSuccSuccEq
import Arithmetic.CoreLib.ModP.InnerUnitEqInner
import Arithmetic.CoreLib.ModP.NrmUnitEqNrm
import Arithmetic.CoreLib.NSEq.DistAuxPowEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {I : Type} {𝒰 : Ultrafilter I}
open VecImpCovec
def ExtClsFintypeEqGtClsFintype.eq52 {G G' : Type} [Group G] [Group G'] {S T : Struct62 K G} (E : ExtClsFintypeEqGtClsFintype 𝒰 S T) (ρ : G' →* G) :
    ExtClsFintypeEqGtClsFintype 𝒰 (S.eq52 ρ) (T.eq52 ρ) :=
  { toExt := E.toExt.eq52 ρ, U := E.U, U' := E.U', fintypeAppEq := E.fintypeAppEq, fintypeAppEqClsEq := E.fintypeAppEqClsEq, eq53 := E.eq53
    act := fun g => E.act (ρ g), act' := fun g => E.act' (ρ g) }
section Ultra
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem Pred31.aux11 {N : I → FinSystem.{0} K} (x : ∀ i, (N i).F) (A : ℝ≥0) : Pred31 𝒰 fun i => (x i).aux11 A :=
  NSEq18.GtZeroExistsZero.aux406 (.of_forall fun i => RFiltration.aux323 (x i) A)
theorem ClsFintypeSub.tendsto_eq_gt_nrm2 {N : I → FinSystem.{0} K} {Ω} (U : ClsFintypeSub 𝒰 N Ω) (h : ∀ i, (N i).totalOf = 1) {x} (hx : Pred31 𝒰 x) :
    Tendsto (fun i => nrm (x i)) 𝒰 (𝓝 (nrm (U.lim x))) := by
  obtain ⟨V, -, lim⟩ := U.eq_lim h
  rw [← lim x hx]
  exact (V.clsEqEqEqMap_sup'Eq Unit).tendsto_eq_gt_nrm2 hx
namespace ExtClsFintypeEqGtClsFintype
variable {G : Type} [Group G] {S T : Struct62 K G} (E : ExtClsFintypeEqGtClsFintype 𝒰 S T) {x : I → S.src.M.F} (hx : Pred31 𝒰 x)
include hx
theorem tendsto_eq_gt_inner__lim_unit (y : S.src.M.F) : Tendsto (fun n => inner_ (x n) y) 𝒰 (𝓝 (inner_ (E.U.lim x) (E.i.unit2 y))) :=
  E.unit_eq_lim_eq2 y ▸ E.U.tendsto_eq_gt_inner__inner_ (fun _ => S.src.one) hx (Pred31.const y)
theorem pred_eq_gt_and (y : S.src.M.F) :
    Pred31 𝒰 (fun n => x n ⊞₂ y) ∧ E.U.lim (fun n => x n ⊞₂ y) = E.U.lim x ⊞₂ E.i.unit2 y :=
  ⟨hx.box (fun _ => S.src.one) (Pred31.const y), E.unit_eq_lim_eq2 y ▸ E.U.eq_gt_eq_gt_eq2 (fun _ => S.src.one) hx (Pred31.const y)⟩
theorem tendsto_eq_gt_sub_unit_lim (y y' : S.src.M.F) :
    Tendsto (fun n => sub5 y y' (x n)) 𝒰 (𝓝 (sub5 (E.i.unit2 y) (E.i.unit2 y') (E.U.lim x))) :=
  ((E.tendsto_eq_gt_inner__lim_unit hx y).add (E.tendsto_eq_gt_inner__lim_unit hx y')).neg
theorem tendsto_eq_gt2 (A : ℝ≥0) :
    Tendsto (fun n => dist (x n) ((x n).aux11 A)) 𝒰 (𝓝 (dist (E.U.lim x) ((E.U.lim x).aux11 A))) :=
  E.U.eq_gt_aux_eq_aux (fun _ => S.src.one) A hx ▸ E.U.tendsto_eq_gt_dist2 (fun _ => S.src.one) hx (Pred31.aux11 x A)
end ExtClsFintypeEqGtClsFintype
end Ultra
variable [IsAlgClosed K]
set_option linter.unusedSectionVars false
theorem tendsto_eq_gt_eq_gt_eq_gt {N : I → FinSystem.{0} K} {Ω} (U : ClsFintypeSub 𝒰 N Ω) (h : ∀ i, (N i).totalOf = 1)
    (z : OnePoint (ZMod p) → ∀ i, (N i).F) (hz : ∀ s, Pred31 𝒰 (z s)) :
    Tendsto (fun i => fn233 fun s => z s i) 𝒰 (𝓝 (fn233 fun s => U.lim (z s))) := by
  obtain ⟨V, -, lim⟩ := U.eq_lim h
  have gtZero : ∀ v ∈ Finset.univ.map (ptEmb (K := K) p), RFiltration.GtZeroExistsZero 𝒰 (z (Function.invFun (ptEmb p) v)) := fun _ _ => hz _
  simp only [← fun s => lim (z s) (hz s), fn233, field19]
  rw [frobLimit_eq_gt_eq_gt_frobLimit_eq p _ _ V (fun i => (h i).le) _ gtZero]
  exact (V.clsEqEqEqMap_sup'Eq Unit).tendsto_eq_gt_nrm2 (gtZero_eq_gt_frobLimit p _ _ (fun i => (h i).le) _ gtZero)
variable {S T : Struct62 K (GLfin p)} (E : ExtClsFintypeEqGtClsFintype 𝒰 S T) {X : VecImpCovec S.src.a} {ε : I → ℝ}
open NSDistUnitAux
omit [IsAlgClosed K] in
private theorem Imp2.lawOn_eq_lawOn3 {M : FinSystem.{0} K} {a : SysAction (GLfin p) M} {X : VecImpCovec a} {η : ℝ} (Φ : Imp2 X η) {j} (hj : j ≠ 0) :
    (Φ.H j).lawOn = Φ.H₀.lawOn := by
  obtain ⟨g, rfl⟩ := NSAnd3.eq421 hj
  rw [← Φ.gLfinImpUnit g _ (ne_zero12 0)]
  exact FinSystem.lawOn_eq_lawOn7 _ _ _
omit [IsAlgClosed K] in
private theorem pred_eq_gt (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, Imp2 X (ε n)) {j} (hj : j ≠ 0) :
    Pred31 𝒰 fun n => (Φ n).H j := by
  refine Pred31.aux461 (x := fun n => (Φ n).H₀) (fun δ hδ => ?_) fun n => (Φ n).lawOn_eq_lawOn3 hj
  obtain ⟨A, hA⟩ := Pred31.const (𝒰 := 𝒰) X.fieldEqGt (δ / 2) (half_pos hδ)
  refine ⟨A, ?_⟩
  filter_upwards [hA, hε.eventually (eventually_le_nhds (half_pos hδ))] with n h₁ h₂
  linarith [(Φ n).tail A]
private theorem Imp2.eq_lim_eq_gt (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, Imp2 X (ε n)) :
    ∃ Φ' : Imp2 (X.fn266 E.i) 0, ∀ j, Φ'.H j = E.U.lim fun n => (Φ n).H j := by
  have one : ∀ _ : I, S.src.M.totalOf = 1 := fun _ => S.src.one
  have h₀ := pred_eq_gt hε Φ (ne_zero12 0)
  refine ⟨{
    H j := E.U.lim fun n => (Φ n).H j
    gLfinImpUnit g j hj := by simp only [E.unit_eq_gt_unit3 _ (pred_eq_gt hε Φ hj), fun n => (Φ n).gLfinImpUnit g j hj]
    zModNeZeroImpSmul2 c j hc := by simp only [fun n => (Φ n).zModNeZeroImpSmul2 c j hc]
    tail A := by
      rw [fieldEq_eq_unit_fieldEq, dist_unit_aux_eq]
      exact le_of_tendsto_of_tendsto' (E.tendsto_eq_gt2 h₀ A) (hε.const_add _) fun n => (Φ n).tail A
    norm := by
      rw [fieldEq_eq_unit_fieldEq, nrm_unit_eq_nrm2]
      exact le_of_tendsto_of_tendsto' ((E.U.tendsto_eq_gt_nrm2 one h₀).sub_const _).abs hε fun n => (Φ n).norm
    mean := le_of_tendsto_of_tendsto' (E.U.tendsto_eq_gt_average2 one h₀).abs hε fun n => (Φ n).mean
    aux25 i hi := le_of_tendsto_of_tendsto' (E.tendsto_eq_gt_sub_unit_lim h₀ _ _) hε fun n => (Φ n).aux25 i hi
    absInner_Zero := by
      simp only [eq_unit6, nrm_unit_eq_nrm2]
      exact le_of_tendsto_of_tendsto' (((E.tendsto_eq_gt_inner__lim_unit h₀ _).add (E.tendsto_eq_gt_inner__lim_unit h₀ _)).sub_const _).abs hε
        fun n => (Φ n).absInner_Zero
    aux38 := ?_ }, fun _ => rfl⟩
  have label := fun s => E.pred_eq_gt_and (pred_eq_gt hε Φ (absInfty_ne_zero2 s)) (((p : ℝ≥0) / (p + 1)) • X.h 0)
  have lim := tendsto_eq_gt_eq_gt_eq_gt E.U one _ fun s => (label s).1
  simp only [fun s => (label s).2, unit_smul_eq_smul] at lim
  simp only [eq529, eq_unit6, nrm_unit_eq_nrm2]
  exact ge_of_tendsto' ((lim.pow 2).add hε) fun n => (Φ n).aux38
theorem Imp2.aux363 (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, Imp2 X (ε n)) :
    ∃ Φ' : Imp2 (X.fn266 E.i) 0,
      (Pred31 𝒰 (fun n => (Φ n).zero5) ∧ Φ'.zero5 = E.U.lim fun n => (Φ n).zero5) ∧
      (Pred31 𝒰 (fun n => (Φ n).sig) ∧ Φ'.sig = E.U.lim fun n => (Φ n).sig) ∧
      (∀ G, (∀ n, (Φ n).Def4 G (ε n)) → Φ'.Def4 (G.fn266 E.i) 0) ∧
      (∀ Z, (∀ n, (Φ n).Pred63 (ε n) Z) → Φ'.Pred63 0 (E.i.unit2 Z)) ∧
      ∀ Y, (∀ n, (Φ n).VarT (ε n) Y) → Φ'.VarT 0 (Y.fn266 E.i) := by
  obtain ⟨Φ', hH⟩ := Imp2.eq_lim_eq_gt E hε Φ
  have h₀ := pred_eq_gt hε Φ (ne_zero12 0)
  have aux65 : ExistsImpIsometry fun k => E.U.lim fun n => (Φ n).H (e p k) := by simpa only [hH] using Φ'.aux65
  obtain ⟨x2, h6⟩ := E.U.pred_eq_gt_eq (fun _ => S.src.one) (x := fun k n => (Φ n).H (e p k)) h₀ (fun n => (Φ n).aux65)
    (fun k n => (Φ n).lawOn_eq_lawOn3 (ne_zero12 k)) aux65
  have hb : Φ'.b = E.U.lim fun n => (Φ n).b := by simpa only [Imp2.b, hH] using h6.symm
  obtain ⟨x3, h8⟩ := E.pred_eq_gt_and x2 ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  obtain ⟨x4, h9⟩ := E.pred_eq_gt_and h₀ ((((p : ℝ≥0) + 1) / 2) • X.V')
  refine ⟨Φ', ⟨x3, ?_⟩, ⟨x4, ?_⟩, fun G hG i hi => ?_, fun Z eqGt5 hk => ?_, fun Y hY hk => ?_⟩
  · rw [Imp2.zero5, hb, VecImpCovec.h, eq_unit7, ← unit_smul_eq_smul]
    exact h8.symm
  · rw [Imp2.sig, Imp2.H₀, hH, eq_unit, ← unit_smul_eq_smul]
    exact h9.symm
  · rw [Imp2.H₀, hH]
    exact le_of_tendsto_of_tendsto' (E.tendsto_eq_gt_sub_unit_lim h₀ _ _) hε fun n => hG n i hi
  · simp only [hH, eq_unit6, inner__unit_eq_inner_4, nrm_unit_eq_nrm2]
    exact le_of_tendsto_of_tendsto' ((hε.mul_const _).const_sub _) (E.tendsto_eq_gt_inner__lim_unit h₀ Z)
      fun n => eqGt5 n ((pred_unit_iff_pred E.i).1 hk)
  · simp only [hH, eq529, eq_unit6, eq_unit7, ← unit_eq_unit10, nrm_unit_eq_nrm2]
    exact ge_of_tendsto' (((((E.tendsto_eq_gt_inner__lim_unit h₀ _).const_mul _).const_add _).add_const _).add (hε.mul_const _))
      fun n => hY n ((pred_unit_iff_pred E.i).1 hk)

end CoreLib.ModP
