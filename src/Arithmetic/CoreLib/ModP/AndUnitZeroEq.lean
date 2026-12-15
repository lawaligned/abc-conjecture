module

public import Arithmetic.CoreLib.ModP.StructSmulConst
public import Arithmetic.CoreLib.ModP.PredAndVarTAnd
public import Arithmetic.CoreLib.ModP.EqLimEqGt
import Arithmetic.CoreLib.ModP.SigEqSigAnd
import Arithmetic.CoreLib.ModP.MemIcoOne

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open VecImpCovec NSAndInner NSAnd3
theorem and_inner__unit_theoremAt (S : Struct62 K (GLfin p)) {X : VecImpCovec S.src.a} {X' : VecImpCovec S.tgt.a} (hX : S.d.Pred10 X X')
    (z : S.tgt.M.F) (hz : RFiltration.Pred64 X'.V X'.V' z) :
    ∃ (T : Struct62 K (GLfin p)) (E : Ext S T) (Φ : Imp2 (X.fn266 E.i) 0) (Ψ : Imp2 (X.fn266 E.i).aux44 0), Φ.And3 E.i ∧
      inner_ (T.d.unit2 (T.src.a.unit2 (theoremAtSwapTheorem p 0 1) Ψ.sig)) (E.i'.unit2 z) ≤ inner_ (T.d.unit2 Φ.sig) (E.i'.unit2 z) := by
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  choose Φ Ψ pos var _ _ le using fun n : ℕ =>
    pred_and_varT_and S.src.one S.d hX z hz (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := nonempty_extCls (Ultrafilter.of atTop : Ultrafilter ℕ) S
  obtain ⟨Φ', -, ⟨x2, x3⟩, -, pos', var'⟩ := Imp2.aux363 E hε Φ
  obtain ⟨Ψ₁, -, ⟨h8, x4⟩, -⟩ := Imp2.aux363 (E.eq52 (fn119 p)) (X := X.aux44) hε Ψ
  obtain ⟨h6, h9, -⟩ := sig_eq_sig_and (eq_aux2 E.i X) Ψ₁
  refine ⟨T, E.toExt, Φ', h6, ⟨fun Z => pos' Z fun n => pos n Z, fun Y => var' Y fun n => var n Y⟩, ?_⟩
  have h10 : Pred31 (Ultrafilter.of atTop) fun n => S.src.a.unit2 (theoremAtSwapTheorem p 0 1) (Ψ n).sig :=
    h8.aux461 fun n => by rw [SysAction.unit2, FinSystem.fn101, RFiltration.pushforward_lawOn_eq_lawOn]
  have lim : ∀ {x : ℕ → S.src.M.F}, Pred31 (Ultrafilter.of atTop) x → Tendsto (fun n => inner_ (S.d.unit2 (x n)) z)
      (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 (inner_ (T.d.unit2 (E.U.lim x)) (E.i'.unit2 z))) := fun hx => by
    rw [E.unit_lim_eq_lim hx, E.unit_eq_lim_eq_gt]
    exact E.U'.tendsto_eq_gt_inner__inner_ (fun _ => S.tgt.one) (hx.aux461 fun n => unit_lawOn_eq_lawOn _ _) (Pred31.const z)
  have h := le_of_tendsto_of_tendsto' ((lim h10).sub hε) (lim x2) le
  rwa [sub_zero, ← E.unit_eq_gt_unit3 _ h8, ← x3, ← show h6.sig = E.U.lim _ from h9.trans x4] at h
namespace Struct47
variable (σ : Struct47 K p)
theorem pow_eq_integralMul2 {Y γ} (h : σ.Struct57 Y γ) : Y.S ^ 2 = γ.integralMulAdd σ.B.m := by
  obtain ⟨T, E, Φ, -, good, -⟩ := and_inner__unit_theoremAt σ.S h.Pred33 0
    (((σ.B.field44 γ).opposite7.eq_pred_iff _).2 (by rw [inner__zero_eq_zero4, inner__zero_eq_zero4, add_zero]))
  have h₁ := (σ.push E).pow_eq_integralMul (h.push E) Φ
    (sub_le_zero3 (predDef5 (h.push E).compat (good.1 (σ.X.f 2)) (good.1 (σ.X.h 2))))
  rwa [eq452 σ.S.src.one, MeasureFinIsFiniteMeasureSuppIco.map_eq8] at h₁
private theorem unit_zero_eq_const {l : ℝ≥0} (hl : ZeroLtAndAbsEq p σ.B.m l) (Φ : Imp2 (l • σ.X) 0) (Ψ : Imp2 (l • σ.aux44.X) 0)
    (h : inner_ (σ.S.d.unit2 (σ.S.src.a.unit2 (theoremAtSwapTheorem p 0 1) Ψ.sig)) (σ.B.fn162 (ImpGeZeroDivMeasurable.const l).smulAddOne (ImpGeZeroDivMeasurable.const l).defEqSmulAdd 0) ≤
      inner_ (σ.S.d.unit2 Φ.sig) (σ.B.fn162 (ImpGeZeroDivMeasurable.const l).smulAddOne (ImpGeZeroDivMeasurable.const l).defEqSmulAdd 0)) :
    σ.S.d.unit2 Φ.zero5 = σ.B.fn162 (ImpGeZeroDivMeasurable.const l).smulAddOne (ImpGeZeroDivMeasurable.const l).defEqSmulAdd 0 := by
  set γ : ImpGeZeroDivMeasurable (p := p) := .const l
  obtain ⟨n₁, -, -, e₁, k₁⟩ := σ.aux439 hl Φ
  obtain ⟨-, -, -, e₂, k₂⟩ := σ.aux44.aux439 (by rwa [MeasureFinIsFiniteMeasureSuppIco.aux_eq10]) Ψ
  have flip : ∀ δ δ', σ.aux44.B.fn162 δ δ' 1 = σ.B.fn162 δ' δ 1 := fun δ δ' => by
    rw [MeasureFinIsFiniteMeasureSuppIco.fn162, MeasureFinIsFiniteMeasureSuppIco.aux_field_eq_field, MeasureFinIsFiniteMeasureSuppIco.aux_field_eq_field, eq487, eq478, eq70, MeasureFinIsFiniteMeasureSuppIco.fn162]
  have h₁ : inner_ (σ.S.d.unit2 Ψ.zero5) (σ.B.fn162 γ.smulAddOne γ.defEqSmulAdd 1) = 0 :=
    flip _ _ ▸ (AndInner_.fn162 (fun δ => k₂ δ 1 le_rfl) γ.defEqSmulAdd γ.smulAddOne).2
  have h₂ : nrm (σ.B.fn162 γ.smulAddOne γ.defEqSmulAdd 0) ^ 2 ≤
      inner_ (σ.S.d.unit2 (σ.S.src.a.unit2 (theoremAtSwapTheorem p 0 1) Ψ.sig)) (σ.B.fn162 γ.smulAddOne γ.defEqSmulAdd 0) := by
    rw [σ.S.d.unit_eq_unit16, ← unit_theoremAt_zero_one, inner__unit_eq_inner_6, nrm_unit_eq_nrm, show σ.S.d.unit2 Ψ.sig = _ from e₂, flip, inner__eq_inner_, ← inner__eq_nrm_pow2]
    exact (zero_add _).ge.trans ((add_le_add_left ((inner__eq_inner_ _ _).trans h₁).ge _).trans (inner__add_inner__inner_ _ _ _))
  obtain ⟨k₃, h₃⟩ := (andInner2 σ.B γ.smulAddOne γ.defEqSmulAdd zero_ne_one).fn162 γ.defEqSmulAdd γ.smulAddOne
  rw [e₁, inner__eq_inner_ (_ ⊞₂ _), (σ.B.opposite17 _ _ 1).inner__add_inner__inner_ (AndInner_.fn162 (fun δ => k₁ δ 1 le_rfl) _ _).1 k₃, h₃, add_zero,
    inner__eq_inner_ _ (σ.S.d.unit2 Φ.zero5)] at h
  refine eq201 (le_of_eq ?_) (h₂.trans h)
  rw [FintypeSubApp.unit2, nrm_unit_eq_nrm3, n₁, σ.pow_eq_integralMul2 (σ.struct_smul_const l), ← (σ.B.opposite17 _ _ 0).nrm_eq_nrm,
    σ.B.nrm_defEq_smulAdd_pow σ.S.tgt.one]
theorem and_unit_zero_eq {l : ℝ≥0} (hl : ZeroLtAndAbsEq p σ.B.m l) :
    ∃ (T : Struct62 K (GLfin p)) (E : Ext σ.S T) (Φ : Imp2 ((l • σ.X).fn266 E.i) 0), Φ.And3 E.i ∧
      T.d.unit2 Φ.zero5 = (σ.push E).B.fn162 (ImpGeZeroDivMeasurable.const l).smulAddOne (ImpGeZeroDivMeasurable.const l).defEqSmulAdd 0 := by
  set γ : ImpGeZeroDivMeasurable (p := p) := .const l
  have keep := fun δ => (σ.B.zeroAnd11 δ γ).pred_and_pred_absInfty
  have hz : RFiltration.Pred64 (σ.B.field44 γ).V (σ.B.field44 γ).V' (σ.B.fn162 γ.smulAddOne γ.defEqSmulAdd 0) := (σ.B.field44 γ).opposite7.pred83
    (by simpa only [NSMemIcoOne.absInfty_zero_zMod_onePoint_zMod_eq_zero] using (keep γ.smulAddOne (0 : ZMod p)).2.1) (keep γ.defEqSmulAdd OnePoint.infty).2.2
  obtain ⟨T, E, Φ, Ψ, good, le⟩ := and_inner__unit_theoremAt σ.S (σ.struct_smul_const l).Pred33 _ hz
  obtain ⟨Φ', h8, x2⟩ := sig_eq_sig_and (smul_eq_smul37 E.i l σ.X) Φ
  obtain ⟨h6, h9, -⟩ := sig_eq_sig_and ((congrArg VecImpCovec.aux44 (smul_eq_smul37 E.i l σ.X)).trans (smul_aux_eq_smul l _)) Ψ
  have fn162 : (σ.push E).B.fn162 γ.smulAddOne γ.defEqSmulAdd 0 = E.i'.unit2 (σ.B.fn162 γ.smulAddOne γ.defEqSmulAdd 0) := by
    rw [MeasureFinIsFiniteMeasureSuppIco.fn162, MeasureFinIsFiniteMeasureSuppIco.map_field_eq_field, MeasureFinIsFiniteMeasureSuppIco.map_field_eq_field]
    exact (eq551 _ _ _ _).symm
  refine ⟨T, E, Φ, good, x2 ▸ (σ.push E).unit_zero_eq_const (by rwa [MeasureFinIsFiniteMeasureSuppIco.map_eq8]) Φ' h6 ?_⟩
  rwa [fn162, h8, h9]
private theorem aux85 {l : ℝ≥0} (hl : 0 < l) {G γ} (h : σ.Struct57 G γ) {C : ℝ≥0} (hG : Le G (C • σ.X)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ∃ Y₁ Y₂, Eq4 (l • σ.X) (ε • G) Y₁ ∧ Eq4 (ε • G) Y₂ (l • σ.X) ∧
      σ.Struct57 Y₁ ((ImpGeZeroDivMeasurable.const l).add (γ.smul ε)) ∧ σ.Struct57 Y₂ ((ImpGeZeroDivMeasurable.const l).defEqZeroEq (γ.smul ε)) := by
  obtain ⟨R, hR⟩ := NSMemIcoOne.le123 γ
  have small : ∀ c : ℝ≥0, ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ε * c ≤ l := fun c =>
    (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually_le_const hl).filter_mono nhdsWithin_le_nhds
  filter_upwards [small C, small R] with ε h₁ h₂
  have cG : ZeroAndZero (ε • G) σ.X := by simpa only [VecImpCovec.one_ge_zero_smul] using h.compat.symm.smul ε 1
  have x2 := (σ.struct_smul_const l).compat.symm
  have c := h.compat.smul l ε
  have p3 : σ.S.d.Pred10 (ε • G) (σ.B.field44 (γ.smul ε)) := (h.Pred33.smul ε).congr ⟨rfl, rfl⟩
    ⟨(σ.B.smul ε γ _ fun _ => rfl).1.symm, (σ.B.smul ε γ _ fun _ => rfl).2.symm⟩
  have le := hG.smul ε
  rw [VecImpCovec.smul_eq_mul_smul] at le
  obtain ⟨Y₂, s₂⟩ := le.trans (smul12 σ.X h₁) c.symm
  exact ⟨_, Y₂, box3 c, s₂, ⟨((box3 c).zeroAnd11 x2 cG).symm,
      (σ.struct_smul_const l).Pred33.aux16 p3 (box3 c) (σ.B.add _ _ _ fun _ => rfl)⟩, (s₂.zeroAnd14 cG x2).symm,
    p3.aux251 (σ.struct_smul_const l).Pred33 s₂ (NSMemIcoOne.field179 σ.B fun μ hμ =>
      (add_tsub_cancel_of_le ((mul_le_mul_right (hR μ hμ) ε).trans h₂)).symm)⟩
theorem def_zero {l : ℝ≥0} (hl : ZeroLtAndAbsEq p σ.B.m l) {G γ} (h : σ.Struct57 G γ) {C : ℝ≥0} (hG : Le G (C • σ.X))
    {N : FinSystem.{0} K} {a' : SysAction (GLfin p) N} (i : HomTov747052DimOf σ.S.src.a a') (Φ : Imp2 ((l • σ.X).fn266 i) 0) (hΦ : Φ.And3 i) :
    Φ.Def4 (G.fn266 i) 0 := by
  have := σ.B.fin
  have hN : N.totalOf = 1 := (totalOf_eq_totalOf2 i.eq54.toFintypeSubImp).trans σ.S.src.one
  have c : ZeroAndZero (G.fn266 i) ((l • σ.X).fn266 i) :=
    (zeroAnd_iff_zeroAnd2 i).2 (by simpa only [VecImpCovec.one_ge_zero_smul] using h.compat.symm.smul 1 l)
  have h₀ : sub5 ((G.fn266 i).f 0) ((G.fn266 i).h 0) Φ.H₀ ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (le_zero3 (D := 4 * ((p + 1) * nrm ((G.fn266 i).f 0)) ^ 2)
      (tendsto_ge_zero_eq_gt_const_add σ.B.m σ.B.supp hl γ) ?_) (show (0 : ℝ) < 2 * (p + 1) by positivity)
    filter_upwards [σ.aux85 hl.1 h hG] with ε ⟨Y₁, Y₂, s₁, s₂, h₁, h₂⟩
    have le := pow_add_pow_sub hN (aux480 s₁ i) (aux480 s₂ i) (hΦ.2 Y₁) (hΦ.2 Y₂)
    rw [eq452 σ.S.src.one, eq452 σ.S.src.one, eq452 σ.S.src.one, σ.pow_eq_integralMul2 h₁, σ.pow_eq_integralMul2 h₂, σ.pow_eq_integralMul2 (σ.struct_smul_const l),
      smul_eq_smul37 i ε, sub5, f, VecImpCovec.h, smul_eq_smul12, smul_eq_smul19, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, nrm_smul_eq_mul_nrm] at le
    rw [sub5]
    linarith
  have hV : RFiltration.Pred64 (G.fn266 i).V (G.fn266 i).V' Φ.H₀ :=
    pred88 c ((eq_unit_and_eq G i).1 ▸ hΦ.1 _) ((eq_unit_and_eq G i).2 ▸ hΦ.1 _)
  intro j hj
  interval_cases j
  · exact h₀
  · exact sub_le_zero3 (predDef_one ((opposite9 _ 0).pred18 (neg_nonpos.1 h₀)) hV)
  · exact sub_le_zero3 (predDef5 c (hΦ.1 (G.f 2)) (hΦ.1 (G.h 2)))
end Struct47

end CoreLib.ModP
