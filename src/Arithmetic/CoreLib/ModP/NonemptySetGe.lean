module

public import Arithmetic.CoreLib.ModP.AndUnitZeroEq
public import Arithmetic.CoreLib.ModP.SetGeZero
import Arithmetic.CoreLib.ModP.InnerUnitEqInner
import Arithmetic.CoreLib.ModP.InnerIndicEqZero
import Arithmetic.CoreLib.ModP.PredUnitGeZeroField
import Arithmetic.CoreLib.ModP.CompUnitOneEq
import Arithmetic.CoreLib.ModP.OverPush

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open VecImpCovec
namespace Struct47
variable (σ : Struct47 K p)
def ExistsImpGeEq (G : VecImpCovec σ.S.src.a) : Prop := ∃ (γ : ImpGeZeroDivMeasurable (p := p)) (C : ℝ≥0), σ.Struct57 G γ ∧ Le G (C • σ.X)
theorem existsImp21 : σ.ExistsImpGeEq σ.X :=
  ⟨.const 1, 1, by simpa only [VecImpCovec.one_ge_zero_smul] using σ.struct_smul_const 1, by rw [VecImpCovec.one_ge_zero_smul]; exact Le.aux37 _⟩
theorem ExistsImpGeEq.push {σ : Struct47 K p} {G} (h : σ.ExistsImpGeEq G) {T} (E : Ext σ.S T) : (σ.push E).ExistsImpGeEq (G.fn266 E.i) :=
  let ⟨γ, C, struct3, le⟩ := h
  ⟨γ, C, struct3.push E, smul_eq_smul37 E.i C σ.X ▸ le.fn266 E.i⟩
theorem ExistsImpGeEq.aux44 {σ : Struct47 K p} {G} (h : σ.ExistsImpGeEq G) : σ.aux44.ExistsImpGeEq G.aux44 :=
  let ⟨γ, C, struct3, le⟩ := h
  ⟨γ, C, struct3.aux44, smul_aux_eq_smul C σ.X ▸ le.aux44⟩
omit [IsAlgClosed K] in
private theorem ExistsImpGeEq.zeroAnd11 {σ : Struct47 K p} {G} (h : σ.ExistsImpGeEq G) : ZeroAndZero σ.X G :=
  let ⟨_, _, struct3, _⟩ := h
  struct3.compat
private theorem def_zero_of_exists_struct {l : ℝ≥0} (hl : ZeroLtAndAbsEq p σ.B.m l) :
    ∃ (T : Struct62 K (GLfin p)) (E : Ext σ.S T) (Φ : Imp2 (l • σ.X.fn266 E.i) 0), Φ.And3 E.i ∧
      T.d.unit2 Φ.zero5 = (σ.push E).B.fn162 (ImpGeZeroDivMeasurable.const l).smulAddOne (ImpGeZeroDivMeasurable.const l).defEqSmulAdd 0 ∧
      ∀ G, σ.ExistsImpGeEq G → Φ.Def4 (G.fn266 E.i) 0 := by
  obtain ⟨T, E, Φ, good, fn162⟩ := σ.and_unit_zero_eq hl
  refine ⟨T, E, ?_⟩
  rw [← smul_eq_smul37]
  exact ⟨Φ, good, fn162, fun G ⟨_, _, struct3, le⟩ => σ.def_zero hl struct3 le E.i Φ good⟩
theorem zero_le_inner__indic {l : ℝ≥0} (hl : ZeroLtAndAbsEq p σ.B.m l) :
    ∃ (T : Struct62 K (GLfin p)) (E : Ext σ.S T) (u : T.src.M.F),
      T.d.unit2 u = (σ.push E).B.fn162 (ImpGeZeroDivMeasurable.const l).defEqSmulAdd (ImpGeZeroDivMeasurable.const l).smulAddOne 0 ∧
      (∀ g, T.src.a.unit2 (theoremGLfinOne p succSucc_injectiveTheorem g) u = u) ∧ (σ.X.fn266 E.i).PredDefEqv 0 u ∧
      (∀ G, σ.ExistsImpGeEq G → (G.fn266 E.i).PredDefEqv 1 u) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, coordFn p 2 v = 0 → IsFinCovec p ψ → ψ v ≠ 0 → RFiltration.Pred37 (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ inner_ (RFiltration.indic (E.i.hom.app Unit A)) u := by
  obtain ⟨T, E, Φ, good, fn162, aux25⟩ := σ.aux44.def_zero_of_exists_struct (l := l) (by rwa [MeasureFinIsFiniteMeasureSuppIco.aux_eq10])
  have f_eq : ∀ (G : VecImpCovec σ.S.src.a) i, (G.aux44.fn266 E.i).f i = (G.fn266 E.eqEqEq4.i).h i :=
    fun G i => congrArg E.i.unit2 (G.eq487 i)
  have h_eq : ∀ (G : VecImpCovec σ.S.src.a) i, (G.aux44.fn266 E.i).h i = (G.fn266 E.eqEqEq4.i).f i :=
    fun G i => congrArg E.i.unit2 (G.eq478 i)
  refine ⟨T.eq52 (fn119 p), E.eqEqEq4, Φ.zero5, ?_, fun g => ?_, ?_, fun G hG => ?_, fun A hA => ?_⟩
  · refine fn162.trans ((eq70 _ _).trans ?_)
    simp only [MeasureFinIsFiniteMeasureSuppIco.fn162, MeasureFinIsFiniteMeasureSuppIco.map_field_eq_field, MeasureFinIsFiniteMeasureSuppIco.aux_field_eq_field]
    exact congrArg₂ _ (congrArg E.i'.unit2 (eq478 _ 0)) (congrArg E.i'.unit2 (eq487 _ 0))
  · exact (congrArg (T.src.a.unit2 · Φ.zero5) (theoremG_eq_theoremG succSucc_injectiveTheorem g)).trans (Φ.unit_theoremG_succSucc_zero5 _)
  · have o := NSAnd3.opposite9 (σ.X.aux44.fn266 E.i) 0
    have h := o.pred83 (Imp2.Def4.pred_lmapDomain_succSucc_and_of_predDef_zero Φ (aux25 _ σ.existsImp21.aux44)).1
      (o.pred_smul6 (o.pred_smul6 o.pred81 l) (((p : ℝ≥0) + 1) / 2))
    rw [PredDefEqv, ← f_eq, ← h_eq]
    exact h.symm
  · have hc : ZeroAndZero (l • σ.X.aux44.fn266 E.i) (G.aux44.fn266 E.i) := by
      simpa only [VecImpCovec.one_ge_zero_smul] using ((zeroAnd_iff_zeroAnd2 E.i).2 hG.aux44.zeroAnd11).smul l 1
    rw [PredDefEqv, ← f_eq, ← h_eq]
    exact (Φ.predDef_add_one_and hc (aux25 _ hG.aux44 2 le_rfl) 0).2.symm
  · have h := NSEqEq.zero_le_inner__unit Φ good (z := RFiltration.indic A) ?_ fun v fn94 h₂ => ?_
    · rwa [HomTov747052DimOf.unit2, indic_eq_indic_app] at h
    · rw [VecImpCovec.h, smul_eq_smul19, inner__smul_eq_mul_inner_2, eq_unit7, HomTov747052DimOf.unit2, HomTov747052DimOf.unit2, inner__eq_inner_15, ← VecImpCovec.h, eq478,
        (NSEqEq.inner__indic_eq_zero σ.X hA (ne_zero12 0) (by simp)).1, mul_zero]
    · rw [smul_eq_smul12, inner__smul_eq_mul_inner_2, eq_unit6, HomTov747052DimOf.unit2, HomTov747052DimOf.unit2, inner__eq_inner_15, eq_linearCombination, (NSEqEq.inner__indic_eq_zero σ.X hA fn94 h₂).2,
        mul_zero]
theorem zero13 {l : ℝ≥0} (hl : ZeroLtAndAbsEq p σ.B.m l) :
    ∃ (T : Struct62 K (GLfin p)) (E : Ext σ.S T) (Q : Zero2 T.src.a),
      (∀ v ≠ 0, T.d.unit2 (Q.F v) = ((σ.push E).B.field44 (ImpGeZeroDivMeasurable.const l).defFactPrime).F v) ∧
      (p ^ 2 + 1) * nrm (Q.F (e p 0)) ^ 2 ≤ fn233 (fun s => Q.F (absInftyEqGtOne s)) ^ 2 ∧
      (∀ G, σ.ExistsImpGeEq G → Q.Def4 (G.fn266 E.i)) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, coordFn p 1 v = 0 → IsFinCovec p ψ → ψ v ≠ 0 → RFiltration.Pred37 (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ inner_ (RFiltration.indic (E.i.hom.app Unit A)) (Q.F (e p 0)) := by
  obtain ⟨T₀, ⟨sh⟩⟩ := aux74 succSucc_injectiveTheorem σ.S
  obtain ⟨T₁, E₁, u, unitEqConst, fixed, kX, x3, pos⟩ := (σ.push sh.E).zero_le_inner__indic (l := l) (by rwa [MeasureFinIsFiniteMeasureSuppIco.map_eq8])
  obtain ⟨T₂, E₂, Φ, good, zero5, aux25⟩ := ((σ.push sh.E).push E₁).def_zero_of_exists_struct (l := l)
    (by rwa [MeasureFinIsFiniteMeasureSuppIco.map_eq8, MeasureFinIsFiniteMeasureSuppIco.map_eq8])
  have link : NSEqEq.EqEq (((σ.push sh.E).push E₁).push E₂) l Φ (E₂.i.unit2 u) := by
    refine ⟨by rwa [MeasureFinIsFiniteMeasureSuppIco.map_eq8, MeasureFinIsFiniteMeasureSuppIco.map_eq8, MeasureFinIsFiniteMeasureSuppIco.map_eq8], zero5, ?_, fun g => ?_,
      (pred82 _ _).2 kX⟩
    · refine (E₂.comm u).trans ((congrArg _ unitEqConst).trans ((eq551 _ _ _ _).trans ?_))
      simp only [MeasureFinIsFiniteMeasureSuppIco.fn162, MeasureFinIsFiniteMeasureSuppIco.map_field_eq_field]
      rfl
    · exact (E₂.i.unit_eq_unit16 _ u).symm.trans (congrArg _ (fixed g))
  obtain ⟨T, E₃, Q, line, star, hG, hz⟩ := link.zero13
  refine ⟨T, (sh.E'.trans ((E₁.trans E₂).eq52 _)).trans E₃, Q, fun v fn94 => ?_, star, fun G x2 => ?_,
    fun A hA => ?_⟩
  · rw [line v fn94]
    simp only [MeasureFinIsFiniteMeasureSuppIco.map_field_eq_field]
    exact congrArg (fun x => E₃.i'.unit2 (E₂.i'.unit2 (E₁.i'.unit2 x))) ((sh.eqv12 _).F fn94).symm
  · have x4 := (x2.push sh.E).push E₁
    have h := hG _ (x4.push E₂).zeroAnd11 (aux25 _ x4) ((pred82 _ _).2 (x3 _ (x2.push sh.E)))
    let j (x : T₀.src.M.F) : T.src.M.F := E₃.i.unit2 (E₂.i.unit2 (E₁.i.unit2 x))
    have move (z) : RFiltration.Pred64 (j ((G.fn266 sh.E'.i).f 0)) (j ((G.fn266 sh.E'.i).h 0)) z =
        RFiltration.Pred64 (j (((G.fn266 sh.E.i).eq52 succSucc_injectiveTheorem).f 0)) (j (((G.fn266 sh.E.i).eq52 succSucc_injectiveTheorem).h 0)) z := by
      rw [(sh.eqv2 G).1, (sh.eqv2 G).2]
    exact ⟨(move _).mpr h.1, (move _).mpr h.2⟩
  · have hA₀ := sh.pred6 σ.X 1 A hA
    set A₀ := sh.E'.i.hom.app Unit A
    have zero := fun v fn94 h₂ => NSEqEq.inner__indic_eq_zero (σ.X.fn266 sh.E.i) hA₀ (v := v) fn94 h₂
    have hF : ∀ v ≠ 0, coordFn p 2 v = 0 → inner_ (E₂.i.unit2 (E₁.i.unit2 (RFiltration.indic A₀)))
        ((l • ((σ.X.fn266 sh.E.i).fn266 E₁.i).fn266 E₂.i).F v) = 0 := fun v fn94 h₂ => by
      rw [smul_eq_smul12, inner__smul_eq_mul_inner_2, eq_unit6, eq_unit6]
      simp only [HomTov747052DimOf.unit2, inner__eq_inner_15]
      rw [(zero v fn94 h₂).1, mul_zero]
    have hH : inner_ (E₂.i.unit2 (E₁.i.unit2 (RFiltration.indic A₀))) ((l • ((σ.X.fn266 sh.E.i).fn266 E₁.i).fn266 E₂.i).h 0) = 0 := by
      rw [VecImpCovec.h, smul_eq_smul19, inner__smul_eq_mul_inner_2, eq_unit7, eq_unit7]
      simp only [HomTov747052DimOf.unit2, inner__eq_inner_15]
      rw [← linearCombination_eq_coordFn, (zero _ (ne_zero12 0) (by simp)).2, mul_zero]
    have h := hz _ (hF _ (ne_zero12 0) (by simp)) hH (NSEqEq.zero_le_inner__unit3 Φ good hH hF zero_ne_one) (NSEqEq.zero_le_inner__unit Φ good hH hF)
      ((pos A₀ hA₀).trans_eq ((inner__eq_inner_15 _ _ _ _).trans (congrArg (inner_ · u) (indic_eq_indic_app _ _ A₀))).symm)
    simp only [HomTov747052DimOf.unit2, indic_eq_indic_app] at h
    exact h
theorem zeroAnd_of_exists_struct {l : ℝ≥0} (hl : ZeroLtAndAbsEq p σ.B.m l) :
    ∃ (T : Struct62 K (GLfin p)) (E : Ext σ.S T) (P : VecImpCovec T.src.a), (σ.push E).Struct57 P (ImpGeZeroDivMeasurable.const l).defFactPrime ∧
      CompatEqSection (l • σ.X.fn266 E.i) P ∧ ∀ G, σ.ExistsImpGeEq G → ZeroAndZero (G.fn266 E.i) P := by
  set c : ImpGeZeroDivMeasurable (p := p) := (ImpGeZeroDivMeasurable.const l).defFactPrime
  obtain ⟨T₁, E₁, R, x3, -, x4, -⟩ := σ.aux44.zero13 (l := l) (by rwa [MeasureFinIsFiniteMeasureSuppIco.aux_eq10])
  obtain ⟨T, E₂, Q, h6, star, x5, pos⟩ := (σ.push E₁.eqEqEq4).zero13 (l := l) (by rwa [MeasureFinIsFiniteMeasureSuppIco.map_eq8])
  obtain ⟨Q', hQ'⟩ := NSEqEq.eq_unit4 R E₂.i.eqEqEq4
  set τ := σ.push (E₁.eqEqEq4.trans E₂)
  have field44 : τ.B.field44 c = ((σ.B.field44 c).fn266 E₁.eqEqEq4.i').fn266 E₂.i' := (NSEqEq.over_push σ _).field44 c
  have h8 : T.d.unit2 (Q.F (e p 0)) = (τ.B.field44 c).f 0 := by
    rw [h6 _ (ne_zero12 0), field44]
    simp only [MeasureFinIsFiniteMeasureSuppIco.map_field_eq_field]
    rfl
  have h9 : ∀ i, T.d.unit2 (Q'.F (e p i)) = (τ.B.field44 c).h i := fun i => by
    refine (congrArg _ (hQ' _)).trans ((E₂.comm _).trans ((congrArg _ (x3 _ (ne_zero12 i))).trans ?_))
    simp only [field44, MeasureFinIsFiniteMeasureSuppIco.map_field_eq_field, MeasureFinIsFiniteMeasureSuppIco.aux_field_eq_field]
    exact congrArg (fun x => E₂.i'.unit2 (E₁.i'.unit2 x)) (eq487 _ i)
  have h10 : ∀ G, σ.ExistsImpGeEq G → ∀ i ≤ 1, (G.fn266 E₁.eqEqEq4.i).PredDefEqv 0 (R.F (e p i)) := fun G hG i hi => by
    have h := x4 _ hG.aux44
    rw [Zero2.Def4, PredDefEqv, PredDefEqv, f, VecImpCovec.h, eq_unit6, eq_unit7, ← f, ← VecImpCovec.h, eq487, eq478] at h
    interval_cases i
    exacts [h.1.symm, h.2.symm]
  have opposite2 : RFiltration.Opposite (Q.F (e p 0)) (Q'.F (e p 0)) :=
    opposite12 T.d.toFintypeSubImp (x := Q.F _) (y := Q'.F _)
      ((congrArg₂ RFiltration.Opposite h8 (h9 0)).mpr (τ.B.field44 c).opposite2)
  have neImpImp : inner_ (Q.F (e p 0)) (Q'.F (e p 1)) = 0 := by
    refine le_antisymm ((inner__le_inner__unit3 T.d.toFintypeSubImp _ _).trans_eq ?_) ?_
    · exact (congrArg₂ inner_ h8 (h9 1)).trans (τ.B.field44 c).inner_ZeroCoordFnOneEq
    · rw [inner__eq_inner_, hQ']
      exact NSEqEq.zero_le_inner_3 Q.mean fun t => pos ((R.F (e p 1)).step t) fun v ψ fn94 hψ h =>
        NSEqEq.pred65 _ (NSEqEq.comp_unit_one_eq R) (h10 _ σ.existsImp21 1 le_rfl) fn94 hψ h t
  obtain ⟨P, hF, hH⟩ := eq_theoremCovec Q Q' opposite2 neImpImp
  have hh : ∀ i, P.h i = Q'.F (e p i) := fun i => by rw [VecImpCovec.h, hH _ (isFinCovec_coordFn i), theoremCovec_coordFn_eq]
  have compat : ∀ G, σ.ExistsImpGeEq G → ZeroAndZero (G.fn266 (E₁.eqEqEq4.trans E₂).i) P := fun G hG => by
    refine (zeroAnd10 (fun i => hF _) hh (x5 _ (hG.push E₁.eqEqEq4)) ?_).symm
    rw [Zero2.Def4, PredDefEqv, PredDefEqv, eq487, eq478, hQ', hQ']
    exact ⟨((pred82 _ _).2 (h10 G hG 0 zero_le_one)).symm, ((pred82 _ _).2 (h10 G hG 1 le_rfl)).symm⟩
  have struct3 : τ.Struct57 P c := ⟨compat _ σ.existsImp21, by rw [← h8, f, hF], by rw [← h9, hh]⟩
  refine ⟨T, E₁.eqEqEq4.trans E₂, P, struct3, NSEqEq.compatEq (τ.struct_smul_const l) struct3 ?_ ?_ (τ.B.compatEq_field_defFact T.tgt.one _), compat⟩
  · simpa only [VecImpCovec.one_ge_zero_smul] using struct3.compat.smul l 1
  · refine nrmStar3 T.src.one ?_
    simpa only [fn109, fieldEqGt, f, hF, fn233] using star
omit [IsAlgClosed K] in
private theorem ExistsImpGeEq.over {σ τ : Struct47 K p} {E : Ext σ.S τ.S} (o : NSEqEq.Over σ τ E) {G} (h : σ.ExistsImpGeEq G) :
    τ.ExistsImpGeEq (G.fn266 E.i) :=
  let ⟨γ, C, struct3, le⟩ := h
  ⟨γ, C, o.struct3 struct3, o.X ▸ smul_eq_smul37 E.i C σ.X ▸ le.fn266 E.i⟩
private theorem zeroAnd_of_exists_imp (l : ℕ → ℝ≥0) (hl : ∀ n, ZeroLtAndAbsEq p σ.B.m (l n)) :
    ∃ (s : ℕ → Struct47 K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S) (P : ∀ n, VecImpCovec (s (n + 1)).S.src.a),
      s 0 = σ ∧ ∀ n, NSEqEq.Over (s n) (s (n + 1)) (E n) ∧ (s (n + 1)).Struct57 (P n) (ImpGeZeroDivMeasurable.const (l n)).defFactPrime ∧
        CompatEqSection (l n • (s (n + 1)).X) (P n) ∧ ∀ G, (s n).ExistsImpGeEq G → ZeroAndZero (G.fn266 (E n).i) (P n) := by
  choose T E P hP using fun (n : ℕ) (τ : {τ : Struct47 K p // τ.B.m = σ.B.m}) => τ.1.zeroAnd_of_exists_struct (τ.2 ▸ hl n)
  let s : ℕ → {τ : Struct47 K p // τ.B.m = σ.B.m} :=
    Nat.rec ⟨σ, rfl⟩ fun n τ => ⟨τ.1.push (E n τ), (τ.1.B.map_eq8 τ.1.S.tgt.one _).trans τ.2⟩
  exact ⟨fun n => (s n).1, fun n => E n (s n), fun n => P n (s n), rfl, fun n => ⟨NSEqEq.over_push _ _, hP n (s n)⟩⟩
private theorem over_and_struct_const (l : ℕ → ℝ≥0) (hl : ∀ n, ZeroLtAndAbsEq p σ.B.m (l n)) :
    ∃ (Ω : Struct47 K p) (E : Ext σ.S Ω.S) (P : ℕ → VecImpCovec Ω.S.src.a), NSEqEq.Over σ Ω E ∧
      (∀ n, Ω.Struct57 (P n) (ImpGeZeroDivMeasurable.const (l n)).defFactPrime ∧ CompatEqSection (l n • Ω.X) (P n)) ∧ ∀ m n, ZeroAndZero (P m) (P n) := by
  obtain ⟨s, E, P, rfl, h⟩ := σ.zeroAnd_of_exists_imp l hl
  obtain ⟨Ω, L, lim, comm⟩ := NSEqEq.ext_over_and_vecImp s E fun n => (h n).1
  have x2 : ∀ m n, m + 1 ≤ n → ∃ G, (s n).ExistsImpGeEq G ∧ G.fn266 (L n).i = (P m).fn266 (L (m + 1)).i := fun m n hn => by
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨P m, ⟨_, p * l m, (h m).2.1,
        VecImpCovec.smul_eq_mul_smul p (l m) (s (m + 1)).X ▸ ((h m).2.2.1.le (s (m + 1)).S.src.one).2⟩, rfl⟩
    | succ n _ ih =>
      obtain ⟨G, hG, e⟩ := ih
      exact ⟨_, hG.over (h n).1, (comm n G).trans e⟩
  have memSupport : ∀ m n, m < n → ZeroAndZero ((P m).fn266 (L (m + 1)).i) ((P n).fn266 (L (n + 1)).i) := fun m n hn => by
    obtain ⟨G, hG, e⟩ := x2 m n hn
    rw [← e, ← comm]
    exact (zeroAnd_iff_zeroAnd2 _).2 ((h n).2.2.2 G hG)
  refine ⟨Ω, L 0, fun n => (P n).fn266 (L (n + 1)).i, lim 0, fun n => ⟨(lim _).struct3 (h n).2.1, ?_⟩, fun m n => ?_⟩
  · rw [(lim (n + 1)).X, ← smul_eq_smul37]
    exact (h n).2.2.1.aux462 (s (n + 1)).S.src.one (pred79 _ _) (pred79 _ _)
  · rcases lt_trichotomy m n with hn | rfl | hn
    exacts [memSupport m n hn, zeroAnd13 _, (memSupport n m hn).symm]
theorem nonempty_setGe2 : ∃ (T : Struct62 K (GLfin p)) (E : Ext σ.S T), Nonempty (SetGeZero (σ.X.fn266 E.i)) := by
  have := σ.B.fin
  obtain ⟨l, dense, hl⟩ := NSEqEq.ge_zero_denseRange_and (p := p) σ.B.m
  obtain ⟨Ω, E, P, lim, h, compat⟩ := σ.over_and_struct_const l hl
  have idx : ∀ t ∈ Set.range l, l (Function.invFun l t) = t := fun t ht => Function.invFun_eq ht
  refine ⟨Ω.S, E, lim.X ▸ ⟨⟨Set.range l, dense, fun t => P (Function.invFun l t), fun t ht => ?_,
    fun t _ => (h _).1.compat, fun _ _ _ _ => compat _ _, fun t ht t' ht' h₀ h₁ h₂ => ?_⟩⟩⟩
  · simpa only [idx t ht] using (h (Function.invFun l t)).2
  ·
    refine (NSEqEq.compatEq (h _).1 (h _).1 (compat _ _) (h _).2.field124 ?_).le Ω.S.src.one
    rw [idx t ht, idx t' ht']
    exact Ω.B.compatEq_field_const_defFact Ω.S.tgt.one h₀ h₁ h₂
end Struct47

end CoreLib.ModP
