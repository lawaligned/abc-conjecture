module

public import Arithmetic.CoreLib.GlobalSystem.DegreeFn
import Arithmetic.CoreLib.FinSystem.StructSInf
import Arithmetic.CoreLib.GlobalSystem.TopUnitTop
import Arithmetic.CoreLib.RFiltration.TendstoEqGtDistAuxAtTopZero

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib
open MetricCone Convexity
namespace GlobalSystem
variable {A : GlobalSystem} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem top_mem2 (A : GlobalSystem) : (⊤ : A.M.Sub Unit) ∈ A.fn143 := A.toFieldSystem.top_mem2
theorem bot_mem2 (A : GlobalSystem) : (⊥ : A.M.Sub Unit) ∈ A.fn143 := A.toFieldSystem.bot_mem2
theorem struct56 {U : A.M.Sub Unit} (h : U ∈ A.fn143) : A.Struct70 U := LatticeSystem.Struct70.gen h
theorem struct_bot_sub2 : A.Struct70 (⊥ : A.M.Sub ι) := LatticeSystem.Struct70.bot ι
theorem struct_top_sub : A.Struct70 (⊤ : A.M.Sub ι) := LatticeSystem.Struct70.top ι
theorem struct43 {S S' : A.M.Sub ι} (h : A.Struct70 S) (h' : A.Struct70 S') : A.Struct70 (S ⊓ S') := LatticeSystem.Struct70.inf h h'
theorem struct42 {S S' : A.M.Sub ι} (h : A.Struct70 S) (h' : A.Struct70 S') : A.Struct70 (S ⊔ S') := LatticeSystem.Struct70.sup h h'
theorem struct_map_sub (t : Matrix κ ι ℚ) {S : A.M.Sub ι} (h : A.Struct70 S) : A.Struct70 (S.map t : A.M.Sub κ) := LatticeSystem.Struct70.map t h
theorem struct_pullback_sub (t : Matrix κ ι ℚ) {S : A.M.Sub κ} (h : A.Struct70 S) : A.Struct70 (S.pullback t : A.M.Sub ι) :=
  LatticeSystem.Struct70.comap t h
theorem struct_botEq (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Struct70 S) : A.Struct70 (botEq t S) :=
  struct43 h (struct_pullback_sub _ struct_bot_sub2)
theorem struct_aux2 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.Struct70 S) (h' : A.Struct70 S') : A.Struct70 (aux51 S S') :=
  LatticeSystem.Struct70.oplus h h'
theorem struct_piProd_sub {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.Struct70 (S j)) :
    A.Struct70 (LatticeSystem.Sub.piProd S : A.M.Sub (ι × J)) := LatticeSystem.Struct70.piProd h
theorem struct_iInf {J : Type} [Finite J] {S : J → A.M.Sub ι} (h : ∀ j, A.Struct70 (S j)) : A.Struct70 (⨅ j, S j) :=
  FinSystem.struct_sInf (Set.finite_range _) (Set.forall_mem_range.2 h)
theorem struct_boxProd2 {U : ι → A.M.Sub Unit} (h : ∀ j, A.Struct70 (U j)) : A.Struct70 (ProjLine.boxProd U) :=
  struct_iInf fun j => struct_pullback_sub _ (h j)
theorem struct_app (g : RenamingGroup CoordIdx) {S : A.M.Sub ι} (h : A.Struct70 S) : A.Struct70 ((A.act.hom g).app ι S) := h.actOn g

theorem aux288 {P : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop}
    (step : ∀ U ∈ A.fn143, P Unit U)
    (hsum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.Struct70 S → A.Struct70 S' →
      P ι S → P κ S' → P (ι ⊕ κ) (aux51 S S'))
    (h6 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.Struct70 S → P ι S → P κ (aux21 e S))
    (h8 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.Struct70 S →
      Function.Injective g.mulVec → P ι S → P κ (aux23 g S))
    (h9 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.Struct70 S → P (ι ⊕ κ) S →
      P κ (flat S) ∧ P ι (aux50 S))
    {S : A.M.Sub ι} (h : A.Struct70 S) : P ι S := by
  have closed : TopUnitTop fun ι _ (S : A.M.Sub ι) => A.Struct70 S ∧ P ι S :=
    { top := ⟨struct_top_sub, step ⊤ A.top_mem2⟩
      sum := fun h h' => ⟨struct_aux2 h.1 h'.1, hsum _ _ h.1 h'.1 h.2 h'.2⟩
      perm := fun e _ h => ⟨struct_map_sub _ h.1, h6 e _ h.1 h.2⟩
      aux23 := fun g _ hg h => ⟨struct_map_sub _ h.1, h8 g _ h.1 hg h.2⟩
      flat := fun h => ⟨struct_pullback_sub _ h.1, (h9 _ h.1 h.2).1⟩
      aux50 := fun h => ⟨struct_map_sub _ h.1, (h9 _ h.1 h.2).2⟩ }
  exact (closed.aux216 (fun U hU => ⟨struct56 hU, step U hU⟩) h).2

variable {y z : A.M.F}
theorem RangeStepFinite.rangeStep {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.Struct70 S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.RangeStepFinite y := by
  refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
  rcases h a with e | e | e
  exacts [e ▸ struct_top_sub, e ▸ struct_bot_sub2, hs _ e]
theorem RangeStepFinite.aux119 (hz : A.RangeStepFinite z) (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.RangeStepFinite y :=
  RangeStepFinite.rangeStep hz.1 (Set.forall_mem_range.2 hz.2) h
theorem RangeStepFinite.trivObj : A.RangeStepFinite 0 :=
  RangeStepFinite.rangeStep Set.finite_empty (by simp) fun a => by rw [RFiltration.zero_rFiltration_step_zero]; split_ifs <;> simp
theorem RangeStepFinite.indic {S : A.M.Sub Unit} (h : A.Struct70 S) : A.RangeStepFinite (RFiltration.indic S) :=
  RangeStepFinite.rangeStep (Set.finite_singleton S) (by simpa using h) fun a => by rw [RFiltration.indic_step_eq_le]; split_ifs <;> simp
theorem RangeStepFinite.smul (h : A.RangeStepFinite y) (ξ : ℝ≥0) : A.RangeStepFinite (ξ • y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.zero_smul']; exact RangeStepFinite.trivObj
  · exact h.aux119 fun a => .inr (.inr ⟨_, (RFiltration.smul_step_step hξ y a).symm⟩)
theorem RangeStepFinite.aux30 (h : A.RangeStepFinite y) (c : ℝ) : A.RangeStepFinite (y.aux30 c) :=
  h.aux119 fun _ => .inr (.inr ⟨_, rfl⟩)
theorem RangeStepFinite.aux11 (h : A.RangeStepFinite y) (a : ℝ≥0) : A.RangeStepFinite (y.aux11 a) :=
  h.aux119 fun b => by rw [RFiltration.aux_step_eq_le]; split_ifs <;> simp
theorem RangeStepFinite.aux26 (h : A.RangeStepFinite y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.RangeStepFinite (y.aux26 δ θ hδ) :=
  h.aux119 fun _ => .inr (.inr ⟨_, rfl⟩)
theorem RangeStepFinite.eqEq9 (h : A.RangeStepFinite y) (g : RenamingGroup CoordIdx) : A.RangeStepFinite (A.toFieldSystem.eqEq9 g y) :=
  ⟨(h.1.image ((A.act.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => struct_app g (h.2 a)⟩
theorem RangeStepFinite.box (h : A.RangeStepFinite y) (h' : A.RangeStepFinite z) : A.RangeStepFinite (y ⊞₂ z) :=
  ⟨RFiltration.range_step_finite h.1 h'.1, RFiltration.step_mem (𝒟 := {S | A.Struct70 S}) (fun _ => FinSystem.struct_sSup)
    (fun _ => FinSystem.struct_sInf) h.1 h'.1 h.2 h'.2⟩
theorem struct_absExists_isTame {S : A.M.Sub ι} (h : A.Struct70 S) :
    ∀ᶠ I : Finset CoordIdx in atTop, LatticeSystem.Struct70 (absExistsAnd VarPath.IsTame A.F I) ι S := by
  induction h with
  | gen h =>
    obtain ⟨x, a, ⟨I, hx⟩, rfl⟩ := h
    filter_upwards [eventually_ge_atTop I] with I' hI' using .gen ⟨x, a, ⟨I, hx⟩, hx.tame2 hI', rfl⟩
  | bot ι => exact .of_forall fun _ => .bot ι
  | inf _ _ h h' => filter_upwards [h, h'] with I h h' using h.inf h'
  | sup _ _ h h' => filter_upwards [h, h'] with I h h' using h.sup h'
  | map t _ h => filter_upwards [h] with I h using h.map t
  | comap t _ h => filter_upwards [h] with I h using h.comap t
theorem RangeStepFinite.aux258 (h : A.RangeStepFinite y) :
    ∃ I : Finset CoordIdx, ∀ I' ⊇ I, ∀ a, LatticeSystem.Struct70 (absExistsAnd VarPath.IsTame A.F I') Unit (y.step a) := by
  have all : ∀ᶠ I : Finset CoordIdx in atTop, ∀ S ∈ Set.range y.step, LatticeSystem.Struct70 (absExistsAnd VarPath.IsTame A.F I) Unit S :=
    (eventually_all_finite h.1).2 (Set.forall_mem_range.2 fun a => struct_absExists_isTame (h.2 a))
  obtain ⟨I, hI⟩ := eventually_atTop.1 all
  exact ⟨I, fun I' hI' a => hI I' hI' _ ⟨a, rfl⟩⟩

variable (P : Nat.Primes)
theorem pushforwardEq_step_eq_red (y : A.M.F) (a : ℝ) : (A.pushforwardEqRes P y).step a = A.red P (y.step a) := rfl
theorem pushforwardEq_smul_eq_smul (ξ : ℝ≥0) (y : A.M.F) : A.pushforwardEqRes P (ξ • y) = ξ • A.pushforwardEqRes P y := RFiltration.pushforward_smul_eq_smul _ _ _ ξ y
theorem pushforwardEq_aux_eq_pushforwardEq (y : A.M.F) (c : ℝ) : A.pushforwardEqRes P (y.aux30 c) = (A.pushforwardEqRes P y).aux30 c := rfl
theorem pushforwardEq_aux_eq_pushforwardEq2 (y : A.M.F) (a : ℝ≥0) : A.pushforwardEqRes P (y.aux11 a) = (A.pushforwardEqRes P y).aux11 a :=
  RFiltration.pushforward_aux_eq_aux _ _ _ a y
theorem pushforwardEq_aux_eq_pushforwardEq_aux (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.pushforwardEqRes P (y.aux26 δ θ hδ) = (A.pushforwardEqRes P y).aux26 δ θ hδ := rfl
theorem pushforwardEq_eqEq_eq_res (g : RenamingGroup CoordIdx) (y : A.M.F) : A.pushforwardEqRes P (A.toFieldSystem.eqEq9 g y) = (A.res P).eqEq9 g (A.pushforwardEqRes P y) :=
  RFiltration.ext (funext fun a => A.fintypeSub P g Unit (y.step a))
theorem pushforwardEq_eq_res2 {x : VarPath CoordIdx} (h : x.IsTame) : A.pushforwardEqRes P (A.F x) = (A.res P).F x :=
  RFiltration.ext (funext fun a => A.varPathCoordIdxIsTameImpRed P x a h)
theorem pushforwardEq_indic_eq_indic (S : A.M.Sub Unit) : A.pushforwardEqRes P (RFiltration.indic S) = RFiltration.indic (A.red P S) := RFiltration.pushforward_indic_eq_indic _ _ _ S
theorem pushforwardEq_lawOn_eq_lawOn (y : A.M.F) : (A.pushforwardEqRes P y).lawOn = y.lawOn := RFiltration.pushforward_lawOn_eq_lawOn _ _ _ y
theorem pushforwardEq_average_eq_average (y : A.M.F) : (A.pushforwardEqRes P y).average = y.average := RFiltration.pushforward_average_eq_average _ _ _ y
theorem nrm_pushforwardEq_eq_nrm (y : A.M.F) : nrm (A.pushforwardEqRes P y) = nrm y := (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ y y).2
theorem pushforwardEq : LipschitzWith 1 (A.pushforwardEqRes P) := RFiltration.lipschitzWith_one_pushforward _ (A.fintypeSubDimOfEq P) (A.red_top_sub_unit P)
theorem inner__le_inner__pushforwardEq (y z : A.M.F) : inner_ y z ≤ inner_ (A.pushforwardEqRes P y) (A.pushforwardEqRes P z) := (RFiltration.inner__le_inner__pushforward_and_nrm _ _ _ y z).1
theorem integralIn_pushforwardEq {y : A.M.F} {R : ℕ} (h : ProjLine.IntegralIn y R) : ProjLine.IntegralIn (A.pushforwardEqRes P y) R :=
  ⟨fun a => congrArg (A.red P) (h.1 a), (congrArg (A.red P) h.2.1).trans (A.red_top_sub_unit P),
    (congrArg (A.red P) h.2.2).trans (RFiltration.bot_eq_bot4 _ (A.fintypeSubDimOfEq P))⟩

end GlobalSystem
end CoreLib
