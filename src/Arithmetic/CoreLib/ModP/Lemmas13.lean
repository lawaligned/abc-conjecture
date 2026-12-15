module

public import Arithmetic.CoreLib.ModP.OppositeAndZeroOne
import Arithmetic.CoreLib.ModP.UnitTheoremGSuccSuccEqGt
import Arithmetic.CoreLib.ModP.InnerLeInnerUnit
import Arithmetic.CoreLib.ModP.InnerUnitEqInner

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSStruct10
open MetricCone Convexity
open ProjLine
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N}
open VecImpCovec NSInvEqAnd NSAnd3
variable {ι : Type} (𝒢 : ι → VecImpCovec a) {X : VecImpCovec a}

structure Struct45 {η ε : ℝ} (Φ : Imp2 X η) (Φ' : Imp2 X ε) (D : FinSystem.FintypeSubImp M M) : Prop where
  H₀ : Φ'.H₀ = D.unit2 Φ.H₀
  fix : ∀ x, (∀ i, (𝒢 i).PredDefEqv 0 x) → D.unit2 x = x
  predPred : ∀ δ, Φ.Pred δ → Φ'.Pred δ
variable {𝒢}
namespace Struct45
variable {η η' ε : ℝ} {Φ : Imp2 X η} {Φ₁ : Imp2 X η'} {Φ' : Imp2 X ε} {D D' : FinSystem.FintypeSubImp M M}
theorem aux37 (Φ : Imp2 X η) : Struct45 𝒢 Φ Φ (HomTov747052DimOf.aux37 a).eq54.toFintypeSubImp := ⟨rfl, fun _ _ => rfl, fun _ h => h⟩
theorem trans (h : Struct45 𝒢 Φ Φ₁ D) (h' : Struct45 𝒢 Φ₁ Φ' D') : Struct45 𝒢 Φ Φ' (D'.comp D) where
  H₀ := by rw [h'.H₀, h.H₀, FinSystem.FintypeSubImp.comp_unit_eq_unit]
  fix x hx := by rw [FinSystem.FintypeSubImp.comp_unit_eq_unit, h.fix x hx, h'.fix x hx]
  predPred δ hδ := h'.predPred δ (h.predPred δ hδ)
variable (h : Struct45 𝒢 Φ Φ' D)
include h
theorem inner__inner__le {x : M.F} (hx : ∀ i, (𝒢 i).PredDefEqv 0 x) (y : M.F) : inner_ y x ≤ inner_ (D.unit2 y) x := by
  simpa only [h.fix x hx] using inner__le_inner__unit3 D y x
theorem mul_sub_mul {x x' : M.F} (hx : ∀ i, (𝒢 i).PredDefEqv 0 x ∧ (𝒢 i).PredDefEqv 0 x') :
    sub5 x x' Φ'.H₀ ≤ sub5 x x' Φ.H₀ := by
  rw [sub5, sub5, h.H₀]
  linarith [h.inner__inner__le (fun i => (hx i).1) Φ.H₀, h.inner__inner__le (fun i => (hx i).2) Φ.H₀]
theorem sig (hc : ∀ i, ZeroAndZero X (𝒢 i)) (hV : sub5 X.V X.V' Φ.H₀ ≤ 0) : Φ'.sig = D.unit2 Φ.sig := by
  have V := h.fix X.V fun i => (predDef_zero_and_predDef_zero (hc i)).1
  have V' := h.fix X.V' fun i => (predDef_zero_and_predDef_zero (hc i)).2
  have aux25 := pred_unit_and_inner_ D (by rw [V, V']; exact X.opposite7) (X.opposite7.pred18 (neg_nonpos.1 hV))
  rw [Imp2.sig, Imp2.sig, unit_eq_unit14 D (by rw [unit_smul_eq_smul3, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, aux25.2.2]), unit_smul_eq_smul3, V',
    h.H₀]
end Struct45

variable [IsAlgClosed K] (hM : M.totalOf = 1) (hc : ∀ i, ZeroAndZero X (𝒢 i))
include hM hc
theorem struct_and_sub_zero (i : ι) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ η > 0, ∀ Φ : Imp2 X η,
    ∃ (Φ' : Imp2 X ε) (D : FinSystem.FintypeSubImp M M), Struct45 𝒢 Φ Φ' D ∧ sub5 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  obtain ⟨η, hη, cut⟩ := Imp2.aux448 hM X hε
  obtain ⟨κ, small, hκ⟩ := ((le101 (E := fun κ => 2 * κ * (nrm X.fieldEqGt + ε)) (by fun_prop) (by simp)
    hδ).and self_mem_nhdsWithin).exists
  have hκ : 0 < κ := hκ
  have fn130 : Tendsto (fun j : ℕ => 2 / (p : ℝ) ^ j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j, hj⟩ := (fn130.eventually (eventually_le_nhds (half_pos hκ))).exists
  obtain ⟨ϱ, x2⟩ := ((RFiltration.tendsto_eq_gt_dist_aux_atTop_zero ((𝒢 i).f 0)).eventually (eventually_le_nhds (half_pos hκ))).exists
  have ofCoords := zero_mulPow_opposite_dist hM (𝒢 i) j (θ := 0) ⟨le_rfl, zero_lt_one⟩ ϱ
  set c := mulPowDefOppositePairSub p (𝒢 i).opposite2 j 0 ϱ
  refine ⟨η, hη, fun Φ => ?_⟩
  obtain ⟨Φ', hH, predPred⟩ := cut Φ c ofCoords.inv fun n _ =>
    ⟨ofCoords.pred5 _ (predDef_zero_and_predDef (hc i) n).1, ofCoords.pred5 _ (predDef_zero_and_predDef (hc i) n).2⟩
  refine ⟨Φ', c.eq54, ⟨hH _, fun x hx => unit_eq6 c (ofCoords.pred5 x (hx i)), predPred⟩, ?_⟩
  have aux25 : RFiltration.Pred64 c.z c.z' Φ'.H₀ := by
    rw [Imp2.H₀, hH]
    exact fun _ => c.pred_unit4 _
  refine (ofCoords.mul_sub_mul aux25).trans (le_trans ?_ small)
  gcongr
  · exact zero_le_nrm _
  · linarith
  · exact nrm_le_nrm_fieldEq Φ'
theorem aux399 (h : ∀ i k, ZeroAndZero (𝒢 i) (𝒢 k)) {δ : ℝ} (hδ : 0 < δ) (s : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ Φ : Imp2 X η, ∃ (Φ' : Imp2 X ε) (D : FinSystem.FintypeSubImp M M), Struct45 𝒢 Φ Φ' D ∧
      ∀ i ∈ s, sub5 ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  induction s using Finset.cons_induction generalizing ε with
  | empty => exact ⟨ε, hε, fun Φ => ⟨Φ, _, .aux37 Φ, by simp⟩⟩
  | cons i s _ ih =>
    obtain ⟨η₁, hη₁, last⟩ := struct_and_sub_zero hM hc i hε hδ
    obtain ⟨η, hη, first⟩ := ih hη₁
    refine ⟨η, hη, fun Φ => ?_⟩
    obtain ⟨Φ₁, D, cut, small⟩ := first Φ
    obtain ⟨Φ', D', h6, nrmSmulLe⟩ := last Φ₁
    refine ⟨Φ', _, cut.trans h6, (Finset.forall_mem_cons _ _).2 ⟨nrmSmulLe, fun k hk => ?_⟩⟩
    exact (h6.mul_sub_mul fun m => predDef_zero_and_predDef (h k m) 0).trans (small k hk)

end CoreLib.ModP.NSStruct10
