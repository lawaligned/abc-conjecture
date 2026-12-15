module

public import Arithmetic.CoreLib.ModP.AndInnerField
public import Arithmetic.CoreLib.ModP.PredLmapDomainSuccSuccAndOfPredDefZero
public import Arithmetic.CoreLib.ModP.InnerIndicFieldEq
import Arithmetic.CoreLib.ModP.InnerZeroEqInner
import Arithmetic.CoreLib.ModP.SuccSuccFieldZeroEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSAndInner
open MetricCone Convexity VecImpCovec NSAnd3

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FinSystem.{0} K} {a : SysAction (GLfin p) M} {b : SysAction (GLfin p) N} {d : FintypeSubApp a b} {X Y : VecImpCovec a}
  {X' : VecImpCovec b} (Φ : Imp2 Y 0) {B : MeasureFinIsFiniteMeasureSuppIco X'} {γ : ImpGeZeroDivMeasurable (p := p)}

theorem unit_zero_eq_unit {Y' : VecImpCovec b} (hY : d.Pred10 Y Y') :
    d.unit2 Φ.zero5 = d.unit2 Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.h 0 := by
  have h := pred_unit_and_inner_ d.toFintypeSubImp hY.pred5 (Imp2.Def4.pred_lmapDomain_succSucc_and_of_predDef_zero Φ Φ.aux25).1
  rw [hY.2, Imp2.zero5, FintypeSubApp.unit2, FintypeSubApp.unit2, FintypeSubApp.unit2, unit_eq_unit14, unit_smul_eq_smul3]
  rw [unit_smul_eq_smul3, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, h.2.2]
theorem unit_sig_eq_unit {Y' : VecImpCovec b} (hY : d.Pred10 Y Y') :
    d.unit2 Φ.sig = d.unit2 Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.V' := by
  obtain ⟨h₁, h₂⟩ := unit_eq_and_unit hY
  have opposite2 : RFiltration.Opposite (d.unit2 Y.V) (d.unit2 Y.V') := h₁.symm ▸ h₂.symm ▸ Y'.opposite7
  have h := pred_unit_and_inner_ d.toFintypeSubImp opposite2 Φ.pred94.1
  rw [← h₂, Imp2.sig, FintypeSubApp.unit2, FintypeSubApp.unit2, FintypeSubApp.unit2, unit_eq_unit14, unit_smul_eq_smul3]
  rw [unit_smul_eq_smul3, inner__smul_eq_mul_inner_2, inner__smul_eq_mul_inner_2, h.2.2]

variable [IsAlgClosed K] (hM : M.totalOf = 1) (hN : N.totalOf = 1)
include hN in
theorem andInner_add_one_unit (hX : d.Pred10 X X') (hK : Φ.Def4 X 0) (B : MeasureFinIsFiniteMeasureSuppIco X') (i : ℕ) :
    AndInner_ B (i + 1) (d.unit2 Φ.b) := fun δ => by
  have field35 := fun t => (B.eq52 hN succSucc_injectiveTheorem).pred5 hN ((d.unit2 Φ.b).step t) (fun v φ hφ fn94 => by
    have opposite2 := opposite_lmapDomain_succSucc X' hφ fn94
    change RFiltration.Pred37 (X'.F (lmapDomainDefCovec succSucc_injectiveTheorem v)) (X'.H (fn174 succSucc_injectiveTheorem φ)) _
    rw [hX.F (lmapDomain_ne_zero succSucc_injectiveTheorem (ne_zero19 fn94)), hX.H (hφ.fn174 succSucc_injectiveTheorem)] at opposite2 ⊢
    exact (pred_unit_and_inner_ d.toFintypeSubImp opposite2 ((hK.pred_lmapDomain_succSucc_and_of_predDef_zero Φ).2 v φ hφ fn94).1).1 t) δ (e p i) (coordFn p i)
    (isFinCovec_coordFn i) (by simp)
  simp only [B.field_eq_field2, eq436, eq459, succSucc_eq_add_one] at field35
  exact ⟨fun t => by rw [RFiltration.Pred37, (field35 t).1, (field35 t).2, add_zero],
    NSMemIcoOne.inner__eq_zero2 (fun t => (field35 t).1) (average_eq_zero_eq _ (ne_zero12 _))⟩

include hM in
theorem nrm_zero_pow_eq {P : N.F} (h0 : inner_ (d.unit2 Φ.b) P = 0) (h₁ : nrm P ^ 2 ≤ inner_ (d.unit2 Φ.H₀) P)
    (h₂ : nrm P ^ 2 = (p + 1) ^ 2 * nrm (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    nrm Φ.zero5 ^ 2 = Y.S ^ 2 / 2 ∧ d.unit2 Φ.H₀ = d.unit2 Φ.b ⊞₂ P ∧ inner_ (d.unit2 Φ.H₀) (d.unit2 Φ.b) = inner_ Φ.H₀ Φ.b := by
  have hH : nrm (d.unit2 Φ.H₀) ^ 2 = (p + 1) ^ 2 * nrm (Y.f 0) ^ 2 / 2 + Y.S ^ 2 := by
    rw [FintypeSubApp.unit2, nrm_unit_eq_nrm3, Φ.nrm_pow_eq2, eq_add_one_pow hM]
  have hw : nrm (d.unit2 Φ.b ⊞₂ P) ^ 2 = nrm Φ.b ^ 2 + nrm P ^ 2 := by
    rw [nrm_pow_eq_nrm_pow_add_nrm, h0, FintypeSubApp.unit2, nrm_unit_eq_nrm3, mul_zero, add_zero]
  have hb : inner_ Φ.H₀ Φ.b = nrm Φ.b ^ 2 := inner__eq_nrm_pow3 Φ (ne_zero12 0)
  have h₃ : inner_ Φ.H₀ Φ.b ≤ inner_ (d.unit2 Φ.H₀) (d.unit2 Φ.b) := inner__le_inner__unit3 _ _ _
  have h₄ := inner__add_inner__inner_ (d.unit2 Φ.H₀) (d.unit2 Φ.b) P
  have h₅ := Φ.nrm_pow_eq_add
  have h₆ := Φ.pow_div_le_nrm hM
  have eq : d.unit2 Φ.H₀ = d.unit2 Φ.b ⊞₂ P := eq201 (by linarith) (by linarith)
  rw [← eq] at hw
  rw [← eq, inner__eq_nrm_pow2] at h₄
  exact ⟨by linarith, eq, by linarith⟩

omit [IsAlgClosed K] in
theorem elimEqGtInlElim {u : N.F} (h₁ : AndInner_ B 1 u) :
    u ⊞₂ (B.field44 γ.defFactPrime).f 1 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.field44 γ).V' =
      u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.field44 γ).h 0 ⊞₂ B.fn162 γ.defEqSmulAdd γ.smulAddOne 1 := by
  set t := ((p : ℝ≥0) + 1) / 2
  have hl := (andInner_field B γ zero_ne_one).smul t
  have o := (opposite9 (B.field44 γ) 1).symm
  have x2 := opposite9 (B.field44 γ.defFactPrime) 1
  have x3 := o.pred_smul7 (predDef4 (B.zeroAnd11 γ.defFactPrime γ) 1 1).symm t
  have pred5 : ∀ {v}, AndInner_ B 1 v → _ := fun h => o.pred_smul7 (h γ).1.symm t
  rw [← defFact_one_one, V', smul_eq_smul, ← (o.smul t).eq463 ((o.smul t).pred83 (pred5 h₁) x3) (pred5 hl),
    ← (o.smul t).eq463 (pred5 (h₁.box hl)) x3, eq70 _ (t • (B.field44 γ).h 0),
    ← x2.eq463 (hl _).1 (h₁ _).1, eq70 (t • (B.field44 γ).h 0)]

include hM hN in
theorem aux439 (hX : d.Pred10 X X') (hK : Φ.Def4 X 0) (hγ : d.Pred10 Y (B.field44 γ))
    (h₁ : nrm ((B.field44 γ.defFactPrime).f 1) ^ 2 ≤ inner_ (d.unit2 Φ.H₀) ((B.field44 γ.defFactPrime).f 1))
    (h₂ : nrm ((B.field44 γ.defFactPrime).f 1) ^ 2 = (p + 1) ^ 2 * nrm (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    nrm Φ.zero5 ^ 2 = Y.S ^ 2 / 2 ∧ d.unit2 Φ.H₀ = d.unit2 Φ.b ⊞₂ (B.field44 γ.defFactPrime).f 1 ∧
      inner_ (d.unit2 Φ.H₀) (d.unit2 Φ.b) = inner_ Φ.H₀ Φ.b ∧ d.unit2 Φ.sig = d.unit2 Φ.zero5 ⊞₂ B.fn162 γ.defEqSmulAdd γ.smulAddOne 1 ∧
      ∀ δ i, 1 ≤ i → (B.field44 δ).PredDefEqv i (d.unit2 Φ.zero5) ∧ inner_ (d.unit2 Φ.zero5) ((B.field44 δ).f i) = 0 := by
  have hb := andInner_add_one_unit Φ hN hX hK B
  obtain ⟨e₁, e₂, e₃⟩ := nrm_zero_pow_eq Φ hM (hb 0 γ.defFactPrime).2 h₁ h₂
  have e₄ := unit_zero_eq_unit Φ hγ
  refine ⟨e₁, e₂, e₃, by rw [unit_sig_eq_unit Φ hγ, e₂, e₄, elimEqGtInlElim (hb 0)], fun δ i hi => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact e₄ ▸ (hb i).box ((andInner_field B γ (Nat.succ_ne_zero i).symm).smul _) δ

end CoreLib.ModP.NSAndInner
