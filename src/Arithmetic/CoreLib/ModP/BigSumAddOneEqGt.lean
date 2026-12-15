module

public import Arithmetic.CoreLib.ModP.IsUniformFinEqGtPDigitCompOneImports
import Arithmetic.CoreLib.ModP.EqMulSubCardAbsNe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {D : ImpGeZeroImpOmega W} {η l : ℝ} {G : OmegaImpZMod W j}

namespace FinSystemVecNe
variable [W.IsDense] {O : FinSystemVecNe D η l G} (h : Struct39 p η l) (hG : And3 D η l j G)
variable {ϱ arg38 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : OmegaImpZMod W (j + 1)}
include h hG
theorem Lift.atTop_single_zero_add (hq : O.Lift ϱ γ q) (g : fn85 p j) (s) :
    AtTopAndInner_ G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ))
      (fn225 q (fun E => ϱ • G.up (j + 1) E) (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1)) s) ∧
    O.eq53 (fn225 q (fun E => ϱ • G.up (j + 1) E) (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1)) s) =
      O.Z.F γ (absInftyEq3 p (mapRangePDigitZero (absEqGt g 0)) (mapRangePDigitZero (absEqGt g 1)) s) ⊞₂ ϱ • (O.G' (absEqGt g 0) ⊞₂ O.G' (absEqGt g 1)) := by
  obtain ⟨mem, eq53⟩ := NSLineZeroEq.atTop_singleZero_eq_gt h hG hq g s
  exact ⟨mem, eq53⟩
theorem Lift.eqGt_eq_gt2 (hq : O.Lift ϱ γ q) (g : fn85 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    O.eq53 (eqGtEq5 p C (fn225 q (fun E => ϱ • G.up (j + 1) E) (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1))) s) =
      ((C.card : ℝ≥0) * ϱ) • (O.G' (absEqGt g 0) ⊞₂ O.G' (absEqGt g 1)) ⊞₂
        eqGtEq5 p C (fun v => O.Z.F γ (absInftyEq3 p (mapRangePDigitZero (absEqGt g 0)) (mapRangePDigitZero (absEqGt g 1)) v)) s :=
  (NSLineZeroEq.eqGt_eq_gt_smul_add_one_mem h hG hq g C s).2.trans (eq70 _ _)
variable {E₁ E₂ : Omega → ZMod (p ^ (j + 1))} (hE : IsUniform (paired E₁ E₂)) (C : Finset (OnePoint (ZMod p)))
include hE
theorem Lift.eqGt_eq_gt_eq_gt_smul_add (hq : O.Lift ϱ γ q) {Δ : Type} {Z : Omega → Δ} (eqGt5 : Indep (paired E₁ E₂) Z)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ C, DependsOnRV Z (y v)) (s) :
    eqGtEq5 p C (fun v => fn225 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v ⊞₂ y v) s =
      eqGtEq5 p C (fn225 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ eqGtEq5 p C y s := by
  obtain ⟨σ, e₁, e₂, I, hI, off⟩ := NSLineZeroEq.permute_eq_linForm_absEq hE eqGt5
  have move := NSLineZeroEq.smul_eq_permute hq.eqvIsEqvIsEqvIs.eqv (NSLineZeroEq.lift_zero_eq_gt_smul_add_one O h hG ϱ).eqvIsEqvIsEqvIs.eqv hE σ
  refine MulAction.injective σ ?_
  simp only [smulEqSmul, smul_eqGt_eq_eqGt_eq_gt_smul, move, e₁, e₂]
  exact NSLineZeroEq.split h hG hq C (fun v fn94 => ⟨I, ((hy v fn94).smul σ).supportedIn5 hI, off⟩) s
theorem Lift.bigSum_add_one_eqGt (hq : O.Lift ϱ γ q) (h3 : 3 ≤ C.card) {s} (hs : s ∉ C) :
    Eq7 (bigSumUnivEq W (j + 1) ![E₁, E₂]) (eqGtEq5 p C (fn225 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s)
      (((C.card : ℝ≥0) * ϱ) • addOneAdd D η l j E₁ E₂ ⊞₂ eqGtEqGtMulOne D η l j γ C E₁ E₂ s) ∧
    ∀ t : ℝ≥0, InPolar (eqGtEq5 p C (fn225 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ t • bigSumUnivEq W (j + 1) ![E₁, E₂]) := by
  obtain ⟨σ, e₁, e₂⟩ := NSLineZeroEq.permute_eq5 hE
  have hy := NSLineZeroEq.lift_zero_eq_gt_smul_add_one O h hG ϱ
  refine (nrm_eqGt_pow_le_mul_card_mul h hq.field44 hq.eqvIsEqvIsEqvIs.eqv hy.eqvIsEqvIsEqvIs.eqv hq.imp2 hy.imp2 hE C s).2 (le_of_eq ?_) h3 hs
  rw [← NSLineZeroEq.nrm_smul_eq_nrm2 σ, smul_eqGt_eq_eqGt_eq_gt_smul]
  simp only [NSLineZeroEq.smul_eq_permute hq.eqvIsEqvIsEqvIs.eqv hy.eqvIsEqvIsEqvIs.eqv hE σ, e₁, e₂]
  rw [NSLineZeroEq.nrm_eq3 h hG hq, (nrm_eqGt_eq_gt_of_exists C).choose_spec.2.2 _ O.Z _ _ (NSLineZeroEq.absEq_absEq 1) γ hq.field44, O.lawOn h hG]
theorem Lift.omegaImp_add_one {G' : OmegaImpZMod W (j + 1)} (hG' : O.Lift 1 (windowInd η l) G') {α : ℝ≥0} (hα : α ≤ 1)
    (hk : 2 * Real.exp (logRatio η) ≤ C.card * α) (s) :
    let addOne2 : ℝ≥0 → OmegaImpZMod W (j + 1) := fun α E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • fn225 (addOne2 α) (G.up (j + 1)) E₁ E₂ v
    nrm (eqGtEq5 p C x s) ^ 2 = C.card ^ 2 * nrm (x s) ^ 2 - 2 * C.card * α * lo η l * (upperEnd η l - lo η l) +
      (upperEnd η l ^ 2 - lo η l ^ 2) ∧
    dist (eqGtEq5 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = upperEnd η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • eqGtEq5 p C x s) (fn225 (addOne2 (α - (C.card : ℝ≥0)⁻¹)) (addOne2 (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * logRatio η) / C.card := by
  intro addOne2 c x
  obtain ⟨σ, e₁, e₂⟩ := NSLineZeroEq.permute_eq5 hE
  have eqv : ∀ α, Eqv (addOne2 α) := fun α g E u => by
    simp only [addOne2, smulEqSmul, smul_comm g, NSLineZeroEq.eqv_add_one h hG g E u, hG'.eqvIsEqvIsEqvIs.eqv g E u]
  have move : NSLineZeroEq.fn220 (fun E => c • addOne2 α E) (fun E => c • G.up (j + 1) E) 1 = fun v => σ • x v := funext fun v => by
    rw [smul_comm σ, NSLineZeroEq.smul_eq_permute (eqv α) (NSLineZeroEq.eqv_add_one h hG) hE σ, e₁, e₂]
    exact (smul_eq_smul _ _ _).symm
  have last : ∀ a b, NSLineZeroEq.fn220 (addOne2 a) (addOne2 b) 1 s = σ • fn225 (addOne2 a) (addOne2 b) E₁ E₂ s := fun a b => by
    rw [NSLineZeroEq.smul_eq_permute (eqv a) (eqv b) hE σ, e₁, e₂]
  have absEqZeroAdd := NSLineZeroEq.ge_zero h hG hG' hα 1 C hk s
  dsimp only at absEqZeroAdd
  rwa [move, last, ← smul_eqGt_eq_eqGt_eq_gt_smul, NSLineZeroEq.nrm_smul_eq_nrm2, NSLineZeroEq.nrm_smul_eq_nrm2, ← smul_comm σ, ← smul_comm σ, _root_.dist_smul,
    _root_.dist_smul] at absEqZeroAdd
set_option linter.unusedVariables false in
theorem Lift.aux335 (hq : O.Lift (upperEndToNNRealDef η l) (fn235 η l) q) (h3 : 3 ≤ C.card) (s) :
    let Φ := fn225 q (fun E => upperEndToNNRealDef η l • G.up (j + 1) E) E₁ E₂
    dist (eqGtEq5 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(logRatio η) := by
  intro Φ
  obtain ⟨σ, e₁, e₂⟩ := NSLineZeroEq.permute_eq5 hE
  rw [← dist_smul σ, smul_comm σ, smul_eqGt_eq_eqGt_eq_gt_smul]
  simp only [Φ, NSLineZeroEq.smul_eq_permute hq.eqvIsEqvIsEqvIs.eqv (NSLineZeroEq.lift_zero_eq_gt_smul_add_one O h hG _).eqvIsEqvIsEqvIs.eqv hE σ, e₁, e₂]
  exact NSLineZeroEq.aux297 h hG hq 1 C s
end FinSystemVecNe

end CoreLib.ModP
