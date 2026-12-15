module

public import Arithmetic.CoreLib.ModP.BigSumAddOneEqGt
import Arithmetic.CoreLib.ModP.Lemmas12

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {D : ImpGeZeroImpOmega W} {η l : ℝ} {G : OmegaImpZMod W j} [W.IsDense]

theorem FinSystemVecNe.zero_eqGt_zeroFinset_eq (O : FinSystemVecNe D η l G) (h : Struct39 p η l) (hG : And3 D η l j G) {S : Set ℝ} (hS : MeasurableSet S)
    (hA : window η l ⊆ S) {x : OmegaImpZMod W (j + 1)} (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) :
    ∃ q, O.Lift (upperEndToNNRealDef η l) (fn235 η l) q ∧ ∀ E₁ E₂, IsUniform (paired E₁ E₂) →
      zero3 W (fn109 η l) (eqGtEq5 p (zeroFinsetZMod p) (fn225 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        fn225 q (fun E => upperEndToNNRealDef η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨x2, x3, hb⟩ := NSFn2.admissibleWt5 h
  obtain ⟨g, hg⟩ := NSFn2.aux284 (j := j) h
  have hu := NSFn2.aux46 h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := NSFn2.aux363 h hG hb hS hA hu
  have hq := hΦ.lift h hG hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have x4 := NSFn2.isUniform_paired_linForm_linForm g zero_ne_one
  have base := hq.smul11 h hG x4 _ (NSFn2.isUnit_oneZ h) (6 : ZMod p)
    ((NSFn2.pDigit_zero_zMod_pow_add_one_eq 6).trans ((mul_one _).symm.trans (congrArg _ NSFn2.pDigit_zero_one_zMod_pow_add_one.symm)))
  have fix : DependsOnRV (NSFn2.basisVecVecPowDef p j 0) (condProj (NSFn2.basisVecVecPowDef p j 0) Φ) := (proj_mem_and_inner_ (zeroZero_abs_dependsOnRV_and _).1 (zeroZero_abs_dependsOnRV_and _).2 Φ).1
  rw [hg.mulSum_zero_zero, hg.mulSum_oneZ_one_linForm, (eqv_existsRen_and_existsRen (NSFn2.generalPosition_coordIdx_basisVec 0).isUniform fix).2, eq70, ← hΦ.split h hG] at base
  obtain ⟨σ, hσ⟩ := NSFn2.permute_eq5 x4 hE
  obtain rfl : permute σ (linFormEvensAbbrev (absEqGt g 0)) = E₁ := funext fun ω => congrArg Prod.fst (congrFun hσ ω)
  obtain rfl : permute σ (linFormEvensAbbrev (absEqGt g 1)) = E₂ := funext fun ω => congrArg Prod.snd (congrFun hσ ω)
  have move : ∀ {x : OmegaImpZMod W (j + 1)} (c : ℝ≥0), Eqv x → ∀ s : OnePoint (ZMod p),
      σ • fn225 x (fun E => c • G.up (j + 1) E) (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1)) s =
        fn225 x (fun E => c • G.up (j + 1) E) (permute σ (linFormEvensAbbrev (absEqGt g 0))) (permute σ (linFormEvensAbbrev (absEqGt g 1))) s := fun c hx s => by
    obtain ⟨u, u', -⟩ := isUniform_paired_iff_isUniform.1 (isUniform20 x4 s).1
    rw [fn225, smulEqSmul, hx σ _ u, (NSFn2.eqvIs_eq_gt_smul2 (NSFn2.eqvIs_add_one2 h hG) c).eqv σ _ u']
    cases s <;> rfl
  rw [← move _ hq.eqvIsEqvIsEqvIs.eqv, ← (hΦ.cut (hΦ.dependsOnRV h hG)).trans base,
    smul_zero_eq_zero_smul σ (hu.fix.existsDepends (NSFn2.generalPosition_unionOmit_paired_basisVec zero_ne_one).isUniform.1), smul_eqGt_eq_eqGt_eq_gt_smul]
  simp only [move _ hx.eqvIsEqvIsEqvIs.eqv]

end CoreLib.ModP
