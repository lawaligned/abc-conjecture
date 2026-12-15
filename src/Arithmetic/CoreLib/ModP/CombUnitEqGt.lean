module

public import Arithmetic.CoreLib.ModP.BigSumUnivFinEqGt
public import Arithmetic.CoreLib.ModP.CombFintypeImp
import Arithmetic.CoreLib.ModP.DistEqGtPowEqDistEqGtPow

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity NSGeneralPosition2
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

variable [W.IsDense] (h : ∀ l ∈ Λ, Struct39 p η l) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperEnd η l ≤ lo η l')
  (T : ∀ l : Λ, Zero3 D n η l)
include h hd

omit h hd in
private def eq32 [NeZero p] (h : ParMemStruct p η Λ) (hp : 3 ≤ p) : CombFintypeImp W n η Λ where
  comb := eqGt3 T
  add_eq_add _ a b hE := eqGt_add_eq_eqGt4 T h hE a b
  smulEq2 E t a _ := by
    rw [eqGt3, eqGt3, smul_bigSum_eq_bigSum_eq_gt_smul]
    exact bigSum_eq_bigSum4 fun α _ => smulEq2 T t _ _
  gram _ a b hE := inner__eqGt_eq_sum T h hE a b
  sub _ i _ hE ha := eqGt_eq_eqGt_comp T h hE i ha
  field157 E a g hE := by
    rw [eqGt3, smul_bigSum_eq_bigSum]
    exact bigSum_eq_bigSum4 fun α _ => (eqvIs_bigSum T h _).eqv g _ ((isUniform_eq_gt_iff.1 hE).1 α)
  fintypeDecidableEqImpOmegaImp _ _ _ _ _ e := bigSum_eq_bigSum4 fun α _ => bigSum_eq_bigSum6 T _ (e α)
  eq_gt _ a _ _ β χ i e hE ha := eqGt_update_eq_gt T h hE a β χ i e ha
  omegaImpZModPowOmega E Z κ a ϱ hE ind ha := by
    rw [eqGt_unit_eq_gt_eq_gt, eqGt_unit_eq_gt_eq_gt]
    exact eq_gt_add_smul (eqvIs_bigSum T h _).eqv (bigSum_eq_gt_smul T h _ ha) hE ind κ
  mass E a hE := by rw [eqGt_unit_eq_gt_eq_gt, inner__bigSum_ofRV_eq T hE h]
  omegaImpZMod2 E Z a hE ind := by
    have x := inPolar_and_dependsOnRV hE h (mem62 T E fun q => a ((), q))
    have prod := dist_pow_eq_dist4 ind x.1 (inPolar_ofRV3 hE.1) (inPolar_and_dependsOnRV hE h ((zeroMem_cone2 T hE h).box _ (mem62 T E _) _
      (aux410 T E))).1 x.2 (dependsOnRV_ofRV hE.1) (zeroZero_abs_dependsOnRV_and Z).1.zero (dependsOnRV_ofRV ind.2.1)
    rw [eqGt_unit_eq_gt_eq_gt, (ofRV_paired_eq_ofRV ind).1, ← inner__bigSum_ofRV_eq T hE h fun q => a ((), q)]
    simpa using prod.2.1
  fintypeDecidableEqImpOmegaImp2 _ _ _ _ := FieldSystem.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' := dist_eqGt_pow_eq_dist_eqGt_pow T h hE ind a b hy.2 hy'.2
  pos E Z a y hE eqGt5 hy := by
    rw [eqGt_unit_eq_gt_eq_gt]
    exact zero_le_inner_9 (eqvIs_bigSum T h _) (bigSum2 T h _) hE (hy.2.existsDepends eqGt5)
  moment _ a k hE := pred_eqGt T h hE hp a k
  omegaImpZModPowGe E E' a ϱ hE x2 ha := by
    rw [eqGt_unit_eq_gt_eq_gt, eqGt_unit_eq_gt_eq_gt]
    simpa using Struct19 (eqvIs_bigSum T h _).eqv (le_iff_le3.1 (bigSum_eq_gt_smul T h _ ha)) hE x2
  mean _ a hE := (inPolar_eqGt_and_dependsOnRV T h hE a).1.average
  unit _ _ β hE := bigSum_eq_bigSum4 fun α _ => bigSum_eq_gt_mul T _ (β α) ((isUniform_eq_gt_iff.1 hE).1 α)

omit h hd in
private theorem eq_eq4 [NeZero p] (h : ParMemStruct p η Λ) (hp : 3 ≤ p) (l : Λ) (j : Fin n) {E₁ E₂ : Omega → ZMod (p ^ n)}
    (hE : IsUniform (paired E₁ E₂)) (s : OnePoint (ZMod p)) :
    (eq32 T h hp).fn257 l j E₁ E₂ s = fn225 ((T l).G (j + 1)) ((T l).G j) E₁ E₂ s := by
  classical
  have line := (isUniform20 hE s).1
  obtain ⟨h₁, h₂, -⟩ := isUniform_paired_iff_isUniform.1 line
  have two : IsUniform fun ω α => ![absInftyEq E₁ E₂ s, absInftyEqGtAbs E₁ E₂ s] α ω := by
    convert line.comp (cardDiv (finTwoArrowEquiv _).symm) using 3 with ω α
    fin_cases α <;> rfl
  have e : (eq32 T h hp).fn257 l j E₁ E₂ s = eqGt3 T ![absInftyEq E₁ E₂ s, absInftyEqGtAbs E₁ E₂ s]
      fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0 := by cases s <;> rfl
  rw [e, eqGt_eq_bigSum_eq T h two zero_ne_one, show (Finset.univ.erase (0 : Fin 2)).erase 1 = ∅ by decide, bigSum_empty_eq_zero,
    zero_eq, fn225, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  congr 1
  · rw [eqGt_single_eq_smul T h₁ h (l, j) fun q hq => ite_eq_right fun e => hq (Prod.ext e.1 (Fin.ext e.2))]
    simp
  · obtain ⟨_ | m, hm⟩ := j
    · rw [(T l).zeroEqZero, ← zero_eq_zero7 T]
      simp only [Fin.val_one, Nat.succ_ne_zero, and_false, ite_false]
      rfl
    · rw [eqGt_single_eq_smul T h₂ h (l, ⟨m, by omega⟩) fun q hq => ite_eq_right fun e =>
        hq (Prod.ext e.1 (Fin.ext (Nat.succ_injective e.2)))]
      simp

omit h hd in
private theorem finOmega [NeZero p] (h : ParMemStruct p η Λ) (hp : 3 ≤ p) : (eq32 T h hp).FinOmegaImp := by
  intro l j E₁ E₂ N s hE hN
  have par := h.par l l.2
  have h6 : 0 ≤ lo η l := mul_nonneg (by linarith [par.field51]) (by linarith [par.ltOneDiv])
  have card : (3 : ℝ) ≤ N.card := by exact_mod_cast hN
  have h8 := (T l).geZero2 j j.2 1 le_rfl N E₁ E₂ s hE (by
    rw [NNReal.coe_one]; linarith [par.logRatio_le.2.2, par.ltOneDiv])
  have one : fn199 ((T l).G j) ((T l).G (j + 1)) 1 = (T l).G (j + 1) := funext fun E => by simp [fn199]
  obtain ⟨h₁, h₂, ind⟩ := isUniform_paired_iff_isUniform.1 (isUniform20 hE s).1
  have top := (T l).eqvIs3 (j + 1) j.2
  have low := (T l).eqvIs3 j j.2.le
  have norm : nrm (fn225 ((T l).G (j + 1)) ((T l).G j) E₁ E₂ s) ^ 2 = (2 * j + 1) * logRatio η := by
    rw [fn225, nrm_pow_eq_nrm_pow_add_nrm, inner__eq_zero8 ind (top.inPolar _ h₁) (top.eqv.dependsOnRV h₁) (low.eqv.dependsOnRV h₂),
      ((T l).inner_OfRV _ j.2 _ h₁).2, ((T l).inner_OfRV _ j.2.le _ h₂).2]
    push_cast
    ring
  simp only [one, nrm_smul_eq_mul_nrm, mul_pow, norm, Real.coe_toNNReal _ h6, NNReal.coe_one, mul_one, smul_smul] at h8
  simp only [eq_eq4 T h hp l j hE]
  exact ⟨h8.1.trans (by ring), h8.2.1⟩

set_option linter.unusedVariables false in
open Classical in
theorem comb_unit_eq_gt [NeZero p] (hp : 7 ≤ p) (hη : 0 < η ∧ η < 1 / 4) : ∃ 𝒥 : CombFintypeImp W n η Λ, 𝒥.FinOmegaImp ∧
    ∀ (l : Λ) (j : Fin n) E, IsUniform E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = (T l).G (j + 1) E := by
  refine ⟨eq32 T ⟨h, hd⟩ (by omega), finOmega T _ _, fun l j E hE => ?_⟩
  simp only [eq32]
  rw [eqGt_unit_eq_gt_eq_gt, eqGt_single_eq_smul T hE ⟨h, hd⟩ (l, j) fun q hq => ite_eq_right hq, ite_eq_left rfl, one_smul]

end CoreLib.ModP
