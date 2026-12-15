module
public import Arithmetic.CoreLib.ModP.OmegaImpZMod
import Arithmetic.CoreLib.ModP.IndepPaired
import Arithmetic.CoreLib.ModP.TruncModEqTruncModIff
import Arithmetic.CoreLib.ModP.InnerEqInner
import Arithmetic.CoreLib.ModP.Indep
import Arithmetic.CoreLib.ModP.CondProjEq

@[expose] public section
open scoped NNReal
noncomputable section
namespace CoreLib.JetTheory.NSAddOneEq2
open MetricCone ModP

section FinImpFinset
variable {Γ Δ : Type}

private theorem indep_fin_add_one {Z : Omega → Γ} {f3 : ℕ → Omega → Δ} {g : ℕ → Ren} (h : KeepPermuteEq Z f3 g) (N : ℕ) :
    Indep (fun ω (l : Fin (N + 1)) => f3 l ω) Z := by
  induction N with
  | zero => exact (NSPred10.indep10 (h.ind 0)).mono (fun _ _ e => funext fun l => by rwa [Fin.val_eq_zero l]) fun _ _ e => e
  | succ N ih =>
    have last : Indep (f3 (N + 1)) (paired (fun ω (l : Fin (N + 1)) => f3 l ω) Z) :=
      (h.ind (N + 1)).mono (fun _ _ e => e) fun _ _ e => congrArg Prod.swap e
    refine (last.eq520 ih).1.mono (fun _ _ e => funext fun l => ?_) fun _ _ e => e
    induction l using Fin.lastCases with
    | last => exact congrArg Prod.fst e
    | cast l => exact congrFun (congrArg Prod.snd e) l

variable {K : Type} [Field K] {W : FieldSystem K} [W.IsDense] [Fintype Δ]

theorem nrm_condProj_le_nrm {Z : Omega → Γ} {e : Omega → Δ} (he : IsUniform e) (ind : Indep e Z) {Ξ x a b : W.M.F} (d4 : DependsOnRV Z Ξ)
    (hx : DependsOnRV (paired Z e) x) (hN : InPolar a) (ha : DependsOnRV e a) (hb : DependsOnRV Z b) (imp2 : Eq7 Ξ x (a ⊞₂ b))
    (opposite2 : ∀ {Θ : Type} (V : Omega → Θ), Indep V Z →
      ∃ x2, RFiltration.Opposite Ξ x2 ∧ RFiltration.Pred64 Ξ x2 b ∧ ∀ y, DependsOnRV V y → RFiltration.Pred64 Ξ x2 y) : nrm (condProj Z x) ≤ nrm b := by
  obtain ⟨f3, g, rfl, h6⟩ := FintypeZeroIsValidImp.keepPermute_zero_eq he ind
  have x3 := (zero_lt_imp_dist h6 hx).2
  have h8 := (zero_lt_imp_dist h6 (FintypeZeroIsValidImp.dependsOnRV2 (ha.mono (NSPred10.factorsThru_paired Z _)) (hb.mono (NSPred10.factorsThru_paired3 Z _)))).2
  rw [condProj_eq_condProj4 ind (NSPred10.factorsThru3 Z) hN ha hb, FintypeZeroIsValidImp.condProj_eq hb] at h8
  have d3 := NSFintypeDecidableEq.nrm_pow_add_iInf (Ξ := Ξ) x3 h8 fun N => by
    obtain ⟨x2, x4, x5, keep⟩ := opposite2 _ (indep_fin_add_one h6 N)
    refine ⟨Ξ, x2, x4, fun i hi => ⟨?_, ?_⟩, le_rfl⟩
    · rw [smulEqSmul, hb _ (h6.keep i)]
      refine (NSFn2.zeroZero_abs_pred x4).box _ (keep _ ?_) _ x5
      exact (h6.move i ▸ ha.smul (g i)).mono fun _ _ e => congrFun e ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [Eq7, ← d4 _ (h6.keep i), NSFintypeDecidableEq.iInf_smul_eq_iInf]
      exact imp2
  exact (pow_le_pow_iff_left₀ (zero_le_nrm _) (zero_le_nrm _) two_ne_zero).1
    (le_trans (le_add_of_nonneg_right (sq_nonneg _)) d3)
end FinImpFinset

section Top
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} {j : ℕ} {L : Omega → ZMod (p ^ (j + 1))}

theorem indep_pDigit_comp_truncMod (hL : IsUniform L) : Indep (pDigit p j ∘ L) (truncMod p j ∘ L) :=
  (NSAux16.indep_zMod hL (s := {j}) (t := Finset.range j) (by simp) (Finset.range_subset_range.2 j.le_succ)
    (by simp)).mono (NSAux16.factorsThru_pDigit_comp_zMod (by simp))
    (NSAux16.factorsThru_zMod fun _ _ e => (NSAux16.truncMod_eq_truncMod_iff2 j.le_succ).2 fun l hl => e l (Finset.mem_range.2 hl))

theorem factorsThru_paired_truncMod_comp (L : Omega → ZMod (p ^ (j + 1))) : FactorsThru L (paired (truncMod p j ∘ L) (pDigit p j ∘ L)) :=
  fun _ _ e => NSAux16.eq332 fun i hi => by
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with lt | rfl
    · exact (NSAux16.truncMod_eq_truncMod_iff2 j.le_succ).1 (congrArg Prod.fst e) i lt
    · exact congrArg Prod.snd e

theorem dependsOnRV_truncMod_comp_bigSum (hL : IsUniform L) : DependsOnRV (truncMod p j ∘ L) (bigSumRangeEq2 W (j + 1) L) :=
  (zeroZero_abs_dependsOnRV_and _).1.bigSum fun i hi => (dependsOnRV_ofRV (hL.1.comp _)).mono fun ω ω' e => by
    have le := Finset.mem_range_succ_iff.1 hi
    rw [Function.comp_apply, Function.comp_apply, ← truncMod_eq_truncMod le j.le_succ, ← truncMod_eq_truncMod le j.le_succ (L ω')]
    exact congrArg _ e

variable [W.IsDense] {γ : ℕ → ℝ → ℝ≥0}

theorem add_one_eq_field_pDigit_comp_truncMod (hγ : ∀ i, AdmissibleWt p (γ i)) (hL : IsUniform L) :
    fn244 D (j + 1) γ L = D.field118 (γ j) (pDigit p j ∘ L) ⊞₂ fn244 D j γ (truncMod p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (NSAux16.isUniform_fin_eq_gt_pDigit_comp hL)
  rw [fn244, NSAux16.bigSum_range_add_one_eq_bigSum_range flat fun i hi => mem _ ⟨i, hi⟩ (hγ i), eq70]
  refine congrArg _ (NSFn2.bigSum_eq_bigSum4 fun i hi => congrArg _ (funext fun ω => ?_))
  exact (pDigit_truncMod_eq_pDigit (Finset.mem_range.1 hi) j.le_succ _).symm

theorem aux503 (hγ : ∀ i, AdmissibleWt p (γ i)) (hL : IsUniform L) {Θ : Type} (V : Omega → Θ)
    (hV : Indep V (truncMod p j ∘ L)) : ∃ x2, RFiltration.Opposite (bigSumRangeEq2 W (j + 1) L) x2 ∧
      RFiltration.Pred64 (bigSumRangeEq2 W (j + 1) L) x2 (fn244 D j γ (truncMod p j ∘ L)) ∧ ∀ y, DependsOnRV V y → RFiltration.Pred64 (bigSumRangeEq2 W (j + 1) L) x2 y := by
  obtain ⟨e, he, ind⟩ := isUniform_and_indep_of_exists_omega (ZMod p) (hV.2.1.paired hV.1)
  obtain ⟨g, move, keep⟩ := NSPred10.permute_eq5 (NSAux16.isUniform_pDigit_comp hL j.lt_succ_self) he (indep_pDigit_comp_truncMod hL) (NSPred10.indep10 ind)
  have hL' := hL.permute g
  have low : truncMod p j ∘ permute g L = truncMod p j ∘ L := keep
  have top : pDigit p j ∘ permute g L = e := move
  have i1 : Indep (permute g L) V := (ind.eq520 hV.symm).1.mono
    (fun _ _ e => factorsThru_paired_truncMod_comp (permute g L) _ _ (by rw [low, top]; exact congrArg Prod.swap e)) fun _ _ e => e
  obtain ⟨B, hB, off⟩ := hL'.aux426 i1
  obtain ⟨opposite2, -, -, pred5, h6⟩ := pred_bigSum_of_opposite_bigSum (D := D) hL' hB
  have statement_eq : bigSumRangeEq2 W (j + 1) (permute g L) = bigSumRangeEq2 W (j + 1) L := by
    rw [← eqv_bigSum _ g L hL, dependsOnRV_truncMod_comp_bigSum hL g keep]
  rw [statement_eq] at opposite2 pred5 h6
  refine ⟨_, opposite2, ?_, fun y hy => h6 y (hy.offPart off)⟩
  have up : fn244 D j γ (truncMod p j ∘ permute g L) = _ := eq_gt_lt_zero j.le_succ hγ hL'
  rw [← low, up]
  refine pred5 _ fun i => ?_
  split_ifs
  exacts [hγ i, AdmissibleWt.const 0]

theorem nrm_condProj_truncMod_comp (hγ : ∀ i, AdmissibleWt p (γ i)) (hL : IsUniform L) {x : W.M.F} (hx : DependsOnRV L x)
    (imp2 : Eq7 (bigSumRangeEq2 W (j + 1) L) x (fn244 D (j + 1) γ L)) :
    nrm (condProj (truncMod p j ∘ L) x) ≤ nrm (fn244 D j γ (truncMod p j ∘ L)) := by
  have top := NSAux16.isUniform_pDigit_comp hL j.lt_succ_self
  rw [add_one_eq_field_pDigit_comp_truncMod hγ hL] at imp2
  exact nrm_condProj_le_nrm top (indep_pDigit_comp_truncMod hL) (dependsOnRV_truncMod_comp_bigSum hL) (hx.mono (factorsThru_paired_truncMod_comp L)) ((D.eqvIsEqvIsEqvIs (hγ j)).inPolar _ top)
    ((D.eqv _ (hγ j)).dependsOnRV top) ((eqvIs4 hγ).eqv.dependsOnRV (hL.comp (cardDiv_truncMod_zMod_pow j.le_succ))) imp2
    (aux503 hγ hL)
end Top

end CoreLib.JetTheory.NSAddOneEq2
