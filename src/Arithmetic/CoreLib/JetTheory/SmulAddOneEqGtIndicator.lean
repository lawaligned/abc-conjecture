module

public import Arithmetic.CoreLib.ModP.Lemmas12

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.NSZeroEq
open MetricCone Convexity ModP ModP.NSFn2
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {j : ℕ} {η l η' l' : ℝ} {D : ImpGeZeroImpOmega W} {G : OmegaImpZMod W j}
variable {h6 h8 : ℝ → ℝ≥0} {S : Set ℝ}

theorem ltSmul_aux_indicator_sub_eq_ltSmul_upperEnd (hb : AdmissibleWtMemIco p η' l' h6 h8) (h' : ModP.Struct39 p η' l') (hA : window η' l' ⊆ S) (i : ℕ) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    ltSmulWindowInd η l j (aux17 p l') (S.indicator h6) i μ - fn109 η' l' = ltSmulWindowInd η l j (upperEndToNNRealDef η' l') (fn235 η' l') i μ ∧
      ltSmulWindowInd η l j (aux17 p l') (S.indicator h8) i μ - fn109 η' l' = ltSmulWindowInd η l j (upperEndToNNRealDef η' l') 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have plus : S.indicator h6 μ - fn109 η' l' = fn235 η' l' μ := by
    by_cases hS : μ ∈ S
    · rwa [Set.indicator_of_mem hS]
    · have z : fn235 η' l' μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hS (hA ((h'.le201 μ).2.1 e)))
      simp [hS, z]
  have minus : S.indicator h8 μ - fn109 η' l' = 0 := by
    by_cases hS : μ ∈ S <;> simp [hS, tsub_eq_zero_of_le v₁]
  rw [aux_eq_upperEnd_add h']
  by_cases hw : μ ∈ window η l
  · rcases lt_trichotomy i j with lt | rfl | gt
    · simp [ltSmulWindowInd, windowInd, ite_apply, hw, lt, lt.ne]
    · simp [ltSmulWindowInd, windowInd, ite_apply, hw, plus, minus]
    · simp [ltSmulWindowInd, windowInd, ite_apply, hw, gt.ne', gt.not_gt]
  · by_cases i₀ : i = 0 <;> simp [ltSmulWindowInd, windowInd, ite_apply, hw, i₀, plus, minus]

variable [W.IsDense]
variable (D) in
theorem smul_addOne_eqGt_indicator (hb : AdmissibleWtMemIco p η' l' h6 h8) (h : ModP.Struct39 p η l) (hS : MeasurableSet S) (c : ℝ≥0)
    {X Y : Omega → ZMod (p ^ (j + 1))} (hE : IsUniform (paired X Y)) :
    c • addOneAdd D η l j X Y ⊞₂ eqGtEqGtMulOne D η l j (S.indicator fun _ => l'.toNNReal) (zeroFinsetZMod p) X Y (6 : ZMod p) =
      fn179 D η l j c (S.indicator h6) (smulSmulTheorem 1 6 X Y) ⊞₂ fn179 D η l j c (S.indicator h8) (smulSmulTheorem 1 2 X Y) := by
  have hw : MeasurableSet (window η l) := measurableSet_Ioo
  have h9 := isUniform_paired_smulSmul one_ne_zero 6 hE
  have e : smulSmulTheorem (-4) 1 Y (smulSmulTheorem 1 6 X Y) = smulSmulTheorem 1 2 X Y := funext fun ω => by
    simp only [smulSmulTheorem, Equiv.apply_symm_apply]
    congr 1
    module
  have h10 := isUniform_paired_smulSmul (neg_ne_zero.2 (zMod_ne_zero2 h)) 1 (isUniform_paired4 h9)
  rw [e] at h10
  have x2 := isUniform_paired4 h10
  obtain ⟨u, u', -⟩ := isUniform_paired_iff_isUniform.1 x2
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowInd η l else 0
  have hω : ∀ i, AdmissibleWt p (ω i) := fun i => by
    dsimp only [ω]
    split_ifs
    exacts [admissibleWt_windowInd η l, AdmissibleWt.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, AdmissibleWt p a → ∀ i, AdmissibleWt p (if i = m then a else 0) := fun ha i => by
    split_ifs
    exacts [ha, AdmissibleWt.const 0]
  have field44 : ∀ a : ℝ → ℝ≥0, ltSmulWindowInd η l j c a = c • ω +
      ((fun i => if i = 0 then a * (1 - windowInd η l) else 0) + fun i => if i = j then a * windowInd η l else 0) := fun a => by
    funext i
    rw [ltSmulWindowInd, add_assoc]
    simp [ω]
  have V : addOneAdd D η l j X Y = fn244 D (j + 1) ω (smulSmulTheorem 1 6 X Y) ⊞₂ fn244 D (j + 1) ω (smulSmulTheorem 1 2 X Y) := by
    rw [addOneAdd, eqGtWindowInd, eq_gt_lt_zero j.le_succ (fun _ => admissibleWt_windowInd η l) (isUniform_paired_iff_isUniform.1 hE).1,
      eq_gt_lt_zero j.le_succ (fun _ => admissibleWt_windowInd η l) (isUniform_paired_iff_isUniform.1 hE).2.1,
      ← smulSmul_eq D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6, eq70, eq70 (fn244 D _ ω (smulSmulTheorem 1 6 X Y)),
      ← e, smulSmul_eq D hω hω (fun _ _ _ => le_rfl) (isUniform_paired4 h9) (neg_ne_zero.2 (zMod_ne_zero2 h)) 1]
  have p₁ := hb.hp.indicator2 (hS.diff hw)
  have p₂ := hb.hm.indicator2 (hS.diff hw)
  have p₃ := hb.hp.indicator2 (hS.inter hw)
  have p₄ := hb.hm.indicator2 (hS.inter hw)
  have hc : ∀ i, AdmissibleWt p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, AdmissibleWt p (γ i)) → (∀ i, AdmissibleWt p (δ i)) → ∀ i, AdmissibleWt p ((γ + δ) i) :=
    fun hγ hδ i => (hγ i).add (hδ i)
  rw [fn179, fn179, field44, field44]
  simp only [indicator_mul_windowInd_eq]
  rw [(add_eq_and_inner__eq_inner__add D hc hc (add (one p₁) (one p₃)) (add (one p₂) (one p₄)) x2).1,
    (add_eq_and_inner__eq_inner__add D (one p₁) (one p₂) (one p₃) (one p₄) x2).1,
    (add_eq_and_smul hω hω c u).2.1, (add_eq_and_smul hω hω c u').2.1, ← smul_eq_smul, ← V,
    eq_gt_eq_zero_eq_field_pDigit D j.succ_pos _ u, eq_gt_eq_zero_eq_field_pDigit D j.succ_pos _ u', eq_gt_eq_zero_eq_field_pDigit D j.lt_succ_self _ u,
    eq_gt_eq_zero_eq_field_pDigit D j.lt_succ_self _ u', eqGtEqGtMulOne, (indicator_mul_windowInd_eq _ _).1, (indicator_mul_windowInd_eq _ _).2,
    hb.field118 D (hS.diff hw) (isUniform_pDigit_comp hE j.succ_pos), hb.field118 D (hS.inter hw) (isUniform_pDigit_comp hE j.lt_succ_self),
    pDigit_comp_smulSmul_eq _ _ _ _ j.succ_pos, pDigit_comp_smulSmul_eq _ _ _ _ j.succ_pos, pDigit_comp_smulSmul_eq _ _ _ _ j.lt_succ_self, pDigit_comp_smulSmul_eq _ _ _ _ j.lt_succ_self]
  rfl

variable {O : FinSystemVecNe D η l G} (h : ModP.Struct39 p η l) (hG : And3 D η l j G)
include h hG
theorem aux46 (hb : AdmissibleWtMemIco p η' l' h6 h8) (hS : MeasurableSet S) {x : OmegaImpZMod W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) {g : fn85 p j} (hg : Base g) :
    Struct21 O (aux17 p l') (S.indicator h6) (S.indicator h8) (eqGtEq5 p (zeroFinsetZMod p)
      (fn225 x (fun E => l'.toNNReal • G.up (j + 1) E) (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1))) (6 : ZMod p)) := by
  have hE := isUniform_paired_linForm_linForm g zero_ne_one
  have ny := eqvIs_eq_gt_smul2 (O.lift_one_zero_add h hG).eqvIsEqvIsEqvIs l'.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), DependsOnRV (paired (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1)))
      (fn225 x (fun E => l'.toNNReal • G.up (j + 1) E) (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1)) v) := fun v =>
    (dependsOnRV_paired hx.eqvIsEqvIsEqvIs.eqv ny.eqv (isUniform20 hE v).1).mono (isUniform20 hE v).2.1
  refine ⟨((coneClosed_abs_dependsOnRV _).fib _ _ _ fun v _ => fix v).mono hg.aux405, atTop_sumMem h hG hg.sp ?_, ?_, ?_, ?_⟩
  · have := AtTopAndInner_.eq20 h hG (zeroFinsetZMod p) (fun v _ => (hx.atTop_single_zero_add h hG g v).1) (6 : ZMod p)
    convert this using 1
    rw [sumMem_eq_single_add zero_ne_one, aux17, Finset.sum_const, smul_add, Finsupp.smul_single, Finsupp.smul_single]
    simp
  · rw [hx.eqGt_eq_gt2 h hG, hb.aux46 _ _ _ _ (absEq_absEq g zero_ne_one) S hS, hg.absInfty_mapRange_absEq_zero_mapRange_absEq_one, hg.absInfty_mapRange_absEq_zero,
      absEq_eq_bigSum O h hG g zero_ne_one, bigSum_eq_bigSum7 h hG g 1 _ _ hg.sp, ← absEq_eq_bigSum O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.bigSum_add_one_eqGt h hG hE (zeroFinsetZMod p) (zeroFinset_card_eq h).ge (zMod_onePoint_zMod_not_mem h)).1
    have n₂ := bigSum_add_one_bigSum_add_one_add D (by linarith [h.le20]) hE (isUnit_oneZ h)
      (admissibleWt_ltSmul (η := η) (l := l) (j := j) (ϱ := aux17 p l') (hb.hp.indicator2 hS))
      (admissibleWt_ltSmul (η := η) (l := l) (j := j) (ϱ := aux17 p l') (hb.hm.indicator2 hS))
    have e := (bigSum_eq_gt_mulSum (W := W) (isUniform_fin_eq_gt hE) _ (isUnit_oneZ h)).1
    rw [bigSumUnivEq, bigSumUnivEq, bigSum_univ_eq, bigSum_univ_eq, hg.mulSum_zero_zero, hg.mulSum_oneZ_one_linForm] at e
    rw [smul_addOne_eqGt_indicator D hb h hS _ hE, bigSumUnivEq, bigSum_univ_eq] at n₁
    rw [hg.mulSum_zero_zero, hg.mulSum_oneZ_one_linForm] at n₂
    simp only [oneZModOne, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, pDigit_zero_one_zMod_pow_add_one, pDigit_zero_zMod_pow_add_one_eq] at n₂
    rw [bigSumAddOne, e]
    exact aux359 n₁ (aux400 n₂)
  · obtain ⟨-, h9, iA⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_zero_one (p := p) (j := j))
    have i := iA.mono hg.aux405 fun _ _ e => e
    have u₃ := isUniform_paired_iff_isUniform.2 ⟨hE, h9, i⟩
    obtain ⟨x2, -, iX⟩ := isUniform_paired_iff_isUniform.1 (u₃.comp (cardDiv (Equiv.prodAssoc _ _ _)) :
      IsUniform (paired (linFormEvensAbbrev (absEqGt g 0)) (paired (linFormEvensAbbrev (absEqGt g 1)) (basisVecVecPowDef p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := eq_and_eq13 x2 iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, linFormEvensAbbrev (absEqGt g 0) (τ.1.symm ω) = linFormEvensAbbrev (absEqGt g 0) ω + basisVecVecPowDef p j 2 ω := congrFun t₁
    have h10 : ∀ ω, linFormEvensAbbrev (absEqGt g 1) (τ.1.symm ω) = linFormEvensAbbrev (absEqGt g 1) ω := fun ω => congrArg Prod.fst (congrFun t₂ ω)
    have h11 : permute τ (basisVecVecPowDef p j 2) = basisVecVecPowDef p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, h11, ?_⟩
    · rw [hg.basisVec_zero_eq_gt]; funext ω; simp only [Function.comp_apply, tX, h10]; ring
    · rw [hg.basisVec_one_eq_gt]; funext ω; simp only [Function.comp_apply, tX, h10]; ring
    rw [eq70, aux17, ← eqGt_eq_gt_smul_ofRV_eq_eqGt h9 i.symm _ _ fun v _ => fix v]
    refine (coneClosed_abs_mem_smul {τ}).fib _ _ _ (fun v fn94 _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 fn94
    obtain ⟨x3, fL, -⟩ := isUniform20 hE (s : OnePoint (ZMod p))
    obtain ⟨x4, x5, -⟩ := isUniform_paired_iff_isUniform.1 x3
    have h14 : permute τ (absInftyEq (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1)) (s : OnePoint (ZMod p))) =
        fun ω => absInftyEq (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1)) (s : OnePoint (ZMod p)) ω + basisVecVecPowDef p j 2 ω := by
      funext ω; simp only [absInftyEq, Function.comp_apply, tX, h10]; ring
    rw [e, Function.Embedding.coeFn_mk, fn225, smulEqSmul, smulEqSmul, hx.eqvIsEqvIsEqvIs.eqv τ _ x4, ny.eqv τ _ x5, smul_comm, smul_ofRV_eq_ofRV τ h9.1,
      h11, h14, show permute τ (absInftyEqGtAbs (linFormEvensAbbrev (absEqGt g 0)) (linFormEvensAbbrev (absEqGt g 1)) (s : OnePoint (ZMod p))) = _ from funext h10,
      eq70 (x _), eq70 (x _)]
    exact eq_gt_add_smul_ofRV_eq_smul hx.eqvIsEqvIsEqvIs.eqv hx.le (isUniform_paired_iff_isUniform.2 ⟨x3, h9, i.mono fL fun _ _ e => e⟩) (ny.inPolar _ x5)
      (ny.eqv.dependsOnRV x5)

end CoreLib.JetTheory.NSZeroEq
