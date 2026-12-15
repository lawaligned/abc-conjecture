module

public import Arithmetic.CoreLib.ModP.EqGtZeroOmit
public import Arithmetic.CoreLib.ModP.NrmEqGtLeNrm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} {η l : ℝ}

theorem windowInd_eq_zero_or_windowInd_eq_one (η l μ : ℝ) : windowInd η l μ = 0 ∨ windowInd η l μ = 1 := by
  by_cases h : μ ∈ window η l <;> simp [windowInd, h]
theorem admissibleWt_one_sub_windowInd (η l : ℝ) : AdmissibleWt p (1 - windowInd η l) := (AdmissibleWt.const 1).aux36 (admissibleWt_windowInd (p := p) η l).1
omit [Fact p.Prime] in
theorem AdmissibleWt.aux220 {γ : ℝ → ℝ≥0} [Fact p.Prime] (h : AdmissibleWt p γ) (c : Prop) [Decidable c] :
    AdmissibleWt p (if c then γ else 0) := by
  split_ifs
  exacts [h, AdmissibleWt.const 0]
private def ltWindowIndZeroDef (η l : ℝ) (j i : ℕ) : ℝ → ℝ≥0 := if i < j then windowInd η l else 0
private def eqGtEqZeroMul (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  (fun i => if i = 0 then γ * (1 - windowInd η l) else 0) + fun i => if i = j then γ * windowInd η l else 0
private theorem admissibleWt4 (j i : ℕ) : AdmissibleWt p (ltWindowIndZeroDef η l j i) := (admissibleWt_windowInd η l).aux220 _
private theorem admissibleWt_eqGt {γ} (hγ : AdmissibleWt p γ) (j i : ℕ) : AdmissibleWt p (eqGtEqZeroMul η l j γ i) :=
  ((hγ.mul (admissibleWt_one_sub_windowInd η l)).aux220 _).add ((hγ.mul (admissibleWt_windowInd η l)).aux220 _)
private theorem ltSmul_eq_eqGt_add (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) :
    ltSmulWindowInd η l j ϱ γ = eqGtEqZeroMul η l j γ + ϱ • ltWindowIndZeroDef η l j := by
  funext i
  simp only [ltSmulWindowInd, eqGtEqZeroMul, ltWindowIndZeroDef, Pi.add_apply, Pi.smul_apply, smul_ite, _root_.smul_zero]
  abel
private theorem ltSmul_zero_eq_smul (j : ℕ) (ϱ : ℝ≥0) : ltSmulWindowInd η l j ϱ 0 = ϱ • ltWindowIndZeroDef η l j := by
  funext i
  simp [ltSmul_eq_eqGt_add, eqGtEqZeroMul]
private theorem ltWindow_mul_eqGt_eq (j : ℕ) (γ : ℝ → ℝ≥0) (i : ℕ) (μ : ℝ) : ltWindowIndZeroDef η l j i μ * eqGtEqZeroMul η l j γ i μ = 0 := by
  rcases lt_or_ge i j with h | h
  · simp only [ltWindowIndZeroDef, eqGtEqZeroMul, Pi.add_apply, h, h.ne, ite_true, ite_false]
    rcases windowInd_eq_zero_or_windowInd_eq_one η l μ with e | e <;> split_ifs <;> simp [e]
  · simp [ltWindowIndZeroDef, h.not_gt]
private theorem ltWindow_add_eq_gt (j : ℕ) : (ltWindowIndZeroDef η l j + fun i => 1 - ltWindowIndZeroDef η l j i) = fun _ => 1 := by
  funext i μ
  refine add_tsub_cancel_of_le ?_
  rw [ltWindowIndZeroDef]
  split_ifs
  · rcases windowInd_eq_zero_or_windowInd_eq_one η l μ with e | e <;> simp [e]
  · exact zero_le_one

variable [W.IsDense]
theorem eq_gt_eq_zero_eq_field_pDigit {n k : ℕ} (hk : k < n) {L : Omega → ZMod (p ^ n)} (hL : IsUniform L) (γ : ℝ → ℝ≥0) :
    fn244 D n (fun i => if i = k then γ else 0) L = D.field118 γ (pDigit p k ∘ L) := by
  have := (zeroMem_abs_exists_ge (D.field118 γ (pDigit p k ∘ L)) 0).bigSum_eq3
    (u := fun i => D.field118 (if i = k then γ else 0) (pDigit p i ∘ L)) (Finset.mem_range.2 hk) ⟨1, 0, by simp⟩
    fun i hi ne => by rw [ite_eq_right ne, D.trivObj (hL.comp (cardDiv_pDigit_zMod_pow (Finset.mem_range.1 hi)))]
  rwa [ite_eq_left rfl] at this

variable {j : ℕ} {E₁ E₂ : Omega → ZMod (p ^ (j + 1))} (hE : IsUniform (paired E₁ E₂))
private def eqGtIncludeTheorem (D : ImpGeZeroImpOmega W) (η l : ℝ) (γ : ℝ → ℝ≥0) (E₁ E₂ : Omega → ZMod (p ^ (j + 1))) (v : OnePoint (ZMod p)) :
    W.M.F := fn244 D _ (eqGtEqZeroMul η l j γ) (eqGtZeroOmit E₁ E₂ v)
include hE

private theorem eqGt_eq_field_mul {γ} (hγ : AdmissibleWt p γ) (v) : eqGtIncludeTheorem D η l γ E₁ E₂ v =
    D.field118 (γ * (1 - windowInd η l)) (absInftyEq (pDigit p 0 ∘ E₁) (pDigit p 0 ∘ E₂) v) ⊞₂
      D.field118 (γ * windowInd η l) (absInftyEq (pDigit p j ∘ E₁) (pDigit p j ∘ E₂) v) := by
  have isUniform := (isUniform_paired_iff_isUniform.1 (isUniform_paired_eqGt_absInfty v hE)).1
  rw [eqGtIncludeTheorem, eqGtEqZeroMul, (add_eq_and_smul (fun _ => (hγ.mul (admissibleWt_one_sub_windowInd η l)).aux220 _)
    (fun _ => (hγ.mul (admissibleWt_windowInd η l)).aux220 _) 0 isUniform).1, eq_gt_eq_zero_eq_field_pDigit j.succ_pos isUniform,
    eq_gt_eq_zero_eq_field_pDigit j.lt_succ_self isUniform, pDigit_comp_eqGt_eq _ _ _ j.succ_pos, pDigit_comp_eqGt_eq _ _ _ j.lt_succ_self]

private theorem addOne_eq_ltWindow_eqGt (v) : addOneAdd D η l j E₁ E₂ =
    fn244 D _ (ltWindowIndZeroDef η l j) (eqGtZeroOmit E₁ E₂ v) ⊞₂ fn244 D _ (ltWindowIndZeroDef η l j) (absInftyEqGtAbs E₁ E₂ v) := by
  obtain ⟨h₁, h₂, -⟩ := isUniform_paired_iff_isUniform.1 hE
  rw [eqGt_absInfty_eq v hE (admissibleWt4 j), addOneAdd, eqGtWindowInd, eq_gt_lt_zero j.le_succ (fun _ => admissibleWt_windowInd η l) h₁,
    eq_gt_lt_zero j.le_succ (fun _ => admissibleWt_windowInd η l) h₂]
  rfl

private theorem opposite_addOne_and_inPolar {γ} (hγ : AdmissibleWt p γ) : ∃ V', RFiltration.Opposite (addOneAdd D η l j E₁ E₂) V' ∧
    (InPolar (addOneAdd D η l j E₁ E₂) ∧ ExistsSupportedInDef (addOneAdd D η l j E₁ E₂)) ∧ (InPolar V' ∧ ExistsSupportedInDef V') ∧
    ∀ v, RFiltration.Pred64 (addOneAdd D η l j E₁ E₂) V' (eqGtIncludeTheorem D η l γ E₁ E₂ v) ∧
      inner_ (addOneAdd D η l j E₁ E₂) (eqGtIncludeTheorem D η l γ E₁ E₂ v) = 0 := by
  obtain ⟨T, -, ind⟩ := isUniform_and_indep_of_exists_omega Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux426 ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := isUniform_paired_iff_isUniform.1 hE
  have low := admissibleWt4 (p := p) (η := η) (l := l) j
  have compl : ∀ i, AdmissibleWt p (1 - ltWindowIndZeroDef η l j i) := fun i => (AdmissibleWt.const 1).aux36 (low i).1
  choose 𝒦 h6 using fun v => flatZero D (isUniform_eq_gt5.2 (isUniform_paired_eqGt_absInfty v hE))
  have on : ∀ v, ∀ z ∈ 𝒦 v, InPolar z ∧ B.Supported z := fun v z hz => ⟨(h6 v).inPolar z hz, (((h6 v).fix z hz).mono
    (Z' := paired E₁ E₂) fun ω ω' e => ((leTrunc_eqGt_absInfty E₁ E₂ v).botEq ω ω').1 (funext (Fin.forall_fin_two.2
      ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩))).on hB.ge⟩
  have aux38 : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, AdmissibleWt p (δ i)) → ∀ v, fn244 D _ δ E₁ ⊞₂ fn244 D _ δ E₂ ∈ 𝒦 v :=
    fun hδ v => by
      rw [← eqGt_absInfty_eq v hE hδ]
      exact (h6 v).flat.box _ ((h6 v).mem_and_mem hδ).1 _ ((h6 v).mem_and_mem hδ).2
  have h8 : addOneAdd D η l j E₁ E₂ = _ := (addOne_eq_ltWindow_eqGt hE OnePoint.infty).trans (eqGt_absInfty_eq _ hE low)
  have h9 : ∀ v, addOneAdd D η l j E₁ E₂ ∈ 𝒦 v := fun v => h8 ▸ aux38 low v
  have sum : addOneAdd D η l j E₁ E₂ ⊞₂ (fn244 D _ (fun i => 1 - ltWindowIndZeroDef η l j i) E₁ ⊞₂
      fn244 D _ (fun i => 1 - ltWindowIndZeroDef η l j i) E₂) = B.top W := by
    obtain ⟨x2, h₀⟩ := flatZero D (isUniform_eq_gt5.2 hE)
    rw [h8, h₀.flat.eq368 (h₀.mem_and_mem low).1 (h₀.mem_and_mem low).2 (h₀.mem_and_mem compl).1
      (h₀.mem_and_mem compl).2,
      hB.top, (ofRV_paired_eq_ofRV h₁₂).1, ← eq_gt_one_eq_ofRV (D := D) h₁, ← eq_gt_one_eq_ofRV (D := D) h₂, ← ltWindow_add_eq_gt (η := η) (l := l),
      (add_eq_and_smul low compl 0 h₁).1, (add_eq_and_smul low compl 0 h₂).1]
  obtain ⟨opposite2, inPolar, field137, pred5⟩ := aux6 (on _ _ (h9 OnePoint.infty)) (on _ _ (aux38 compl OnePoint.infty)) sum
  refine ⟨_, opposite2, (on _ _ (h9 OnePoint.infty)).imp_right Struct4.Supported.existsSupported, ⟨inPolar, field137.existsSupported⟩, fun v => ⟨?_, ?_⟩⟩
  · have impPolynomialMvPolynomial2 : eqGtIncludeTheorem D η l γ E₁ E₂ v ∈ 𝒦 v := (h6 v).fn244 (admissibleWt_eqGt hγ j) 0
    rw [pred5 _ (on v _ impPolynomialMvPolynomial2).2, ← sum, (h6 v).flat.add _ (h9 v) _ (aux38 compl v) _ impPolynomialMvPolynomial2]
  · obtain ⟨u₁, powMulAddPowAdd, u₁₂⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_eqGt_absInfty v hE)
    have zero : ∀ i μ, (ltWindowIndZeroDef η l j i μ * eqGtEqZeroMul η l j γ i μ : ℝ) = 0 := fun i μ => by
      exact_mod_cast ltWindow_mul_eqGt_eq j γ i μ
    rw [addOne_eq_ltWindow_eqGt hE v, inner__eq_inner_, eqGtIncludeTheorem, (h6 v).flat.add _ ((h6 v).mem_and_mem low).1 _ ((h6 v).mem_and_mem low).2 _
      ((h6 v).mem_and_mem (admissibleWt_eqGt hγ j)).1, inner__eq_inner_]
    refine (congrArg₂ (· + ·) (add_eq_and_smul low (admissibleWt_eqGt hγ j) 0 u₁).2.2 (inner__eq_zero8 u₁₂
      ((eqvIs4 (admissibleWt_eqGt hγ j)).inPolar _ u₁) ((eqvIs4 (admissibleWt_eqGt hγ j)).eqv.dependsOnRV u₁)
      ((eqvIs4 low).eqv.dependsOnRV powMulAddPowAdd))).trans ?_
    simp [zero]

private theorem nrm_addOne_pow_eq (h : Struct39 p η l) : nrm (addOneAdd D η l j E₁ E₂) ^ 2 = 2 * (j * logRatio η) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := isUniform_paired_iff_isUniform.1 hE
  have low := admissibleWt4 (p := p) (η := η) (l := l) j
  have sq : ∀ L, IsUniform L → nrm (fn244 D (j + 1) (ltWindowIndZeroDef η l j) L) ^ 2 = j * logRatio η := fun L hL => by
    simpa [fn179, ltSmul_zero_eq_smul, inner__eq_nrm_pow2] using
      inner__eq_mul_logRatio (D := D) h (ϱ := 1) (arg38 := 1) (γ := 0) (γ' := 0) (AdmissibleWt.const 0) (AdmissibleWt.const 0) hL
  rw [addOne_eq_ltWindow_eqGt hE OnePoint.infty, eqGt_absInfty_eq _ hE low, nrm_pow_eq_nrm_pow_add_nrm, sq _ h₁, sq _ h₂,
    inner__eq_zero8 h₁₂ ((eqvIs4 low).inPolar _ h₁) ((eqvIs4 low).eqv.dependsOnRV h₁) ((eqvIs4 low).eqv.dependsOnRV h₂)]
  ring

private theorem eqGt_eq_eqGt_and {γ} (hγ : AdmissibleWt p γ) (C : Finset (OnePoint (ZMod p))) (s) :
    eqGtEq5 p C (eqGtIncludeTheorem D η l γ E₁ E₂) s = eqGtEqGtMulOne D η l j γ C E₁ E₂ s ∧ InPolar (eqGtEqGtMulOne D η l j γ C E₁ E₂ s) ∧
      nrm (eqGtEqGtMulOne D η l j γ C E₁ E₂ s) ^ 2 = ∫ μ, (nrm_eqGt_eq_gt_of_exists C).choose μ (γ μ) ∂D.m := by
  have hA := hγ.mul (admissibleWt_windowInd η l)
  have hC := hγ.mul (admissibleWt_one_sub_windowInd η l)
  have first := isUniform_paired_pDigit_comp hE j.succ_pos
  have last := isUniform_paired_pDigit_comp hE j.lt_succ_self
  rw [eqGt_eq_eqGt8 (fun v _ => eqGt_eq_field_mul hE hγ v), eqGtEqGtMulOne]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have sum : γ * (1 - windowInd η l) + γ * windowInd η l = γ := funext fun μ => by
      rcases windowInd_eq_zero_or_windowInd_eq_one η l μ with e | e <;> simp [e]
    rw [← eqGt_eq_gt_field D first hC C s hA fun μ => by rcases windowInd_eq_zero_or_windowInd_eq_one η l μ with e | e <;> simp [e],
      eqGt_eq_eqGt8 fun v _ => (D.add hC hA (isUniform_paired_iff_isUniform.1 (isUniform20 first v).1).1).symm, sum]
    exact ⟨rfl, inPolar_eqGt_eq_gt D first hγ C s, nrm_eqGt_eq_gt D first hγ C s⟩
  · have ind : Indep (paired (pDigit p 0 ∘ E₁) (pDigit p 0 ∘ E₂)) (paired (pDigit p j ∘ E₁) (pDigit p j ∘ E₂)) :=
      indep5 (isUniform_fin_eq_gt_pDigit_comp (isUniform_eq_gt5.2 hE)) (fun a => a.2 = 0)
        (fun _ _ e => Prod.ext (e (0, 0) rfl) (e (1, 0) rfl)) fun _ _ e =>
          Prod.ext (e (0, Fin.last j) (Fin.ne_of_val_ne hj.ne')) (e (1, Fin.last j) (Fin.ne_of_val_ne hj.ne'))
    have inPolar := inPolar_eqGt_eq_gt D first hC C s
    have fix := dependsOnRV_paired_eqGt_eq D first hC C s
    have fix' := dependsOnRV_paired_eqGt_eq D last hA C s
    obtain ⟨h8, int, -⟩ := (nrm_eqGt_eq_gt_of_exists C).choose_spec
    refine ⟨D.eqGt_eq_gt_absInfty_eq_eqGt first ind hC C _ (fun v _ => dependsOnRV_paired_field_absInfty D last hA v) s,
      (projAbs_eq_projAbs_and ind inPolar fix fix').2 (inPolar_eqGt_eq_gt D last hA C s), ?_⟩
    rw [nrm_pow_eq_nrm_pow_add_nrm, inner__eq_zero8 ind inPolar fix fix', nrm_eqGt_eq_gt D first hC, nrm_eqGt_eq_gt D last hA, mul_zero, add_zero,
      ← integral_add (int _ hC _ D.isFiniteMeasure_and_ico_one.1 D.isFiniteMeasure_and_ico_one.2.1) (int _ hA _ D.isFiniteMeasure_and_ico_one.1 D.isFiniteMeasure_and_ico_one.2.1)]
    refine integral_congr_ae (.of_forall fun μ => ?_)
    rcases windowInd_eq_zero_or_windowInd_eq_one η l μ with e | e <;> simp [e, h8]

theorem nrm_eqGt_pow_le (h : Struct39 p η l) {ϱ : ℝ≥0} {γ} (hγ : AdmissibleWt p γ) {q y : OmegaImpZMod W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (h8 : ∀ L, IsUniform L → Eq7 (bigSumRangeEq2 W (j + 1) L) (q L) (fn179 D η l j ϱ γ L))
    (ny : ∀ L, IsUniform L → Eq7 (bigSumRangeEq2 W (j + 1) L) (y L) (fn179 D η l j ϱ 0 L)) (C : Finset (OnePoint (ZMod p))) (s) :
    nrm (eqGtEq5 p C (fn225 q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * logRatio η) + ∫ μ, (nrm_eqGt_eq_gt_of_exists C).choose μ (γ μ) ∂restrictIcoOne p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * logRatio η) + ∫ μ, (nrm_eqGt_eq_gt_of_exists C).choose μ (γ μ) ∂restrictIcoOne p ≤
        nrm (eqGtEq5 p C (fn225 q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      Eq7 (bigSumUnivEq W (j + 1) ![E₁, E₂]) (eqGtEq5 p C (fn225 q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • addOneAdd D η l j E₁ E₂ ⊞₂ eqGtEqGtMulOne D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, InPolar (eqGtEq5 p C (fn225 q y E₁ E₂) s ⊞₂ t • bigSumUnivEq W (j + 1) ![E₁, E₂])) := by
  have hp : 3 ≤ p := le_trans (by norm_num) h.le20
  have low := admissibleWt4 (p := p) (η := η) (l := l) j
  obtain ⟨T, -, ind⟩ := isUniform_and_indep_of_exists_omega Unit (isUniform_eq_gt5.2 hE).1
  obtain ⟨B, hB, -⟩ := (isUniform_eq_gt5.2 hE).aux426 ind.symm
  obtain ⟨x2, opposite2, h9, x3, -, keep⟩ := pred_bigSum_of_exists_opposite (W := W) (isUniform_eq_gt5.2 hE) hB
  obtain ⟨V', h10, x4, x5, field72⟩ := opposite_addOne_and_inPolar (D := D) (η := η) (l := l) hE hγ
  obtain ⟨aux46, inPolar, x6⟩ := eqGt_eq_eqGt_and (D := D) (η := η) (l := l) hE hγ C s
  have imp2 : ∀ v ∈ C, Eq7 (bigSumUnivEq W (j + 1) ![E₁, E₂]) (fn225 q y E₁ E₂ v)
      (eqGtIncludeTheorem D η l γ E₁ E₂ v ⊞₂ ϱ • addOneAdd D η l j E₁ E₂) := fun v _ => by
    obtain ⟨u₁, powMulAddPowAdd, -⟩ := isUniform_paired_iff_isUniform.1 (isUniform20 hE v).1
    obtain ⟨w₁, w₂, -⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_eqGt_absInfty v hE)
    obtain ⟨𝒦, h6⟩ := flatZero D (isUniform_eq_gt5.2 (isUniform_paired_eqGt_absInfty v hE))
    have := bigSum_eqGt_absInfty v hE hp (admissibleWt_ltSmul hγ) (admissibleWt_ltSmul (γ := 0) (AdmissibleWt.const 0)) (hq.dependsOnRV u₁) (hy.dependsOnRV powMulAddPowAdd)
      (h8 _ u₁) (ny _ powMulAddPowAdd)
    rw [ltSmul_eq_eqGt_add, ltSmul_zero_eq_smul,
      (add_eq_and_smul (γ' := ϱ • ltWindowIndZeroDef η l j) (admissibleWt_eqGt hγ j) (fun i => (low i).smul ϱ) 0 w₁).1,
      (add_eq_and_smul low low ϱ w₁).2.1, (add_eq_and_smul low low ϱ w₂).2.1] at this
    rwa [addOne_eq_ltWindow_eqGt hE v, smul_eq_smul, ← h6.flat.eq520 (x := eqGtIncludeTheorem D η l γ E₁ E₂ v) (h6.mem_and_mem (admissibleWt_eqGt hγ j)).1
      (h6.flat.smul ϱ _ (h6.mem_and_mem low).1) (h6.flat.smul ϱ _ (h6.mem_and_mem low).2)]
  have cone := (coneClosed_abs_pred W.mass opposite2).cone
  have aux25 : ∀ v ∈ C, RFiltration.Pred64 (bigSumUnivEq W (j + 1) ![E₁, E₂]) x2 (eqGtIncludeTheorem D η l γ E₁ E₂ v ⊞₂ ϱ • addOneAdd D η l j E₁ E₂) := by
    intro v _
    have pr : ∀ i, FactorsThru (paired (pDigit p i ∘ E₁) (pDigit p i ∘ E₂)) fun ω α => pDigit p i (![E₁, E₂] α ω) :=
      fun i _ _ e => Prod.ext (congrFun e 0) (congrFun e 1)
    have line : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, AdmissibleWt p (δ i)) → ∀ v, fn244 D _ δ (eqGtZeroOmit E₁ E₂ v) ∈
        {x | RFiltration.Pred64 (bigSumUnivEq W (j + 1) ![E₁, E₂]) x2 x} := fun hδ v => cone.bigSum fun i hi => by
      have hi := Finset.mem_range.1 hi
      rw [pDigit_comp_eqGt_eq _ _ _ hi]
      exact keep i hi _ ((dependsOnRV_paired_field_absInfty D (isUniform_paired_pDigit_comp hE hi) (hδ i) v).mono (pr i))
    refine cone.box _ (line (admissibleWt_eqGt hγ j) v) _ (cone.smul _ _ ?_)
    rw [addOne_eq_ltWindow_eqGt hE OnePoint.infty]
    refine cone.box _ (line low _) _ (cone.bigSum fun i hi => keep i (Finset.mem_range.1 hi) _ ?_)
    exact ((D.eqv _ (low i)).dependsOnRV ((isUniform_paired_iff_isUniform.1 hE).1.comp (cardDiv_pDigit_zMod_pow (Finset.mem_range.1 hi)))).mono
      fun _ _ e => congrFun e 0
  have eq : eqGtEq5 p C (fun v => eqGtIncludeTheorem D η l γ E₁ E₂ v ⊞₂ ϱ • addOneAdd D η l j E₁ E₂) s =
      eqGtEqGtMulOne D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • addOneAdd D η l j E₁ E₂ := by
    rw [eqGt_eqGt_eq_gt h10 fun v _ => (field72 v).1, aux46]
  have sq : nrm (eqGtEqGtMulOne D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • addOneAdd D η l j E₁ E₂) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * logRatio η) + ∫ μ, (nrm_eqGt_eq_gt_of_exists C).choose μ (γ μ) ∂restrictIcoOne p := by
    have neImpImp : inner_ (eqGtEqGtMulOne D η l j γ C E₁ E₂ s) (addOneAdd D η l j E₁ E₂) = 0 := by
      rw [← aux46, inner__eq_inner_, inner__eqGt_eq_sum_mem_inner_ h10 fun v _ => (field72 v).1]
      exact Finset.sum_eq_zero fun v _ => (field72 v).2
    rw [nrm_pow_eq_nrm_pow_add_nrm, inner__smul_eq_mul_inner_2, neImpImp, x6, nrm_smul_eq_mul_nrm, mul_pow, nrm_addOne_pow_eq hE h, D.eq_restrictIco hp]
    push_cast
    ring
  obtain ⟨le, distFrobIterInv⟩ := nrm_eqGt_le_nrm opposite2 C aux25 imp2 s
  have h11 := pred_eqGt3 opposite2 aux25 s
  rw [eq] at le distFrobIterInv h11
  rw [← sq, eq70 (_ • _)]
  refine ⟨pow_le_pow_left₀ (zero_le_nrm _) le 2, fun ge h3 hs => ?_⟩
  have x7 := distFrobIterInv ((sq_le_sq₀ (zero_le_nrm _) (zero_le_nrm _)).1 ge) h3 hs
  refine ⟨x7, x7.inPolar opposite2 h11 (inPolar_smul_and_inPolar h10 x4 x5 inPolar (aux46 ▸ pred_eqGt3 h10 (fun v _ => (field72 v).1) s) _).1
    fun u hu => ?_⟩
  exact (pred_and_inner__eq opposite2 (h9.imp_right Struct4.Supported.existsSupported) (x3.imp_right Struct4.Supported.existsSupported) hu).imp_right And.left

end CoreLib.ModP
