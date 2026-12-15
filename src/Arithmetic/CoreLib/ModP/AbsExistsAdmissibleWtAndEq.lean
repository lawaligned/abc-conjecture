module

public import Arithmetic.CoreLib.ModP.BigSumUnivFinEqGt
public import Arithmetic.CoreLib.MetricCone.BigSumMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSGeneralPosition2
open MetricCone
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def ltWindowIndZeroDef (η l : ℝ) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowInd η l else 0
def oneSubSum (η : ℝ) (Λ : Finset ℝ) : ℝ → ℝ≥0 := 1 - ∑ l ∈ Λ, windowInd η l

theorem admissibleWt_zero : AdmissibleWt p 0 := AdmissibleWt.const 0
theorem admissibleWt_one : AdmissibleWt p 1 := AdmissibleWt.const 1
theorem admissibleWt_sum_mem {ι : Type} {s : Finset ι} {γ : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, AdmissibleWt p (γ i)) :
    AdmissibleWt p (∑ i ∈ s, γ i) := Finset.sum_induction γ _ (fun _ _ => AdmissibleWt.add) admissibleWt_zero h
theorem admissibleWt4 (l : ℝ) (j i : ℕ) : AdmissibleWt p (ltWindowIndZeroDef η l j i) := by
  unfold ltWindowIndZeroDef
  split_ifs
  exacts [admissibleWt_windowInd η l, admissibleWt_zero]
theorem admissibleWt_oneSub : AdmissibleWt p (oneSubSum η Λ) :=
  admissibleWt_one.aux36 (admissibleWt_sum_mem (p := p) fun l _ => admissibleWt_windowInd η l).1

theorem windowInd_mul_windowInd_eq_windowInd (l μ : ℝ) : windowInd η l μ * windowInd η l μ = windowInd η l μ := by
  by_cases hμ : μ ∈ window η l <;> simp [windowInd, hμ]
theorem windowInd_mul_oneSub_eq {l : ℝ} (hl : l ∈ Λ) (μ : ℝ) : windowInd η l μ * oneSubSum η Λ μ = 0 := by
  by_cases hμ : μ ∈ window η l
  · have : windowInd η l μ ≤ ∑ l ∈ Λ, windowInd η l μ :=
      Finset.single_le_sum (f := (windowInd η · μ)) (fun _ _ => zero_le) hl
    rw [windowInd, Set.indicator_of_mem hμ, Pi.one_apply] at this
    rw [oneSubSum, Pi.sub_apply, Finset.sum_apply, Pi.one_apply, tsub_eq_zero_of_le this, mul_zero]
  · rw [windowInd, Set.indicator_of_notMem hμ, zero_mul]

section Disjoint
variable (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperEnd η l ≤ lo η l')
include hd
theorem eq87 {l l' μ : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (hμ : μ ∈ window η l) (hμ' : μ ∈ window η l') : l = l' := by
  rcases lt_trichotomy l l' with h | h | h
  exacts [absurd ((hμ.2.trans_le (hd l hl l' hl' h)).trans hμ'.1) (lt_irrefl μ), h,
    absurd ((hμ'.2.trans_le (hd l' hl' l hl h)).trans hμ.1) (lt_irrefl μ)]
theorem windowInd_mul_windowInd_eq {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (e : l ≠ l') (μ : ℝ) : windowInd η l μ * windowInd η l' μ = 0 := by
  by_cases hμ : μ ∈ window η l
  · rw [windowInd, windowInd, Set.indicator_of_notMem fun hμ' => e (eq87 hd hl hl' hμ hμ'), mul_zero]
  · rw [windowInd, Set.indicator_of_notMem hμ, zero_mul]
theorem sum_mem_windowInd_add : ∑ l ∈ Λ, windowInd η l + oneSubSum η Λ = 1 := by
  funext μ
  rw [oneSubSum, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  refine add_tsub_cancel_of_le ?_
  by_cases hμ : ∃ l ∈ Λ, μ ∈ window η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    rw [Finset.sum_eq_single_of_mem (f := (windowInd η · μ)) l hl fun l' hl' e =>
      Set.indicator_of_notMem (fun hμ' => e (eq87 hd hl' hl hμ' hμ)) _]
    exact (Set.indicator_of_mem hμ _).le
  · rw [Finset.sum_eq_zero (f := (windowInd η · μ)) fun l hl =>
      Set.indicator_of_notMem (fun hμ' => hμ ⟨l, hl, hμ'⟩) _]
    exact zero_le
end Disjoint

theorem isUniform_fin_eq_gt_pDigit_comp {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → Omega → ZMod (p ^ n)}
    (hE : IsUniform fun ω α => E α ω) : IsUniform fun ω (q : σ × Fin n) => pDigit p q.2 (E q.1 ω) :=
  hE.comp (cardDiv ((Equiv.piCongrRight fun _ => Equiv.ofBijective _ (bijective_zMod_pow_fin_eq_gt_pDigit (p := p) n)).trans
    (Equiv.curry σ (Fin n) (ZMod p)).symm))

variable (D) in
def absExistsAdmissibleWtAndEq (E : Omega → ZMod (p ^ n)) : Set W.M.F := {y | ∃ γ, (∀ i, AdmissibleWt p (γ i)) ∧ y = fn244 D n γ E}

theorem eqGt_eq_gt_oneSub : eqGtOneSubSum D n η Λ = fn244 D n fun _ => oneSubSum η Λ := rfl
theorem eq261 {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i < n, γ i = γ' i) (E : Omega → ZMod (p ^ n)) :
    fn244 D n γ E = fn244 D n γ' E := bigSum_eq_bigSum4 fun i hi => by rw [h i (Finset.mem_range.1 hi)]

variable [W.IsDense] {E : Omega → ZMod (p ^ n)} (hE : IsUniform E)
include hE
theorem smul_eq_smul23 {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, AdmissibleWt p (γ i)) (c : ℝ≥0) :
    fn244 D n (c • γ) E = c • fn244 D n γ E := (add_eq_and_smul h h c hE).2.1
theorem zero_eq_zero19 : fn244 D n 0 E = 0 := by
  simpa using smul_eq_smul23 (D := D) hE (γ := 0) (fun _ => admissibleWt_zero) 0

theorem zeroMem_absExists2 : ZeroMemSmulGeZero (absExistsAdmissibleWtAndEq D E) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun i : Fin n => pDigit p i ∘ E)
    (hE.comp (cardDiv (Equiv.ofBijective _ (bijective_zMod_pow_fin_eq_gt_pDigit (p := p) n))))
  refine flat.zeroMem ⟨⟨0, fun _ => admissibleWt_zero, (zero_eq_zero19 hE).symm⟩, ?_, ?_⟩ ?_
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨c • γ, fun i => (hγ i).smul c, (smul_eq_smul23 hE hγ c).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun i => (hγ i).add (hγ' i), (add_eq_and_smul hγ hγ' 1 hE).1.symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact flat.bigSum_mem fun i hi => mem _ ⟨i, Finset.mem_range.1 hi⟩ (hγ i)

theorem bigSum_eq_gt_eq {ι : Type} (s : Finset ι) {γ : ι → ℕ → ℝ → ℝ≥0} (h : ∀ q i, AdmissibleWt p (γ q i)) :
    bigSum s (fun q => fn244 D n (γ q) E) = fn244 D n (∑ q ∈ s, γ q) E := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [bigSum_empty_eq_zero, Finset.sum_empty, zero_eq_zero19 hE]
  | insert a s ha ih =>
    rw [bigSum_insert_eq_bigSum (zeroMem_absExists2 hE) ha fun q _ => ⟨γ q, h q, rfl⟩, ih, Finset.sum_insert ha,
      (add_eq_and_smul (h a) (fun i => Finset.sum_apply i s γ ▸ admissibleWt_sum_mem fun q _ => h q i) 1 hE).1]

theorem inner__eq2 {l : ℝ} {j : ℕ} (hj : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, AdmissibleWt p (γ i)) :
    inner_ (fn244 D n (ltWindowIndZeroDef η l j) E) (fn244 D n γ E) =
      ∑ i ∈ Finset.range j, ∫ μ, ((windowInd η l μ * γ i μ : ℝ≥0) : ℝ) ∂D.m := by
  rw [(add_eq_and_smul (admissibleWt4 l j) hγ 1 hE).2.2, ← Finset.sum_subset (Finset.range_mono hj) fun i _ hi => by
    simp [ltWindowIndZeroDef, Finset.mem_range.not.1 hi]]
  exact Finset.sum_congr rfl fun i hi => by simp [ltWindowIndZeroDef, Finset.mem_range.1 hi]

omit hE in
theorem integral_windowInd_eq_logRatio_integral {l : ℝ} (h : Struct39 p η l) : ∫ μ, (windowInd η l μ : ℝ) ∂D.m = logRatio η := by
  rw [D.eq_restrictIco (le_trans (by norm_num) h.le20), h.integral_windowInd_eq_logRatio_integral.1]

theorem inner__ofRV_eq_mul {l : ℝ} (h : Struct39 p η l) {j : ℕ} (hj : j ≤ n) :
    inner_ (fn244 D n (ltWindowIndZeroDef η l j) E) (ofRV W E) = j * logRatio η := by
  rw [← eq_gt_one_eq_ofRV (D := D) hE, inner__eq2 hE hj fun _ => admissibleWt_one]
  simp [integral_windowInd_eq_logRatio_integral h]
theorem inner__ltWindow_eq_mul {l : ℝ} (h : Struct39 p η l) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    inner_ (fn244 D n (ltWindowIndZeroDef η l j) E) (fn244 D n (ltWindowIndZeroDef η l j') E) = j * logRatio η := by
  rw [inner__eq2 hE (hj.trans hj') (admissibleWt4 l j'), Finset.sum_congr rfl fun i hi => by
    rw [ltWindowIndZeroDef, ite_eq_left ((Finset.mem_range.1 hi).trans_le hj)]]
  simp only [windowInd_mul_windowInd_eq_windowInd, integral_windowInd_eq_logRatio_integral h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
theorem inner__eq_zero21 {l : ℝ} (hl : l ∈ Λ) {j : ℕ} (hj : j ≤ n) :
    inner_ (fn244 D n (ltWindowIndZeroDef η l j) E) (eqGtOneSubSum D n η Λ E) = 0 := by
  rw [eqGt_eq_gt_oneSub, inner__eq2 hE hj fun _ => admissibleWt_oneSub]
  simp [windowInd_mul_oneSub_eq hl]
theorem inner__eq_inner__inner_ (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperEnd η l ≤ lo η l') {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ)
    (e : l ≠ l') {j : ℕ} (hj : j ≤ n) (j' : ℕ) :
    inner_ (fn244 D n (ltWindowIndZeroDef η l j) E) (fn244 D n (ltWindowIndZeroDef η l' j') E) = 0 := by
  rw [inner__eq2 hE hj (admissibleWt4 l' j')]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold ltWindowIndZeroDef
  split_ifs <;> simp [windowInd_mul_windowInd_eq hd hl hl' e]

theorem bigSum_univ_eq_gt_ltWindow_eqGt_eq (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperEnd η l ≤ lo η l') :
    bigSum Finset.univ (fun l : Λ => fn244 D n (ltWindowIndZeroDef η l n) E) ⊞₂ eqGtOneSubSum D n η Λ E = ofRV W E := by
  rw [bigSum_eq_gt_eq hE _ fun (l : Λ) => admissibleWt4 l n, eqGt_eq_gt_oneSub, ← (add_eq_and_smul (fun i => Finset.sum_apply i _
    (fun l : Λ => ltWindowIndZeroDef η l n) ▸ admissibleWt_sum_mem fun l _ => admissibleWt4 l n i) (fun _ => admissibleWt_oneSub) 1 hE).1,
    ← eq_gt_one_eq_ofRV (D := D) hE]
  refine eq261 (fun i hi => ?_) E
  rw [Pi.add_apply, Finset.sum_apply, ← sum_mem_windowInd_add hd, ← Finset.sum_coe_sort Λ]
  simp only [ltWindowIndZeroDef, ite_eq_left hi]

end CoreLib.ModP.NSGeneralPosition2
