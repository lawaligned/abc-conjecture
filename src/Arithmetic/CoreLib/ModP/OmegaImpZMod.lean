module

public import Arithmetic.CoreLib.ModP.Lemmas11
public import Arithmetic.CoreLib.ModP.AuxEqCondProjSmul
import Arithmetic.CoreLib.ModP.TruncModEqTruncModIff

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p}

abbrev OmegaImpZMod (W : ModPSystem p) (j : ℕ) : Type := (Omega → ZMod (p ^ j)) → W.M.F
def bigSumRangeEq2 (W : ModPSystem p) (j : ℕ) : OmegaImpZMod W j := fun E => bigSum (Finset.range j) fun i => ofRV W (truncMod p i ∘ E)
def bigSumRangeEqGtOfRV (W : ModPSystem p) (j : ℕ) (B : Struct4) : OmegaImpZMod W j := fun E =>
  bigSum (Finset.range j) fun i => ofRV W (fun ω => (E ω).val / p ^ i) ⊞₂ B.sub6 W
def fn244 (D : ImpGeZeroImpOmega W) (j : ℕ) (γ : ℕ → ℝ → ℝ≥0) : OmegaImpZMod W j := fun E =>
  bigSum (Finset.range j) fun i => D.field118 (γ i) (pDigit p i ∘ E)
abbrev OmegaImpZMod.up {j : ℕ} (n : ℕ) (x : OmegaImpZMod W j) : OmegaImpZMod W n := fun E => x (truncMod p j ∘ E)
def ofRVPDigitZero {j : ℕ} (G : OmegaImpZMod W j) : OmegaImpZMod W (j + 1) := fun L => ofRV W (pDigit p 0 ∘ L) ⊞₂ G (divZModPow p j ∘ L)
variable (D : ImpGeZeroImpOmega W) (η l : ℝ)
def eqGtWindowInd (j : ℕ) : OmegaImpZMod W j := fn244 D j fun _ => windowInd η l
def eqGtOneSubWindowInd (j : ℕ) : OmegaImpZMod W j := fn244 D j fun _ => 1 - windowInd η l
def divZCompDef (j : ℕ) : OmegaImpZMod W (j + 1) := fun L => eqGtOneSubWindowInd D η l j (divZModPow p j ∘ L)
def ltSmulWindowInd (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) (i : ℕ) : ℝ → ℝ≥0 :=
  (if i < j then ϱ • windowInd η l else 0) + (if i = 0 then γ * (1 - windowInd η l) else 0) + if i = j then γ * windowInd η l else 0
def fn179 (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) : OmegaImpZMod W (j + 1) := fn244 D (j + 1) (ltSmulWindowInd η l j ϱ γ)

structure And3 (j : ℕ) (G : OmegaImpZMod W j) : Prop where
  eqvIsEqvIsEqvIs : EqvIsUniformImp G
  unit : ∀ (β : (ZMod (p ^ j))ˣ) E, IsUniform E → G (fun ω => β * E ω) = G E
  flat : Le G G
  imp2 : ∀ E, IsUniform E → Eq7 (bigSumRangeEq2 W j E) (G E) (eqGtWindowInd D η l j E)
  mass : ∀ E, IsUniform E → inner_ (ofRV W E) (G E) = j * logRatio η
  addOneOfRVP : Le (G.up (j + 1)) (ofRVPDigitZero G)

variable {D η l} [W.IsDense]
set_option linter.unusedSectionVars false
open NSAux16
private theorem range_subset_range2 {i j : ℕ} (h : i ∈ Finset.range j) : Finset.range i ⊆ Finset.range j :=
  Finset.range_subset_range.2 (Finset.mem_range.1 h).le
omit [W.IsDense] in
private theorem dependsOnRV_field {j i : ℕ} {E : Omega → ZMod (p ^ j)} (hE : IsUniform E) (hi : i < j) {γ : ℝ → ℝ≥0}
    (hγ : AdmissibleWt p γ) : DependsOnRV (pDigit p i ∘ E) (D.field118 γ (pDigit p i ∘ E)) := (D.eqv γ hγ).dependsOnRV (isUniform_pDigit_comp hE hi)
omit [W.IsDense] in
private theorem dependsOnRV_bigSum {j : ℕ} {E : Omega → ZMod (p ^ j)} (hE : IsUniform E) : DependsOnRV E (bigSumRangeEq2 W j E) :=
  (zeroZero_abs_dependsOnRV_and E).1.bigSum fun _ _ => (dependsOnRV_ofRV (hE.1.comp _)).mono (factorsThru _ E)

theorem pred_bigSum_of_opposite_bigSum {j : ℕ} {B : Struct4} {E : Omega → ZMod (p ^ j)} (hE : IsUniform E) (hB : B.Is E) :
    RFiltration.Opposite (bigSumRangeEq2 W j E) (bigSumRangeEqGtOfRV W j B E) ∧ (InPolar (bigSumRangeEq2 W j E) ∧ DependsOnRV E (bigSumRangeEq2 W j E)) ∧
      (InPolar (bigSumRangeEqGtOfRV W j B E) ∧ B.Supported (bigSumRangeEqGtOfRV W j B E)) ∧
      (∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, AdmissibleWt p (γ i)) → RFiltration.Pred64 (bigSumRangeEq2 W j E) (bigSumRangeEqGtOfRV W j B E) (fn244 D j γ E)) ∧
      ∀ y, B.Pred49 W y → RFiltration.Pred64 (bigSumRangeEq2 W j E) (bigSumRangeEqGtOfRV W j B E) y := by
  have eq53 := fun i (hi : i ∈ Finset.range j) => struct_of_eq_zero (W := W) hE hB (range_subset_range2 hi)
    (ofRV_truncMod_comp_eq (Finset.mem_range.1 hi).le) (congrArg (· ⊞₂ B.sub6 W) (ofRV_eq_gt_div (Finset.mem_range.1 hi).le))
  obtain ⟨opposite2, inPolar, inPolar2, pred5⟩ := struct_bigSum (Finset.range j) (fun i hi => (eq53 i hi).1)
    (fun i hi k hk => by
      obtain ⟨opposite2, -, -, digit, neg, -⟩ := eq53 i hi
      have mem := fun s => ofRV_zMod_mem hE (s := s) (zeroZero_abs_struct opposite2) fun a ha => digit a ha _ (dependsOnRV_ofRV (hE.1.comp _))
      rw [ofRV_truncMod_comp_eq (Finset.mem_range.1 hk).le, ofRV_eq_gt_div (Finset.mem_range.1 hk).le]
      exact ⟨mem _ (range_subset_range2 hk), Struct39.box opposite2 (mem _ Finset.sdiff_subset) neg⟩)
    (fun i hi => (eq53 i hi).2.1) fun i hi => (eq53 i hi).2.2.1
  have aux482 : RFiltration.Opposite (bigSumRangeEq2 W j E) (bigSumRangeEqGtOfRV W j B E) := opposite2
  refine ⟨opposite2, ⟨inPolar, dependsOnRV_bigSum hE⟩, ⟨inPolar2, (zeroZero_abs_supported_and B).1.bigSum fun i _ => (zeroZero_abs_supported_and B).1.box _ ?_ _ B.supported_top.2⟩,
    fun γ hγ => (aux482.eq_pred_iff _).2 (pred5 _ fun i hi => ?_),
    fun y hy => (aux482.eq_pred_iff _).2 (pred5 _ fun i hi => (eq53 i hi).2.2.2.2.2 y hy)⟩
  · have fn := factorsThru (fun x : ZMod (p ^ j) => x.val / p ^ i) E
    exact ((dependsOnRV_ofRV (hE.1.aux405 fn)).mono fn).on hB.ge
  · exact (zeroZero_abs_struct (eq53 i hi).1).bigSum fun a ha => (eq53 i hi).2.2.2.1 a (Finset.mem_range.1 ha) _
      (dependsOnRV_field hE (Finset.mem_range.1 ha) (hγ a))
theorem eqv_bigSum (j : ℕ) : Eqv (bigSumRangeEq2 W j) := fun g E hE => by
  rw [bigSumRangeEq2, smul_bigSum_eq_bigSum]
  exact bigSum_eq_bigSum4 fun i _ => smul_ofRV_eq_ofRV g (hE.1.comp _)

private theorem isUniform_pDigit_zero_comp_and_isUniform_divZ {j : ℕ} {L : Omega → ZMod (p ^ (j + 1))} (hL : IsUniform L) :
    IsUniform (pDigit p 0 ∘ L) ∧ IsUniform (divZModPow p j ∘ L) ∧ Indep (pDigit p 0 ∘ L) (divZModPow p j ∘ L) :=
  isUniform_paired_iff_isUniform.1 (isUniform_comp hL (bijective_zMod_pow_add_one_eq_gt j))
private theorem pDigit_comp_divZ_comp {j : ℕ} (i : ℕ) (L : Omega → ZMod (p ^ (j + 1))) :
    pDigit p i ∘ divZModPow p j ∘ L = pDigit p (i + 1) ∘ L := funext fun _ => pDigit_divZ_eq_pDigit i j _
omit [W.IsDense] in
private theorem ofRV_truncMod_add_one {i j : ℕ} (hi : i ≤ j) {L : Omega → ZMod (p ^ (j + 1))} (hL : IsUniform L) :
    ofRV W (truncMod p (i + 1) ∘ L) = ofRV W (pDigit p 0 ∘ L) ⊞₂ ofRV W (truncMod p i ∘ divZModPow p j ∘ L) := by
  rw [← (ofRV_paired_eq_ofRV ((isUniform_pDigit_zero_comp_and_isUniform_divZ hL).2.2.mono (fun _ _ e => e) (factorsThru _ _))).1]
  refine ofRV_eq_ofRV3 (fun _ _ e => (truncMod_eq_truncMod_iff2 (by omega)).2 fun a ha => ?_) fun _ _ e => ?_
  · rcases a with _ | a
    · exact congrArg Prod.fst e
    · simpa only [Function.comp, pDigit_divZ_eq_pDigit] using (truncMod_eq_truncMod_iff2 hi).1 (congrArg Prod.snd e) a (by omega)
  · have e := (truncMod_eq_truncMod_iff2 (by omega)).1 e
    exact Prod.ext (e 0 (by omega)) ((truncMod_eq_truncMod_iff2 hi).2 fun a ha => by
      simpa only [Function.comp, pDigit_divZ_eq_pDigit] using e (a + 1) (by omega))
omit [W.IsDense] in
private theorem ofRV_ofRV_ofRV {j : ℕ} {L : Omega → ZMod (p ^ (j + 1))} (hL : IsUniform L) :
    ofRV W L = ofRV W (pDigit p 0 ∘ L) ⊞₂ ofRV W (divZModPow p j ∘ L) := by
  simpa only [Function.comp_def, truncMod_eq2] using ofRV_truncMod_add_one (W := W) le_rfl hL

theorem bigSum_add_one_eq {j : ℕ} {L : Omega → ZMod (p ^ (j + 1))} (hL : IsUniform L) :
    bigSumRangeEq2 W (j + 1) L = (j : ℝ≥0) • ofRV W (pDigit p 0 ∘ L) ⊞₂ bigSumRangeEq2 W j (divZModPow p j ∘ L) ∧
    bigSumRangeEq2 W (j + 1) L = bigSumRangeEq2 W j (truncMod p j ∘ L) ⊞₂ ofRV W (truncMod p j ∘ L) := by
  obtain ⟨𝒦, flat, digit⟩ := zeroMem_and_lt_ofRV (W := W) hL
  have low : ∀ i < j + 1, ofRV W (truncMod p i ∘ L) ∈ 𝒦 := fun i hi =>
    ofRV_truncMod_comp_eq (W := W) (E := L) hi.le ▸ ofRV_zMod_mem hL (zeroZero2 flat) digit (Finset.range_subset_range.2 hi.le)
  have high : ∀ i ∈ Finset.range j, ofRV W (truncMod p i ∘ divZModPow p j ∘ L) ∈ 𝒦 := fun i hi => by
    rw [ofRV_truncMod_comp_eq (Finset.mem_range.1 hi).le]
    exact ofRV_zMod_mem (isUniform_pDigit_zero_comp_and_isUniform_divZ hL).2.1 (zeroZero2 flat)
      (fun a ha => pDigit_comp_divZ_comp a L ▸ digit (a + 1) (by omega)) (range_subset_range2 hi)
  constructor
  · rw [bigSumRangeEq2, bigSum_range_add_one flat low, ofRV_truncMod_comp_eq (Nat.zero_le _), Finset.range_zero, ofRV_zMod_empty_eq, zero_eq10,
      bigSum_eq_bigSum4 fun i hi => ofRV_truncMod_add_one (Finset.mem_range.1 hi).le hL,
      bigSum_eq_bigSum_eq_gt flat (fun _ _ => digit 0 (by omega)) high, bigSum_eq_gt_eq_card_ge_zero flat (digit 0 (by omega)), Finset.card_range]
    rfl
  · rw [bigSumRangeEq2, bigSum_range_add_one_eq_bigSum_range flat low]
    refine congrArg (· ⊞₂ _) (bigSum_eq_bigSum4 fun i hi => congrArg _ (funext fun ω => ?_))
    exact (truncMod_eq_truncMod (Finset.mem_range.1 hi).le j.le_succ _).symm

private theorem zeroMem_and_admissibleWt_imp (D : ImpGeZeroImpOmega W) {j : ℕ} {E : Omega → ZMod (p ^ j)} (hE : IsUniform E) :
    ∃ 𝒦 : Set W.M.F, ZeroMemSmulGeZero 𝒦 ∧ (∀ γ, AdmissibleWt p γ → ∀ i < j, D.field118 γ (pDigit p i ∘ E) ∈ 𝒦) ∧ ∀ x ∈ 𝒦, InPolar x :=
  let ⟨𝒦, flat, mem, inPolar, _⟩ := D.flat (isUniform_fin_eq_gt_pDigit_comp hE)
  ⟨𝒦, flat, fun γ hγ i hi => mem γ ⟨i, hi⟩ hγ, fun x hx => (inPolar x hx).1⟩

theorem eqvIs4 {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, AdmissibleWt p (γ i)) : EqvIsUniformImp (fn244 D j γ) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · rw [fn244, smul_bigSum_eq_bigSum]
    exact bigSum_eq_bigSum4 fun i hi => D.eqv _ (h i) g _ (isUniform_pDigit_comp hE (Finset.mem_range.1 hi))
  · obtain ⟨𝒦, flat, mem, inPolar⟩ := zeroMem_and_admissibleWt_imp D hE
    exact inPolar _ ((zeroZero2 flat).bigSum fun i hi => mem _ (h i) i (Finset.mem_range.1 hi))
theorem add_eq_and_smul {j : ℕ} {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i, AdmissibleWt p (γ i)) (h' : ∀ i, AdmissibleWt p (γ' i)) (c : ℝ≥0)
    {E : Omega → ZMod (p ^ j)} (hE : IsUniform E) : fn244 D j (γ + γ') E = fn244 D j γ E ⊞₂ fn244 D j γ' E ∧
      fn244 D j (c • γ) E = c • fn244 D j γ E ∧
      inner_ (fn244 D j γ E) (fn244 D j γ' E) = ∑ i ∈ Finset.range j, ∫ μ, (γ i μ * γ' i μ : ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := zeroMem_and_admissibleWt_imp D hE
  have m := fun i (hi : i ∈ Finset.range j) => mem _ (h i) i (Finset.mem_range.1 hi)
  have m' := fun i (hi : i ∈ Finset.range j) => mem _ (h' i) i (Finset.mem_range.1 hi)
  have u := fun i (hi : i ∈ Finset.range j) => isUniform_pDigit_comp hE (Finset.mem_range.1 hi)
  unfold fn244
  refine ⟨?_, ?_, ?_⟩
  · rw [← bigSum_eq_bigSum_eq_gt flat m m']
    exact bigSum_eq_bigSum4 fun i hi => D.add (h i) (h' i) (u i hi)
  · rw [smul_bigSum_eq_bigSum_eq_gt_smul]
    exact bigSum_eq_bigSum4 fun i hi => D.smul (h i) (u i hi) c
  · rw [inner__bigSum_eq_sum flat ((zeroZero2 flat).bigSum m) m']
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner__eq_inner_, inner__bigSum_eq_sum flat (m' i hi) m, Finset.sum_eq_single_of_mem i hi, inner__eq_inner_, D.inner__eq (h i) (h' i) (u i hi)]
    intro k hk hki
    exact inner__eq_zero8 (indep_pDigit_comp_pDigit hE (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) hki.symm)
      ((D.eqvIsEqvIsEqvIs (h' i)).inPolar _ (u i hi)) ((D.eqv _ (h' i)).dependsOnRV (u i hi)) ((D.eqv _ (h k)).dependsOnRV (u k hk))
theorem eq_gt_one_eq_ofRV {j : ℕ} {E : Omega → ZMod (p ^ j)} (hE : IsUniform E) : fn244 D j (fun _ => 1) E = ofRV W E := by
  obtain ⟨𝒦, flat, digit⟩ := zeroMem_and_lt_ofRV (W := W) hE
  rw [ofRV_eq_ofRV_zMod, ofRV_zMod_eq_bigSum hE flat digit subset_rfl]
  exact bigSum_eq_bigSum4 fun i hi => D.one _ (isUniform_pDigit_comp hE (Finset.mem_range.1 hi))
theorem eq_gt_lt_zero {j n : ℕ} (h : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, AdmissibleWt p (γ i)) {E : Omega → ZMod (p ^ n)}
    (hE : IsUniform E) : (fn244 D j γ).up n E = fn244 D n (fun i => if i < j then γ i else 0) E := by
  obtain ⟨𝒦, flat, mem, -⟩ := zeroMem_and_admissibleWt_imp D hE
  unfold OmegaImpZMod.up fn244
  beta_reduce
  rw [bigSum_range_eq_bigSum flat h (fun i hi => by rw [ite_eq_left hi]; exact mem _ (hγ i) i (hi.trans_le h))
    fun i hi hi' => by rw [ite_eq_right hi.not_gt, D.trivObj (isUniform_pDigit_comp hE hi')]]
  refine bigSum_eq_bigSum4 fun i hi => ?_
  rw [ite_eq_left (Finset.mem_range.1 hi)]
  exact congrArg _ (funext fun ω => pDigit_truncMod_eq_pDigit (Finset.mem_range.1 hi) h _)
private theorem add_one_eq_field {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, AdmissibleWt p (γ i)) {L : Omega → ZMod (p ^ (j + 1))}
    (hL : IsUniform L) : fn244 D (j + 1) γ L =
      D.field118 (γ 0) (pDigit p 0 ∘ L) ⊞₂ fn244 D j (fun i => γ (i + 1)) (divZModPow p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := zeroMem_and_admissibleWt_imp D hL
  unfold fn244
  simp only [pDigit_comp_divZ_comp]
  exact bigSum_range_add_one flat fun i hi => mem _ (hγ i) i hi
theorem aux486 {j n : ℕ} (h : j ≤ n) {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) {x x' : W.M.F}
    (hx : DependsOnRV (truncMod p j ∘ E) x) (hx' : DependsOnRV (truncMod p j ∘ E) x') (hn : Eq7 (bigSumRangeEq2 W j (truncMod p j ∘ E)) x x') :
    Eq7 (bigSumRangeEq2 W n E) x x' := by
  induction n, h using Nat.le_induction with
  | base => simpa only [Function.comp_def, truncMod_eq2] using hn
  | succ n h ih =>
    have i1 : IsUniform (truncMod p n ∘ E) := hE.comp (cardDiv_truncMod_zMod_pow n.le_succ)
    have e : truncMod p j ∘ E = truncMod p j ∘ truncMod p n ∘ E := funext fun ω => (truncMod_eq_truncMod h n.le_succ _).symm
    rw [e] at hx hx' hn
    obtain ⟨B, hB⟩ := aux324 i1
    have pred5 : ∀ {y : W.M.F}, DependsOnRV (truncMod p n ∘ E) y → RFiltration.Pred64 (B.top W) (B.sub6 W) y := fun hy =>
      Struct4.pred_top_sub2 (hy.on hB.ge)
    rw [(bigSum_add_one_eq hE).2, ← hB.top]
    exact aux395 (ih i1 hx hx' hn) B.opposite2 B.opposite2 (pred5 (hx.mono (factorsThru _ _))) (pred5 (dependsOnRV_bigSum i1))
      (pred5 (hx'.mono (factorsThru _ _))) (pred5 (dependsOnRV_bigSum i1))
theorem Eq7.pDigit {j : ℕ} {E : Omega → ZMod (p ^ j)} (hE : IsUniform E) (hp : 3 ≤ p) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, AdmissibleWt p (γ i)) {x : W.M.F} (h : Eq7 (bigSumRangeEq2 W j E) x (fn244 D j γ E)) :
    (∀ t : ℝ≥0, InPolar (x ⊞₂ t • bigSumRangeEq2 W j E)) ∧ Pred42 x := by
  obtain ⟨B, hB⟩ := aux324 hE
  obtain ⟨opposite2, n, n', pred5, -⟩ := pred_bigSum_of_opposite_bigSum (D := D) hE hB
  refine ⟨Eq7.inPolar opposite2 (pred5 γ hγ) h ((eqvIs4 hγ).inPolar E hE) fun q hq => ?_, ?_⟩
  · exact (pred_and_inner__eq opposite2 ⟨n.1, n.2.existsSupported hE.1⟩ ⟨n'.1, n'.2.existsSupported⟩ hq).imp_right And.left
  · obtain ⟨𝒦, flat, mem, -⟩ := zeroMem_and_admissibleWt_imp D hE
    have sub := D.pred_pred_pred_pred hp (isUniform_fin_eq_gt_pDigit_comp hE) (fun i => γ i) fun i => hγ i
    rw [← bigSum_range_eq_bigSum_univ_fin_eq flat fun i hi => mem _ (hγ i) i hi] at sub
    rw [Pred42, h.lawOn.1, h.lawOn.2.1]
    exact sub

omit [Fact p.Prime] in
private theorem windowInd_eq_zero_or_windowInd_eq_one (η l μ : ℝ) : windowInd η l μ = 0 ∨ windowInd η l μ = 1 := by
  by_cases h : μ ∈ window η l <;> simp [windowInd, h]
private theorem admissibleWt_one : AdmissibleWt p 1 := AdmissibleWt.const 1
private theorem admissibleWt_one_sub_windowInd2 (η l : ℝ) : AdmissibleWt p (1 - windowInd η l) := admissibleWt_one.aux36 (admissibleWt_windowInd (p := p) η l).1
private theorem windowInd_add_one_sub (η l : ℝ) : windowInd η l + (1 - windowInd η l) = 1 :=
  funext fun μ => by rcases windowInd_eq_zero_or_windowInd_eq_one η l μ with h | h <;> simp [h]
theorem admissibleWt_ltSmul {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : AdmissibleWt p γ) (i : ℕ) : AdmissibleWt p (ltSmulWindowInd η l j ϱ γ i) := by
  have ite : ∀ (c : Prop) [Decidable c] {γ : ℝ → ℝ≥0}, AdmissibleWt p γ → AdmissibleWt p (if c then γ else 0) := fun c _ γ h => by
    split_ifs
    exacts [h, AdmissibleWt.const 0]
  exact ((ite _ ((admissibleWt_windowInd η l).smul ϱ)).add (ite _ (hγ.mul (admissibleWt_one_sub_windowInd2 η l)))).add
    (ite _ (hγ.mul (admissibleWt_windowInd η l)))
private theorem integrable_eq_gt (D : ImpGeZeroImpOmega W) {γ : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ) :
    Integrable (fun μ => (γ μ : ℝ)) D.m := by
  obtain ⟨fin, supp, -⟩ := D.isFiniteMeasure_and_ico_one
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae D.m from supp] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
private theorem integrable_eq_gt_mul2 (D : ImpGeZeroImpOmega W) {γ γ' : ℝ → ℝ≥0} (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) D.m := integrable_eq_gt D (hγ.mul hγ')
private theorem sum_mem_range_add_one_ltSmul_mul (j : ℕ) (ϱ arg38 : ℝ≥0) (γ γ' : ℝ → ℝ≥0) (μ : ℝ) :
    ∑ i ∈ Finset.range (j + 1), (ltSmulWindowInd η l j ϱ γ i μ * ltSmulWindowInd η l j arg38 γ' i μ : ℝ) =
      ϱ * arg38 * (j * windowInd η l μ) + γ μ * γ' μ := by
  rcases windowInd_eq_zero_or_windowInd_eq_one η l μ with h | h
  · rw [Finset.sum_eq_single_of_mem 0 (by simp) fun i _ hi => by simp [ltSmulWindowInd, ite_apply, h, hi]]
    simp [ltSmulWindowInd, ite_apply, h]
  · rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun _ => (ϱ * arg38 : ℝ)) fun i hi => by
      simp [ltSmulWindowInd, ite_apply, h, Finset.mem_range.1 hi, (Finset.mem_range.1 hi).ne]]
    simp [ltSmulWindowInd, ite_apply, h, mul_comm]
omit [Fact p.Prime] in
private theorem Struct39.aux17 (h : Struct39 p η l) : 3 ≤ p := le_trans (by norm_num) h.le20
theorem inner__eq_mul_logRatio (h : Struct39 p η l) {j : ℕ} {ϱ arg38 : ℝ≥0} {γ γ'} (hγ : AdmissibleWt p γ) (hγ' : AdmissibleWt p γ')
    {L : Omega → ZMod (p ^ (j + 1))} (hL : IsUniform L) : inner_ (fn179 D η l j ϱ γ L) (fn179 D η l j arg38 γ' L) =
      ϱ * arg38 * (j * logRatio η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂restrictIcoOne p := by
  rw [fn179, fn179, (add_eq_and_smul (admissibleWt_ltSmul hγ) (admissibleWt_ltSmul hγ') 0 hL).2.2, ← integral_finsetSum _ fun i _ =>
    integrable_eq_gt_mul2 D (admissibleWt_ltSmul hγ i) (admissibleWt_ltSmul hγ' i)]
  simp only [sum_mem_range_add_one_ltSmul_mul]
  rw [integral_add (((integrable_eq_gt D (admissibleWt_windowInd η l)).const_mul _).const_mul _) (integrable_eq_gt_mul2 D hγ hγ'),
    integral_const_mul, integral_const_mul, D.eq_restrictIco h.aux17, h.integral_windowInd_eq_logRatio_integral.1]

section Sec43
variable {j : ℕ} {E : Omega → ZMod (p ^ j)}
private theorem eqvIs_eqGt2 : EqvIsUniformImp (eqGtWindowInd D η l j) := eqvIs4 fun _ => admissibleWt_windowInd η l
private theorem eqvIs_eqGt : EqvIsUniformImp (eqGtOneSubWindowInd D η l j) := eqvIs4 fun _ => admissibleWt_one_sub_windowInd2 η l
private theorem eqGt_eq_ofRV (hE : IsUniform E) : eqGtWindowInd D η l j E ⊞₂ eqGtOneSubWindowInd D η l j E = ofRV W E := by
  rw [← eq_gt_one_eq_ofRV (D := D) hE, ← windowInd_add_one_sub η l]
  exact (add_eq_and_smul (fun _ => admissibleWt_windowInd η l) (fun _ => admissibleWt_one_sub_windowInd2 η l) 0 hE).1.symm
private theorem inner__eqGt_eq_zero2 (hE : IsUniform E) : inner_ (eqGtWindowInd D η l j E) (eqGtOneSubWindowInd D η l j E) = 0 := by
  rw [eqGtWindowInd, eqGtOneSubWindowInd, (add_eq_and_smul (fun _ => admissibleWt_windowInd η l) (fun _ => admissibleWt_one_sub_windowInd2 η l) 0 hE).2.2]
  refine Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  rcases windowInd_eq_zero_or_windowInd_eq_one η l μ with h | h <;> simp [h]
private theorem nrm_eqGt_pow_eq_mul_logRatio (h : Struct39 p η l) (hE : IsUniform E) : nrm (eqGtWindowInd D η l j E) ^ 2 = j * logRatio η := by
  have sq : ∀ μ, (windowInd η l μ * windowInd η l μ : ℝ) = windowInd η l μ := fun μ => by
    rcases windowInd_eq_zero_or_windowInd_eq_one η l μ with h | h <;> simp [h]
  rw [← inner__eq_nrm_pow2, eqGtWindowInd, (add_eq_and_smul (fun _ => admissibleWt_windowInd η l) (fun _ => admissibleWt_windowInd η l) 0 hE).2.2]
  simp [sq, D.eq_restrictIco h.aux17, h.integral_windowInd_eq_logRatio_integral.1]
private theorem inner__ofRV_eqGt_eq (hE : IsUniform E) : inner_ (ofRV W E) (eqGtOneSubWindowInd D η l j E) = nrm (eqGtOneSubWindowInd D η l j E) ^ 2 := by
  have compl := fun _ : ℕ => admissibleWt_one_sub_windowInd2 (p := p) η l
  rw [← inner__eq_nrm_pow2, ← eq_gt_one_eq_ofRV (D := D) hE, eqGtOneSubWindowInd, (add_eq_and_smul (fun _ => admissibleWt_one) compl 0 hE).2.2,
    (add_eq_and_smul compl compl 0 hE).2.2]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun μ => ?_)
  rcases windowInd_eq_zero_or_windowInd_eq_one η l μ with h | h <;> simp [h]
end Sec43

section F
variable {j : ℕ} {A A' : OmegaImpZMod W j}
private theorem eqvIs_ofRVP (hA : EqvIsUniformImp A) : EqvIsUniformImp (ofRVPDigitZero A) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := isUniform_pDigit_zero_comp_and_isUniform_divZ hL
  · rw [ofRVPDigitZero, smulEqSmul, smul_ofRV_eq_ofRV g e.1, hA.eqv g _ L₁]
    rfl
  · exact (projAbs_eq_projAbs_and ind (inPolar_ofRV3 e.1) (dependsOnRV_ofRV e.1) (hA.eqv.dependsOnRV L₁)).2 (hA.inPolar _ L₁)
omit [W.IsDense] in
private theorem ofRVP_add_one_eq {n : ℕ} (h : j ≤ n) (A : OmegaImpZMod W j) : (ofRVPDigitZero A).up (n + 1) = ofRVPDigitZero (A.up n) := funext fun L => by
  have e₁ : pDigit p 0 ∘ truncMod p (j + 1) ∘ L = pDigit p 0 ∘ L := funext fun ω => pDigit_truncMod_eq_pDigit (by omega) (by omega) _
  have e₂ : divZModPow p j ∘ truncMod p (j + 1) ∘ L = truncMod p j ∘ divZModPow p n ∘ L := funext fun ω => (truncMod_divZ_eq_divZ h _).symm
  simp only [OmegaImpZMod.up, ofRVPDigitZero, e₁, e₂]
private theorem ofRV_pDigit_zero_comp {L L' : Omega → ZMod (p ^ (j + 1))} (hL : IsUniform (paired L L')) {x y : W.M.F}
    (hx : DependsOnRV (divZModPow p j ∘ L) x) (hy : DependsOnRV (divZModPow p j ∘ L') y) :
    (ofRV W (pDigit p 0 ∘ L) ⊞₂ x) ⊞₂ (ofRV W (pDigit p 0 ∘ L') ⊞₂ y) = ofRV W (paired (pDigit p 0 ∘ L) (pDigit p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    ofRV W (paired (pDigit p 0 ∘ L) (pDigit p 0 ∘ L')) ⊞₂ (x ⊞₂ y) = (ofRV W (paired (pDigit p 0 ∘ L) (pDigit p 0 ∘ L')) ⊞₂ x) ⊞₂ y ∧
    IsUniform (paired (divZModPow p j ∘ L) (divZModPow p j ∘ L')) ∧
    Indep (paired (pDigit p 0 ∘ L) (pDigit p 0 ∘ L')) (paired (divZModPow p j ∘ L) (divZModPow p j ∘ L')) := by
  have all : IsUniform (paired (paired (pDigit p 0 ∘ L) (pDigit p 0 ∘ L')) (paired (divZModPow p j ∘ L) (divZModPow p j ∘ L'))) :=
    (isUniform_comp hL ((bijective_zMod_pow_add_one_eq_gt j).prodMap (bijective_zMod_pow_add_one_eq_gt j))).comp
      (cardDiv (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨low, high, ind⟩ := isUniform_paired_iff_isUniform.1 all
  obtain ⟨e, e', h6⟩ := isUniform_paired_iff_isUniform.1 low
  have hx := hx.mono (factorsThru_paired3 _ (divZModPow p j ∘ L'))
  have hy := hy.mono (factorsThru_paired (divZModPow p j ∘ L) _)
  refine ⟨?_, (dist_eq_dist_and_eq ind (inPolar_ofRV3 low.1) (dependsOnRV_ofRV low.1) hx hy).2, high, ind⟩
  rw [(ofRV_paired_eq_ofRV h6).1]
  exact (dist_pow_eq_dist4 ind (inPolar_ofRV3 e.1) (inPolar_ofRV3 e'.1) ((ofRV_paired_eq_ofRV (W := W) h6).1 ▸ inPolar_ofRV3 low.1)
    ((dependsOnRV_ofRV e.1).mono (factorsThru_paired3 _ _)) ((dependsOnRV_ofRV e'.1).mono (factorsThru_paired _ _)) hx hy).2.2
private theorem ofRVP (hA : Eqv A) (hF : Le A (ofRV W)) (hA' : Eqv A') (h : Le A A') : Le (ofRVPDigitZero A) (ofRVPDigitZero A') := by
  intro L L' hL
  obtain ⟨κ, hκ⟩ := zMod_pow_zMod_pow (p := p) j
  have hS := isUniform_paired_eq_gt_add2 hL
  have high := fun {M : Omega → ZMod (p ^ (j + 1))} (hM : IsUniform (paired M L')) =>
    isUniform_paired_iff_isUniform.1 (isUniform_paired_comp hM (cardDiv_divZ j) (cardDiv_divZ j))
  have fix' := hA'.dependsOnRV (high hL).2.1
  obtain ⟨s₁, s₂, -, -⟩ := ofRV_pDigit_zero_comp hS (hA.dependsOnRV (high hS).1) fix'
  obtain ⟨t₁, -, u, ind⟩ := ofRV_pDigit_zero_comp hL (hA.dependsOnRV (high hL).1) fix'
  have sum := (isUniform_paired_iff_isUniform.1 (isUniform_paired_eq_gt_add2 u)).1
  have fn : FactorsThru (fun ω => (divZModPow p j ∘ L) ω + (divZModPow p j ∘ L') ω) (paired (divZModPow p j ∘ L) (divZModPow p j ∘ L')) :=
    factorsThru (fun c : _ × _ => c.1 + c.2) _
  have low : ofRV W (paired (pDigit p 0 ∘ fun ω => L ω + L' ω) (pDigit p 0 ∘ L')) = ofRV W (paired (pDigit p 0 ∘ L) (pDigit p 0 ∘ L')) := by
    refine ofRV_eq_ofRV3 (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Prod.mk.injEq, Function.comp, pDigit_zero_add_eq] at e ⊢
    exacts [⟨by rw [e.1, e.2], e.2⟩, ⟨add_right_cancel (e.2 ▸ e.1), e.2⟩]
  have carry := ofRV_eq_gt_add hA hF sum (ind.symm.mono fn fun _ _ e => e) fun c => κ c.1 c.2
  have loc := ind.1
  rw [ofRVPDigitZero, ofRVPDigitZero, ofRVPDigitZero, s₁, s₂, t₁, low, ← h _ _ u, (dist_eq_dist_and_eq ind (inPolar_ofRV3 loc) (dependsOnRV_ofRV loc)
    ((hA.dependsOnRV sum).mono fn) (fix'.mono (factorsThru_paired _ _))).2, ← carry]
  simp only [Function.comp_def, hκ]
end F

set_option linter.unusedVariables false in
theorem and_zero_eq_gt (h : Struct39 p η l) : And3 D η l 0 fun _ => 0 where
  eqvIsEqvIsEqvIs := ⟨fun g _ _ => smul_zero_eq_zero3 g, fun _ _ => inPolar_zero⟩
  unit _ _ _ := rfl
  flat _ _ _ := rfl
  imp2 _ _ := aux449 (t := 0) (congrArg (· ⊞₂ _) (bigSum_empty_eq_zero _).symm)
  mass _ _ := by simp
  addOneOfRVP _ _ _ := rfl
namespace And3
variable (h : Struct39 p η l) {j : ℕ} {G : OmegaImpZMod W j} (hG : And3 D η l j G)
include h hG
theorem nrm_pow_eq {E} (hE : IsUniform E) : nrm (G E) ^ 2 = j * logRatio η := by rw [(hG.imp2 E hE).lawOn.2.1, nrm_eqGt_pow_eq_mul_logRatio h hE]
theorem aux169 {E} (hE : IsUniform E) : G E ⊞₂ eqGtOneSubWindowInd D η l j E = ofRV W E ∧ inner_ (G E) (eqGtOneSubWindowInd D η l j E) = 0 := by
  obtain ⟨B, hB⟩ := aux324 hE
  obtain ⟨opposite2, -, -, pred5, -⟩ := pred_bigSum_of_opposite_bigSum (D := D) hE hB
  have le := inner__le_inner__add_iInf_mul_nrm (x := G E) opposite2 (pred5 _ fun _ => admissibleWt_windowInd η l) (pred5 _ fun _ => admissibleWt_one_sub_windowInd2 η l)
  change inner_ (G E) (eqGtOneSubWindowInd D η l j E) ≤ inner_ (eqGtWindowInd D η l j E) (eqGtOneSubWindowInd D η l j E) + iInfGeZero _ _ (eqGtWindowInd D η l j E) * _ at le
  rw [hG.imp2 E hE, zero_mul, add_zero, inner__eqGt_eq_zero2 hE] at le
  have top := nrm_pow_eq_nrm_pow_add_nrm (eqGtWindowInd D η l j E) (eqGtOneSubWindowInd D η l j E)
  rw [eqGt_eq_ofRV hE, inner__eqGt_eq_zero2 hE, nrm_eqGt_pow_eq_mul_logRatio h hE] at top
  have sq := dist_pow_eq_pow_add (ofRV W E) (G E ⊞₂ eqGtOneSubWindowInd D η l j E)
  rw [inner__eq_inner__add_inner_3 hE (hG.eqvIsEqvIsEqvIs.eqv.dependsOnRV hE) (eqvIs_eqGt.eqv.dependsOnRV hE), nrm_pow_eq_nrm_pow_add_nrm, hG.nrm_pow_eq h hE, hG.mass E hE, inner__ofRV_eqGt_eq hE,
    top] at sq
  have nonneg := sq_nonneg (dist (ofRV W E) (G E ⊞₂ eqGtOneSubWindowInd D η l j E))
  exact ⟨(dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))).symm, by linarith⟩
theorem ofRV4 : Le G (ofRV W) :=
  aux250 (aux444 hG.eqvIsEqvIsEqvIs hG.eqvIsEqvIsEqvIs.eqv eqvIs_eqGt.eqv hG.flat) (fun _ _ => rfl) fun _ hE => (hG.aux169 h hE).1
theorem bigSum_eq_gt_lt {n : ℕ} (hn : j ≤ n) : EqvIsUniformImp (G.up n) ∧ Le (G.up n) (G.up n) ∧ Le (G.up n) (ofRV W) ∧
    (∀ (β : (ZMod (p ^ n))ˣ) E, IsUniform E → G.up n (fun ω => β * E ω) = G.up n E) ∧
    (∀ E, IsUniform E → inner_ (ofRV W E) (G.up n E) = j * logRatio η) ∧
    ∀ E, IsUniform E → Eq7 (bigSumRangeEq2 W n E) (G.up n E) (fn244 D n (fun i => if i < j then windowInd η l else 0) E) := by
  have low := fun {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) => hE.comp (cardDiv_truncMod_zMod_pow hn)
  refine ⟨eqvIs_eq_gt_comp hG.eqvIsEqvIsEqvIs (cardDiv_truncMod_zMod_pow hn), eq_gt_comp_eq_gt_comp hG.flat (cardDiv_truncMod_zMod_pow hn) (truncMod_add_eq_truncMod hn), fun E E' hE => ?_,
    fun β E hE => ?_, fun E hE => ?_, fun E hE => ?_⟩
  · obtain ⟨u, -, ind⟩ := isUniform_paired_iff_isUniform.1 hE
    have := ofRV_eq_gt_add hG.eqvIsEqvIsEqvIs.eqv (hG.ofRV4 h) (low u) (ind.mono (factorsThru _ _) fun _ _ e => e) (truncMod p j)
    rw [eq70, eq70 (G.up n E)]
    simpa only [OmegaImpZMod.up, Function.comp_def, truncMod_add_eq_truncMod hn] using this
  · obtain ⟨β', hβ⟩ := isUnit_truncMod hn β.isUnit
    simpa only [OmegaImpZMod.up, Function.comp_def, truncMod_mul_eq_truncMod hn, hβ] using hG.unit β' _ (low hE)
  · obtain ⟨B, hB⟩ := aux324 hE
    obtain ⟨B₁, B₂, split, h₁, h₂⟩ := struct_and_zMod_and hE hB (Finset.range_subset_range.2 hn)
    obtain ⟨u, u', ind⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_zMod_range hE (Finset.range_subset_range.2 hn))
    have fix : DependsOnRV (zMod p (Finset.range j) E) (G.up n E) := (hG.eqvIsEqvIsEqvIs.eqv.dependsOnRV (low hE)).mono
      (factorsThru_zMod fun _ _ e => (truncMod_eq_truncMod_iff2 hn).2 (by simpa using e))
    rw [← hB.top, split.fn156.1, h₁.top, h₂.top, eq70, inner__eq_inner_5 ind.symm (inPolar_ofRV3 u'.1) (dependsOnRV_ofRV u'.1)
      (dependsOnRV_ofRV u.1) fix, ← ofRV_truncMod_comp_eq hn, hG.mass _ (low hE)]
  · rw [← eq_gt_lt_zero hn (fun _ => admissibleWt_windowInd η l) hE]
    exact aux486 hn hE (hG.eqvIsEqvIsEqvIs.eqv.dependsOnRV (low hE)) (eqvIs_eqGt2.eqv.dependsOnRV (low hE)) (hG.imp2 _ (low hE))
theorem eqvIs : EqvIsUniformImp (ofRVPDigitZero G) := eqvIs_ofRVP hG.eqvIsEqvIsEqvIs
theorem ofRVP_divZ_eq_ofRV {L} (hL : IsUniform L) : ofRVPDigitZero G L ⊞₂ divZCompDef D η l j L = ofRV W L := by
  obtain ⟨e, L₁, ind⟩ := isUniform_pDigit_zero_comp_and_isUniform_divZ hL
  rw [ofRVPDigitZero, divZCompDef, ← (dist_eq_dist_and_eq ind (inPolar_ofRV3 e.1) (dependsOnRV_ofRV e.1) (hG.eqvIsEqvIsEqvIs.eqv.dependsOnRV L₁) (eqvIs_eqGt.eqv.dependsOnRV L₁)).2,
    (hG.aux169 h L₁).1, ofRV_ofRV_ofRV hL]
theorem inner__ofRV_ofRVP_eq {L} (hL : IsUniform L) : inner_ (ofRV W L) (ofRVPDigitZero G L) = Real.log p + j * logRatio η ∧
    nrm (ofRVPDigitZero G L) ^ 2 = Real.log p + j * logRatio η := by
  obtain ⟨e, L₁, ind⟩ := isUniform_pDigit_zero_comp_and_isUniform_divZ hL
  have prod := fun {y : W.M.F} (hy : DependsOnRV (divZModPow p j ∘ L) y) =>
    (smul_pow_eq_smul_pow ind (inPolar_ofRV3 e.1) (dependsOnRV_ofRV e.1) hy (hG.eqvIsEqvIsEqvIs.eqv.dependsOnRV L₁) 1 1).1
  simp only [one_smul, NNReal.coe_one, one_mul, nrm_ofRV_pow_eq e.1, e.H, ZMod.card] at prod
  rw [ofRV_ofRV_ofRV hL, ← inner__eq_nrm_pow2, ofRVPDigitZero, prod (dependsOnRV_ofRV L₁.1), prod (hG.eqvIsEqvIsEqvIs.eqv.dependsOnRV L₁), hG.mass _ L₁, inner__eq_nrm_pow2,
    hG.nrm_pow_eq h L₁]
  exact ⟨rfl, rfl⟩
theorem ofRVP_eq_gt_mul (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : IsUniform L) : ofRVPDigitZero G (fun ω => β * L ω) = ofRVPDigitZero G L := by
  obtain ⟨e, L₁, ind⟩ := isUniform_pDigit_zero_comp_and_isUniform_divZ hL
  obtain ⟨κ, hκ⟩ := zMod_pow_divZ_mul j (β : ZMod (p ^ (j + 1)))
  obtain ⟨β', hβ⟩ := isUnit_truncMod j.le_succ β.isUnit
  obtain ⟨u, h6⟩ := ind.symm.eq_gt L₁ fun _ => β'.mulLeft
  have low : ofRV W (pDigit p 0 ∘ fun ω => (β : ZMod (p ^ (j + 1))) * L ω) = ofRV W (pDigit p 0 ∘ L) := by
    refine ofRV_eq_ofRV3 (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Function.comp, pDigit_zero_mul_eq] at e ⊢
    exacts [by rw [e], mul_left_cancel₀ ((isUnit_iff_pDigit_zero _).1 β.isUnit) e]
  have carry := ofRV_eq_gt_add hG.eqvIsEqvIsEqvIs.eqv (hG.ofRV4 h) u h6 κ
  rw [ofRVPDigitZero, ofRVPDigitZero, low, ← hG.unit β' _ L₁]
  simpa only [Function.comp_def, hκ, ← hβ, Units.mulLeft_apply] using carry
theorem field96 : Le (ofRVPDigitZero G) (ofRVPDigitZero G) := ofRVP hG.eqvIsEqvIsEqvIs.eqv (hG.ofRV4 h) hG.eqvIsEqvIsEqvIs.eqv hG.flat
theorem ofRV2 : Le (ofRVPDigitZero G) (ofRV W) :=
  aux250 (ofRVP hG.eqvIsEqvIsEqvIs.eqv (hG.ofRV4 h) eqv_ofRV_omega_imp (hG.ofRV4 h)) (fun _ _ => rfl) fun _ hL => (ofRV_ofRV_ofRV hL).symm
theorem eq77 {L L' : Omega → ZMod (p ^ (j + 1))} (hL : IsUniform (paired L L')) :
    ofRVPDigitZero G (fun ω => L ω + p * L' ω) ⊞₂ G.up (j + 1) L' = ofRVPDigitZero G L ⊞₂ G.up (j + 1) L' := by
  obtain ⟨u, -, h8⟩ := isUniform_paired_iff_isUniform.1 hL
  obtain ⟨e, L₁, ind⟩ := isUniform_pDigit_zero_comp_and_isUniform_divZ u
  have high := isUniform_paired_comp hL (cardDiv_divZ j) (cardDiv_truncMod_zMod_pow j.le_succ)
  obtain ⟨-, low, h6⟩ := isUniform_paired_iff_isUniform.1 high
  have i1 : Indep (pDigit p 0 ∘ L) (paired (divZModPow p j ∘ L) (truncMod p j ∘ L')) :=
    ((h8.symm.mono (factorsThru (truncMod p j) L') (factorsThru (fun x => (pDigit p 0 x, divZModPow p j x)) L)).eq520 ind).2.mono
      (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  have cancel := fun {y : W.M.F} hy => (dist_eq_dist_and_eq (y := y) i1 (inPolar_ofRV3 e.1) (dependsOnRV_ofRV e.1) hy
    ((hG.eqvIsEqvIsEqvIs.eqv.dependsOnRV low).mono (factorsThru_paired _ _))).2
  have shift : ofRVPDigitZero G (fun ω => L ω + p * L' ω) =
      ofRV W (pDigit p 0 ∘ L) ⊞₂ G fun ω => (divZModPow p j ∘ L) ω + (truncMod p j ∘ L') ω := by
    simp only [ofRVPDigitZero, Function.comp_def, ← truncMod_eq_mul, divZ_add_eq_divZ]
  rw [shift, ofRVPDigitZero, OmegaImpZMod.up, ← cancel ((hG.eqvIsEqvIsEqvIs.eqv.dependsOnRV L₁).mono (factorsThru_paired3 _ _)), ← hG.flat _ _ high,
    cancel ((hG.eqvIsEqvIsEqvIs.eqv.dependsOnRV (isUniform_paired_iff_isUniform.1 (isUniform_paired_eq_gt_add2 high)).1).mono (factorsThru (fun c : _ × _ => c.1 + c.2) _))]
omit h hG in
private theorem eqvIs_divZ : EqvIsUniformImp (divZCompDef D η l j) := eqvIs_eq_gt_comp eqvIs_eqGt (cardDiv_divZ j)
theorem inner__ofRVP_add_one {L} (hL : IsUniform L) : inner_ (ofRVPDigitZero G L) (G.up (j + 1) L) = j * logRatio η ∧
    inner_ (divZCompDef D η l j L) (G.up (j + 1) L) = 0 ∧
    ∀ a b : ℝ≥0, InPolar (a • ofRVPDigitZero G L ⊞₂ b • G.up (j + 1) L) := by
  obtain ⟨eqvIsEqvIsEqvIs, flat, le, -, mass, -⟩ := hG.bigSum_eq_gt_lt h j.le_succ
  have fix := (hG.eqvIs h).eqv.dependsOnRV hL
  have x2 := (eqvIs_divZ (D := D) (η := η) (l := l)).eqv.dependsOnRV hL
  have h₂ := nrm_comp_pow_sub eqvIsEqvIsEqvIs (ϱ := 1) (by simpa only [one_smul] using le) hL.1 (f := id) hL fix (isUniform_zero2 hG.addOneOfRVP hL)
  rw [Function.id_comp, zero_mul, sub_zero, OmegaImpZMod.up, hG.nrm_pow_eq h (hL.comp (cardDiv_truncMod_zMod_pow j.le_succ))] at h₂
  have h₀ := zero_le_inner_9 eqvIsEqvIsEqvIs flat hL (x2.existsDepends hL.1)
  have h₁ := inner__add_inner__inner_ (G.up (j + 1) L) (ofRVPDigitZero G L) (divZCompDef D η l j L)
  rw [hG.ofRVP_divZ_eq_ofRV h hL, inner__eq_inner_ _ (ofRV W L), mass L hL] at h₁
  have e₁ : inner_ (G.up (j + 1) L) (ofRVPDigitZero G L) = j * logRatio η := by linarith
  have e₂ : inner_ (G.up (j + 1) L) (divZCompDef D η l j L) = 0 := by linarith
  refine ⟨(inner__eq_inner_ _ _).trans e₁, (inner__eq_inner_ _ _).trans e₂, fun a b => ?_⟩
  obtain ⟨B, hB⟩ := aux324 hL
  obtain ⟨opposite2, inPolar, on, pred5⟩ := aux6 ⟨(hG.eqvIs h).inPolar L hL, fix.on hB.ge⟩ ⟨eqvIs_divZ.inPolar L hL, x2.on hB.ge⟩
    ((hG.ofRVP_divZ_eq_ofRV h hL).trans hB.top.symm)
  have aux25 := (pred5 _ ((eqvIsEqvIsEqvIs.eqv.dependsOnRV hL).on hB.ge)).2 (by rw [hB.top, inner__eq_inner_, mass L hL, e₁, e₂, add_zero])
  rw [eq70]
  exact (inPolar_smul_and_inPolar opposite2 ⟨(hG.eqvIs h).inPolar L hL, fix.existsSupported hL.1⟩ ⟨inPolar, on.existsSupported⟩ ((eqvIsEqvIsEqvIs.inPolar L hL).smul b)
    ((opposite2.eq_pred_iff _).2 (Struct39.smul ((opposite2.eq_pred_iff _).1 aux25) b)) a).1
theorem eqvIs_divZ2 : EqvIsUniformImp (divZCompDef D η l j) := eqvIs_divZ
theorem bigSum_add_one_ofRVP {L} (hL : IsUniform L) : Eq7 (bigSumRangeEq2 W (j + 1) L) (ofRVPDigitZero G L) (fn179 D η l j 1 1 L) ∧
    Eq7 (bigSumRangeEq2 W (j + 1) L) (G.up (j + 1) L) (fn179 D η l j 1 0 L) := by
  obtain ⟨e, L₁, ind⟩ := isUniform_pDigit_zero_comp_and_isUniform_divZ hL
  constructor
  · have first : ltSmulWindowInd η l j 1 1 0 = 1 := by
      refine Eq.trans ?_ (windowInd_add_one_sub η l)
      rcases j with _ | j <;> simp [ltSmulWindowInd, add_comm]
    have Pred41 : fn244 D j (fun i => ltSmulWindowInd η l j 1 1 (i + 1)) (divZModPow p j ∘ L) = eqGtWindowInd D η l j (divZModPow p j ∘ L) := by
      refine bigSum_eq_bigSum4 fun i hi => congrArg (D.field118 · _) ?_
      rcases (Nat.succ_le_of_lt (Finset.mem_range.1 hi)).lt_or_eq with hj | hj
      · simp [ltSmulWindowInd, hj, hj.ne]
      · simp [ltSmulWindowInd, ← hj]
    rw [fn179, add_one_eq_field (admissibleWt_ltSmul admissibleWt_one) hL, first, Pred41, D.one _ e, (bigSum_add_one_eq hL).1]
    exact aux493 ind (inPolar_ofRV3 e.1) (dependsOnRV_ofRV e.1) (dependsOnRV_bigSum L₁) (hG.eqvIsEqvIsEqvIs.eqv.dependsOnRV L₁) (eqvIs_eqGt2.eqv.dependsOnRV L₁) j
      (hG.imp2 _ L₁)
  · have field44 : ltSmulWindowInd η l j 1 0 = fun i => if i < j then windowInd η l else 0 := funext fun i => by simp [ltSmulWindowInd]
    rw [fn179, field44]
    exact (hG.bigSum_eq_gt_lt h j.le_succ).2.2.2.2.2 L hL
set_option linter.unusedVariables false in
theorem add_ofRVP {G' : OmegaImpZMod W (j + 1)} (hG' : EqvIsUniformImp G') (hF : Le G' (ofRV W)) (h₁ : Le (G.up (j + 1)) G')
    (h₂ : Le G' (ofRVPDigitZero G)) : Le (G'.up (j + 2)) (ofRVPDigitZero G') := by
  obtain ⟨eqvIsEqvIsEqvIs, -, le, -⟩ := hG.bigSum_eq_gt_lt h j.le_succ
  have up : Le (G'.up (j + 2)) ((ofRVPDigitZero G).up (j + 2)) :=
    eq_gt_comp_eq_gt_comp h₂ (cardDiv_truncMod_zMod_pow (j + 1).le_succ) (truncMod_add_eq_truncMod (j + 1).le_succ)
  rw [ofRVP_add_one_eq j.le_succ] at up
  exact Le.trans (hG'.eqv.comp (cardDiv_truncMod_zMod_pow (j + 1).le_succ)) (eqvIs_ofRVP eqvIsEqvIsEqvIs) (eqvIs_ofRVP hG').eqv up
    (ofRVP eqvIsEqvIsEqvIs.eqv le hG'.eqv h₁)
end And3

end CoreLib.ModP
