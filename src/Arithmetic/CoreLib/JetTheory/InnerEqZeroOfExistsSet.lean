module
public import Arithmetic.CoreLib.JetTheory.ActSysActionStruct
public import Arithmetic.CoreLib.JetTheory.Lemmas3
public import Arithmetic.CoreLib.ModP.DistEqGtPowEqDistEqGtPow
import Arithmetic.CoreLib.ModP.TruncModEqTruncModIff
import Arithmetic.CoreLib.ModP.IsUniformTruncModComp
import Arithmetic.CoreLib.ModP.IsUniformPairedEqGt

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace CoreLib.JetTheory
open MetricCone ModP
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W}

def Pred41 (D : ImpGeZeroImpOmega W) (n : ℕ) : OmegaImpZMod W n := fn244 D n fun _ => 1 - iooDivIndicatorOne p

open CoreLib.ModP.NSAux16 in
private theorem eq419 [W.IsDense] {n j : ℕ} (hj : j ≤ n) {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) {x : W.M.F}
    (hx : DependsOnRV (truncMod p j ∘ E) x) : inner_ (ofRV W E) x = inner_ (ofRV W (truncMod p j ∘ E)) x := by
  obtain ⟨B, hB⟩ := hE.aux324
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := struct_and_zMod_and hE hB (Finset.range_subset_range.2 hj)
  obtain ⟨u, u', ind⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_zMod_range hE (Finset.range_subset_range.2 hj))
  have fix : DependsOnRV (zMod p (Finset.range j) E) x :=
    hx.mono (factorsThru_zMod fun _ _ e => (truncMod_eq_truncMod_iff2 hj).2 (by simpa using e))
  rw [← hB.top, split.fn156.1, h₁.top, h₂.top, eq70,
    inner__eq_inner_5 ind.symm (inPolar_ofRV3 u'.1) (dependsOnRV_ofRV u'.1) (dependsOnRV_ofRV u.1) fix, ← ofRV_truncMod_comp_eq hj]

namespace ImpImp4
variable (S : ImpImp4 D)

def existsLe (n : ℕ) (E : Omega → ZMod (p ^ n)) : Set W.M.F :=
  {x | (∃ γ j, AdmissibleWtAndNot_mem p γ ∧ j ≤ n ∧ x = S.G γ n j E) ∨ x = Pred41 D n E ∨ x = ofRV W E}

def co (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (n : ℕ) : OmegaImpZMod W n := fun E =>
  S.Z (lam • iooDivIndicatorOne p - γ) n E ⊞₂ lam • Pred41 D n E

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n j j' : ℕ} {E : Omega → ZMod (p ^ n)} {lam : ℝ≥0}

theorem eq340 (γ : ℝ → ℝ≥0) (n : ℕ) : S.G γ n n = S.Z γ n :=
  funext fun _ => congrArg (S.Z γ n) (funext fun _ => truncMod_eq2 _)
theorem eq460 (h : j ≤ j') (h' : j' ≤ n) : (S.G γ j' j).up n = S.G γ n j := NSAux15.eq313 h h' _
theorem zeroEqZero (hγ : AdmissibleWtAndNot_mem p γ) (hE : IsUniform E) : S.G γ n 0 E = 0 := S.zero γ _ hγ (NSAux15.isUniform_truncMod_comp n.zero_le hE)
theorem eqvIs3 (hγ : AdmissibleWtAndNot_mem p γ) (hj : j ≤ n) : EqvIsUniformImp (S.G γ n j) := NSAux15.eqvIs6 hj (S.eqvIsEqvIsEqvIs γ j hγ)
theorem dependsOnRV_truncMod_comp (hγ : AdmissibleWtAndNot_mem p γ) (hj : j ≤ n) (hE : IsUniform E) : DependsOnRV (truncMod p j ∘ E) (S.G γ n j E) :=
  (S.eqvIsEqvIsEqvIs γ j hγ).eqv.dependsOnRV (NSAux15.isUniform_truncMod_comp hj hE)
theorem field121 (hγ : AdmissibleWtAndNot_mem p γ) (hj : j ≤ n) (β : (ZMod (p ^ n))ˣ) (hE : IsUniform E) :
    S.G γ n j (fun ω => β * E ω) = S.G γ n j E := NSAux15.eq_gt_mul_eq hj (fun β' E' => S.unit γ j β' E' hγ) β hE
theorem field132 (hγ : AdmissibleWtAndNot_mem p γ) (hj : j ≤ n) (hE : IsUniform E) :
    Eq7 (bigSumRangeEq2 W n E) (S.G γ n j E) (fn244 D n (fun i => if i < j then γ else 0) E) := by
  have low := NSAux15.isUniform_truncMod_comp hj hE
  rw [← eq_gt_lt_zero hj (fun _ => hγ.1) hE]
  exact aux486 hj hE (S.dependsOnRV_truncMod_comp hγ hj hE) ((eqvIs4 fun _ => hγ.1).eqv.dependsOnRV low) (S.imp2 γ j _ hγ low)
theorem inner_OfRV (hγ : AdmissibleWtAndNot_mem p γ) (hj : j ≤ n) (hE : IsUniform E) : inner_ (ofRV W E) (S.G γ n j E) = j * integralRestrictIcoDef p γ :=
  (eq419 hj hE (S.dependsOnRV_truncMod_comp hγ hj hE)).trans (S.mass γ j _ hγ (NSAux15.isUniform_truncMod_comp hj hE))

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem admissibleWt4 (hγ : AdmissibleWtAndNot_mem p γ) (j i : ℕ) : AdmissibleWt p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, NSGeneralPosition2.admissibleWt_zero]
omit [W.IsDense] in
private theorem admissibleWt_one_sub_iooDiv : AdmissibleWt p (1 - iooDivIndicatorOne p) := NSGeneralPosition2.admissibleWt_one.aux36 (admissibleWt_iooDiv (p := p)).1.1
omit [W.IsDense] in
private theorem mul_one_sub_iooDiv (hγ : AdmissibleWtAndNot_mem p γ) (μ : ℝ) : (γ μ * (1 - iooDivIndicatorOne p : ℝ → ℝ≥0) μ : ℝ) = 0 := by
  by_cases hμ : μ ∈ iooDivDef p
  · simp [iooDivIndicatorOne, hμ]
  · simp [hγ.2 μ hμ]
omit [W.IsDense] [Fact p.Prime] in
private theorem iooDiv_add_one_sub : iooDivIndicatorOne p + (1 - iooDivIndicatorOne p) = 1 := funext fun μ => by
  by_cases hμ : μ ∈ iooDivDef p <;> simp [iooDivIndicatorOne, hμ]
omit [W.IsDense] in
private theorem le_lam_smul_iooDiv (hγ : AdmissibleWtAndNot_mem p γ) (le : ∀ μ, γ μ ≤ lam) : γ ≤ lam • iooDivIndicatorOne p := fun μ => by
  by_cases hμ : μ ∈ iooDivDef p
  · simpa [iooDivIndicatorOne, hμ] using le μ
  · simp [hγ.2 μ hμ]
omit [W.IsDense] in
private theorem admissibleWt_smul_iooDiv_sub (hγ : AdmissibleWtAndNot_mem p γ) (lam : ℝ≥0) : AdmissibleWtAndNot_mem p (lam • iooDivIndicatorOne p - γ) := (admissibleWt_iooDiv.smul lam).aux36 hγ.1.1

theorem eqvIs_pred (n : ℕ) : EqvIsUniformImp (Pred41 D n) := eqvIs4 fun _ => admissibleWt_one_sub_iooDiv

include S in
private theorem inner__eq2 (hγ : AdmissibleWtAndNot_mem p γ) (hj : j ≤ n) (hE : IsUniform E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, AdmissibleWt p (δ i)) :
    inner_ (fn244 D n (low γ j) E) (fn244 D n δ E) = ∑ i ∈ Finset.range j, integralMulRestrictIco p γ (δ i) := by
  rw [(add_eq_and_smul (admissibleWt4 hγ j) hδ 1 hE).2.2, D.eq_restrictIco (by have := S.le20; omega),
    ← Finset.sum_subset (Finset.range_mono hj) fun i _ hi => by simp [low, Finset.mem_range.not.1 hi]]
  exact Finset.sum_congr rfl fun i hi => by rw [low, ite_eq_left (Finset.mem_range.1 hi), integralMulRestrictIco]
include S in
private theorem inner__eq_inner__inner_ (hγ : AdmissibleWtAndNot_mem p γ) (hγ' : AdmissibleWtAndNot_mem p γ') (hj : j ≤ n) (hE : IsUniform E) :
    inner_ (fn244 D n (low γ j) E) (fn244 D n (low γ' j') E) = (min j j' : ℕ) * integralMulRestrictIco p γ γ' := by
  rw [S.inner__eq2 hγ hj hE (admissibleWt4 hγ' j'), ← Finset.sum_subset (Finset.range_mono (min_le_left j j'))
    fun i hi hi' => by
      have : ¬i < j' := fun h => hi' (Finset.mem_range.2 (lt_min (Finset.mem_range.1 hi) h))
      simp [low, this, integralMulRestrictIco],
    Finset.sum_congr rfl fun i hi => by rw [low, ite_eq_left ((Finset.mem_range.1 hi).trans_le (min_le_right _ _))]]
  simp
include S in
private theorem inner__eq_zero21 (hγ : AdmissibleWtAndNot_mem p γ) (hj : j ≤ n) (hE : IsUniform E) :
    inner_ (fn244 D n (low γ j) E) (Pred41 D n E) = 0 := by
  rw [Pred41, S.inner__eq2 hγ hj hE fun _ => admissibleWt_one_sub_iooDiv]
  simp only [integralMulRestrictIco, mul_one_sub_iooDiv hγ, MeasureTheory.integral_zero, Finset.sum_const_zero]
include S in
private theorem inner__ofRV_eq_mul (hγ : AdmissibleWtAndNot_mem p γ) (hj : j ≤ n) (hE : IsUniform E) :
    inner_ (fn244 D n (low γ j) E) (ofRV W E) = j * integralRestrictIcoDef p γ := by
  rw [← eq_gt_one_eq_ofRV (D := D) hE, S.inner__eq2 hγ hj hE fun _ => NSGeneralPosition2.admissibleWt_one]
  simp [integralMulRestrictIco, integralRestrictIcoDef]

private inductive GeneralPosition (S : ImpImp4 D) (n : ℕ) (E : Omega → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | fn125 {γ : ℝ → ℝ≥0} {j : ℕ} (hγ : AdmissibleWtAndNot_mem p γ) (hj : j ≤ n) : GeneralPosition S n E (S.G γ n j E) (fn244 D n (low γ j) E)
  | Pred41 : GeneralPosition S n E (Pred41 D n E) (Pred41 D n E)
  | top : GeneralPosition S n E (ofRV W E) (ofRV W E)

omit [W.IsDense] in
private theorem cone_existsLe_iff_exists {x : W.M.F} : Cone (S.existsLe n E) x ↔ ∃ y, Span (GeneralPosition S n E) x y := by
  constructor
  · intro h
    induction h with
    | gen h =>
      obtain ⟨γ, j, hγ, hj, rfl⟩ | rfl | rfl := h
      exacts [⟨_, .gen (.fn125 hγ hj)⟩, ⟨_, .gen .Pred41⟩, ⟨_, .gen .top⟩]
    | zero => exact ⟨_, .zero⟩
    | box _ _ ih ih' => exact ⟨_, ih.choose_spec.box ih'.choose_spec⟩
    | smul c _ ih => exact ⟨_, ih.choose_spec.smul c⟩
  · rintro ⟨y, h⟩
    induction h with
    | gen h =>
      cases h with
      | fn125 hγ hj => exact .gen (.inl ⟨_, _, hγ, hj, rfl⟩)
      | Pred41 => exact .gen (.inr (.inl rfl))
      | top => exact .gen (.inr (.inr rfl))
    | zero => exact .zero
    | smul c _ ih => exact ih.smul c
    | box _ _ ih ih' => exact ih.box ih'

omit [W.IsDense] in
private theorem aux394 (hγ : AdmissibleWtAndNot_mem p γ) (hj : j ≤ j') (hj' : j' ≤ n) : Le (S.G γ n j) (S.G γ n j') :=
  NSGeneralPosition2.struct_one_iff.1 (by simpa using S.sh γ n j j' 0 hγ (hj.trans hj') hj' hj)

private theorem GeneralPosition.dependsOnRV {S : ImpImp4 D} (hE : IsUniform E) {x y : W.M.F} (h : GeneralPosition S n E x y) : DependsOnRV E x := by
  cases h with
  | fn125 hγ hj => exact (S.eqvIs3 hγ hj).eqv.dependsOnRV hE
  | Pred41 => exact (eqvIs_pred n).eqv.dependsOnRV hE
  | top => exact dependsOnRV_ofRV hE.1

private theorem inner__le_inner_3 (hγ : AdmissibleWtAndNot_mem p γ) (hj : j ≤ n) (hE : IsUniform E) {x y : W.M.F} (hx : GeneralPosition S n E x y) :
    inner_ (fn244 D n (low γ j) E) y ≤ inner_ (S.G γ n j E) x := by
  have fix := hx.dependsOnRV hE
  cases hx with
  | fn125 hγ' hj' => exact ((S.inner__eq_inner__inner_ hγ hγ' hj hE).trans (S.gram _ _ n _ _ E hγ hγ' hj hj' hE).symm).le
  | Pred41 =>
    exact (S.inner__eq_zero21 hγ hj hE).trans_le (zero_le_inner_9 (S.eqvIs3 hγ hj) (S.aux394 hγ le_rfl hj) hE (fix.existsDepends hE.1))
  | top => rw [S.inner__ofRV_eq_mul hγ hj hE, inner__eq_inner_, S.inner_OfRV hγ hj hE]

private theorem inner__le_inner_4 (hE : IsUniform E) {x y x' y' : W.M.F} (hx : GeneralPosition S n E x y) (hx' : GeneralPosition S n E x' y') :
    inner_ y y' ≤ inner_ x x' := by
  cases hx with
  | fn125 hγ hj => exact S.inner__le_inner_3 hγ hj hE hx'
  | Pred41 =>
    cases hx' with
    | fn125 hγ hj => rw [inner__eq_inner_, inner__eq_inner_ (Pred41 D n E)]; exact S.inner__le_inner_3 hγ hj hE .Pred41
    | Pred41 => exact le_rfl
    | top => exact le_rfl
  | top =>
    cases hx' with
    | fn125 hγ hj => rw [inner__eq_inner_, inner__eq_inner_ (ofRV W E)]; exact S.inner__le_inner_3 hγ hj hE .top
    | Pred41 => exact le_rfl
    | top => exact le_rfl

private theorem bigSum_oppositeFlat (hE : IsUniform E) : ∃ x2, OppositeFlatZeroMem (bigSumRangeEq2 W n E) x2 (NSGeneralPosition2.absExistsAdmissibleWtAndEq D E) (GeneralPosition S n E) := by
  obtain ⟨B, hB⟩ := hE.aux324
  obtain ⟨opposite2, -, -, pred5, -⟩ := pred_bigSum_of_opposite_bigSum (D := D) hE hB
  refine ⟨bigSumRangeEqGtOfRV W n B E, opposite2, NSGeneralPosition2.zeroMem_absExists2 hE, ?_, fun x y hx => ?_, fun x y hx => ?_,
    fun _ _ _ _ => S.inner__le_inner_4 hE⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact pred5 γ hγ
  · cases hx with
    | fn125 hγ hj => exact ⟨_, admissibleWt4 hγ _, rfl⟩
    | Pred41 => exact ⟨_, fun _ => admissibleWt_one_sub_iooDiv, rfl⟩
    | top => exact ⟨_, fun _ => NSGeneralPosition2.admissibleWt_one, (eq_gt_one_eq_ofRV hE).symm⟩
  · cases hx with
    | fn125 hγ hj => exact S.field132 hγ hj hE
    | Pred41 => exact Eq7.aux37 _ _
    | top => exact Eq7.aux37 _ _

theorem inPolar_and_dependsOnRV_of_zeroMem_abs (hE : IsUniform E) : ZeroMemSmulGeZero {x | Cone (S.existsLe n E) x} ∧
    ∀ x, Cone (S.existsLe n E) x → InPolar x ∧ DependsOnRV E x := by
  obtain ⟨_, G⟩ := S.bigSum_oppositeFlat hE
  simp only [S.cone_existsLe_iff_exists]
  refine ⟨G.zeroMem_abs_exists_span, fun x ⟨y, hx⟩ => ⟨?_, hx.mem36 (zeroZero_abs_dependsOnRV_and E).1 fun _ _ h => h.dependsOnRV hE⟩⟩
  obtain ⟨γ, hγ, rfl⟩ := G.mem10 hx
  simpa using ((G.aux369 hx).pDigit hE (by have := S.le20; omega) hγ).1 0

theorem add_eq6 (hγ : AdmissibleWtAndNot_mem p γ) (hγ' : AdmissibleWtAndNot_mem p γ') (hj : j ≤ n) (hE : IsUniform E) :
    S.G (γ + γ') n j E = S.G γ n j E ⊞₂ S.G γ' n j E := by
  obtain ⟨_, G⟩ := S.bigSum_oppositeFlat hE
  refine G.eq385 (.gen (.fn125 (hγ.add hγ') hj)) ?_
  rw [show low (γ + γ') j = low γ j + low γ' j from funext fun i => by by_cases h : i < j <;> simp [low, h],
    (add_eq_and_smul (admissibleWt4 hγ j) (admissibleWt4 hγ' j) 1 hE).1]
  exact .box (.gen (.fn125 hγ hj)) (.gen (.fn125 hγ' hj))
theorem smul_eq_smul3 (hγ : AdmissibleWtAndNot_mem p γ) (c : ℝ≥0) (hj : j ≤ n) (hE : IsUniform E) : S.G (c • γ) n j E = c • S.G γ n j E := by
  obtain ⟨_, G⟩ := S.bigSum_oppositeFlat hE
  refine G.eq385 (.gen (.fn125 (hγ.smul c) hj)) ?_
  rw [show low (c • γ) j = c • low γ j from funext fun i => by by_cases h : i < j <;> simp [low, h],
    NSGeneralPosition2.smul_eq_smul23 hE (admissibleWt4 hγ j)]
  exact .smul c (.gen (.fn125 hγ hj))
omit [W.IsDense] in
private theorem cone_existsLe (hγ : AdmissibleWtAndNot_mem p γ) (hj : j ≤ n) : Cone (S.existsLe n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)
theorem sum_mem_eq_bigSum_eq_gt {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ s, AdmissibleWtAndNot_mem p (f i)) (hj : j ≤ n) (hE : IsUniform E) :
    S.G (∑ i ∈ s, f i) n j E = bigSum s fun i => S.G (f i) n j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using S.smul_eq_smul3 AdmissibleWtAndNot_mem.trivObj 0 hj hE
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, AdmissibleWtAndNot_mem p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [bigSum_insert_eq_bigSum (S.inPolar_and_dependsOnRV_of_zeroMem_abs hE).1 ha fun i hi => S.cone_existsLe (hf i hi) hj, Finset.sum_insert ha,
      S.add_eq6 (hf a (Finset.mem_insert_self a s)) (AdmissibleWtAndNot_mem.aux16 hs) hj hE, ih hs]
theorem iooDiv_pred_eq_ofRV (hE : IsUniform E) : S.G (iooDivIndicatorOne p) n n E ⊞₂ Pred41 D n E = ofRV W E := by
  obtain ⟨_, G⟩ := S.bigSum_oppositeFlat hE
  refine G.eq385 ?_ (.gen .top)
  have h6 : fn244 D n (low (iooDivIndicatorOne p) n) E ⊞₂ Pred41 D n E = ofRV W E := by
    rw [Pred41, ← (add_eq_and_smul (admissibleWt4 admissibleWt_iooDiv n) (fun _ => admissibleWt_one_sub_iooDiv) 1 hE).1, ← eq_gt_one_eq_ofRV (D := D) hE]
    exact NSGeneralPosition2.eq261 (fun i hi => by rw [Pi.add_apply, low, ite_eq_left hi, iooDiv_add_one_sub]) E
  rw [← h6]
  exact .box (.gen (.fn125 admissibleWt_iooDiv le_rfl)) (.gen .Pred41)

private theorem aux444 {x y y' z : OmegaImpZMod W n} (hx : EqvIsUniformImp x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y)
    (hz : ∀ E, IsUniform E → y E ⊞₂ y' E = z E) : Le x z :=
  le_iff_le3.2 (isUniform_of_isUniform_iff.2 fun E hE => hz E hE ▸ IsUniformImpIndep.box hx (hy.dependsOnRV hE) (hy'.dependsOnRV hE) (isUniform_of_isUniform_iff.1 (le_iff_le3.1 h) E hE))

theorem field126 (hγ : AdmissibleWtAndNot_mem p γ) (hγ' : AdmissibleWtAndNot_mem p γ') (le : γ ≤ γ') (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ' n j') := by
  have diff := hγ'.aux36 hγ.1.1
  refine aux444 (S.eqvIs3 hγ (hj.trans hj')) (S.eqvIs3 hγ hj').eqv (S.eqvIs3 diff hj').eqv (S.aux394 hγ hj hj')
    fun E hE => ?_
  rw [← S.add_eq6 hγ diff hj' hE, add_tsub_cancel_of_le le]

private theorem smul_iooDiv_smul_pred (lam : ℝ≥0) (hE : IsUniform E) :
    S.G (lam • iooDivIndicatorOne p) n n E ⊞₂ lam • Pred41 D n E = lam • ofRV W E := by
  rw [S.smul_eq_smul3 admissibleWt_iooDiv lam le_rfl hE, ← smul_eq_smul, S.iooDiv_pred_eq_ofRV hE]

theorem ofRV3 (hγ : AdmissibleWtAndNot_mem p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) : Le (S.G γ n j) fun E => lam • ofRV W E :=
  aux444 (S.eqvIs3 hγ hj) (S.eqvIs3 (admissibleWt_iooDiv.smul lam) le_rfl).eqv ((eqvIs_pred n).eqv.smul lam)
    (S.field126 hγ (admissibleWt_iooDiv.smul lam) (le_lam_smul_iooDiv hγ le) hj le_rfl) fun _ => S.smul_iooDiv_smul_pred lam

private theorem aux261 (hγ : AdmissibleWtAndNot_mem p γ) (lam : ℝ≥0) : Cone (S.existsLe n E) (S.co γ lam n E) := by
  rw [co, ← S.eq340]
  exact (S.cone_existsLe (admissibleWt_smul_iooDiv_sub hγ lam) le_rfl).box (.smul lam (.gen (.inr (.inl rfl))))
theorem eqvIs7 (hγ : AdmissibleWtAndNot_mem p γ) (lam : ℝ≥0) (n : ℕ) : EqvIsUniformImp (S.co γ lam n) :=
  ⟨(S.eqvIsEqvIsEqvIs _ n (admissibleWt_smul_iooDiv_sub hγ lam)).eqv.box ((eqvIs_pred n).eqv.smul lam),
    fun _ hE => ((S.inPolar_and_dependsOnRV_of_zeroMem_abs hE).2 _ (S.aux261 hγ lam)).1⟩
theorem lam_eq_lam_smul (hγ : AdmissibleWtAndNot_mem p γ) (le : ∀ μ, γ μ ≤ lam) (hE : IsUniform E) :
    S.G γ n n E ⊞₂ S.co γ lam n E = lam • ofRV W E := by
  rw [co, ← S.eq340, ← (S.inPolar_and_dependsOnRV_of_zeroMem_abs hE).1.eq520 (S.cone_existsLe hγ le_rfl) (S.cone_existsLe (admissibleWt_smul_iooDiv_sub hγ lam) le_rfl)
    (Cone.smul lam (.gen (.inr (.inl rfl)))), ← S.add_eq6 hγ (admissibleWt_smul_iooDiv_sub hγ lam) le_rfl hE,
    add_tsub_cancel_of_le (le_lam_smul_iooDiv hγ le), S.smul_iooDiv_smul_pred lam hE]
theorem inner__lam_eq_mul (hγ : AdmissibleWtAndNot_mem p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) (hE : IsUniform E) :
    inner_ (S.G γ n j E) (S.co γ lam n E) = j * (lam * integralRestrictIcoDef p γ - integralMulRestrictIco p γ γ) := by
  have add := (S.inPolar_and_dependsOnRV_of_zeroMem_abs hE).1.add _ (S.cone_existsLe hγ le_rfl) _ (S.aux261 hγ lam) _ (S.cone_existsLe hγ hj)
  rw [S.lam_eq_lam_smul hγ le hE, inner__smul_eq_mul_inner_2, inner__eq_inner_, S.inner_OfRV hγ hj hE, S.gram γ γ n j n E hγ hγ hj le_rfl hE,
    min_eq_left hj] at add
  linarith

theorem inner__eq_zero_of_exists_set {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → Omega → ZMod (p ^ n)}
    (hE : IsUniform fun ω α => E α ω) : ∃ ℒ : Set W.M.F, ZeroMemSmulGeZero ℒ ∧ (∀ α x, Cone (S.existsLe n (E α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, InPolar x ∧ DependsOnRV (fun ω α => E α ω) x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.existsLe n (E α)) x → Cone (S.existsLe n (E α')) x' → inner_ x x' = 0 := by
  obtain ⟨isUniform, ind⟩ := isUniform_eq_gt_iff.1 hE
  have one := fun α => S.inPolar_and_dependsOnRV_of_zeroMem_abs (isUniform α)
  obtain ⟨ℒ, flat, sub, hN, -⟩ := inner__bigSum_univ_bigSum_of_exists_set ind (fun α => (one α).1) fun α => (one α).2
  exact ⟨ℒ, flat, fun α x hx => sub α hx, hN, fun α α' x x' e hx hx' =>
    inner__eq_zero8 (isUniform_paired_iff_isUniform.1 (NSGeneralPosition2.isUniform_eq_gt5 hE e)).2.2 ((one α).2 x hx).1 ((one α).2 x hx).2 ((one α').2 x' hx').2⟩

end ImpImp4
end CoreLib.JetTheory
