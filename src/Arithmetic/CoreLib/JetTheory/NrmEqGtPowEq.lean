module
public import Arithmetic.CoreLib.JetTheory.EqGtAddZModPow
public import Arithmetic.CoreLib.JetTheory.StructZModPowMul
public import Arithmetic.CoreLib.JetTheory.DependsOnRVFrobLimit

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory.NSAddEq2
open MetricCone ModP
variable {p : ℕ} [Fact p.Prime]

section Sec74
variable {γ γ' : ℝ → ℝ≥0} {η l : ℝ}

theorem integralMul_eq_integralMul (γ γ' : ℝ → ℝ≥0) : integralMulRestrictIco p γ γ' = integralMulRestrictIco p γ' γ := by simp only [integralMulRestrictIco, mul_comm]
theorem integralMul_zero_eq_zero (γ : ℝ → ℝ≥0) : integralMulRestrictIco p γ 0 = 0 := by simp [integralMulRestrictIco]
theorem integralMul_sum_mem_eq {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hγ : AdmissibleWtAndNot_mem p γ) (hf : ∀ i ∈ s, AdmissibleWtAndNot_mem p (f i)) :
    integralMulRestrictIco p γ (∑ i ∈ s, f i) = ∑ i ∈ s, integralMulRestrictIco p γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integralMul_zero_eq_zero]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, AdmissibleWtAndNot_mem p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, integralMul_add_eq_integralMul (hf a (Finset.mem_insert_self a s)).1 (AdmissibleWtAndNot_mem.aux16 hs).1 hγ.1,
      ih hs]

abbrev eq21 (η l : ℝ) : ℝ → ℝ≥0 := (lo η l).toNNReal • windowInd η l

omit [Fact p.Prime] in
theorem div_le4 (h : ModP.Struct39 p η l) : l / 2 ≤ lo η l := by
  rw [lo]
  nlinarith [h.ltOneDiv, h.field51]
theorem integralMul_eq_pow_mul (h : ModP.Struct39 p η l) : integralMulRestrictIco p (eq21 η l) (eq21 η l) = lo η l ^ 2 * logRatio η := by
  have h6 : 0 ≤ lo η l := by linarith [div_le4 h, h.field51]
  rw [← h.integral_windowInd_eq_logRatio_integral.1, ← MeasureTheory.integral_const_mul, integralMulRestrictIco]
  refine congrArg _ (funext fun μ => ?_)
  by_cases hμ : μ ∈ window η l <;> simp [windowInd, hμ, h6, pow_two]
theorem integralMul_eq_zero {l' : ℝ} (h : upperEnd η l ≤ lo η l') : integralMulRestrictIco p (eq21 η l) (eq21 η l') = 0 := by
  refine MeasureTheory.integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ window η l
  · simp [windowInd, show μ ∉ window η l' from fun h' => (h'.1.trans hμ.2).not_ge h]
  · simp [windowInd, hμ]
theorem integralMul_sum_mem_sum {Λ : Finset ℝ} (h : NSGeneralPosition2.ParMemStruct p η Λ) (hI : ∀ l ∈ Λ, window η l ⊆ iooDivDef p) :
    integralMulRestrictIco p (∑ l ∈ Λ, eq21 η l) (∑ l ∈ Λ, eq21 η l) = ∑ l ∈ Λ, integralMulRestrictIco p (eq21 η l) (eq21 η l) := by
  have pf : ∀ l ∈ Λ, AdmissibleWtAndNot_mem p (eq21 η l) := fun l hl => (admissibleWt_windowInd3 (hI l hl)).smul _
  rw [integralMul_sum_mem_eq (AdmissibleWtAndNot_mem.aux16 pf) pf]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [integralMul_eq_integralMul, integralMul_sum_mem_eq (pf l hl) pf]
  refine Finset.sum_eq_single_of_mem l hl fun l' hl' ne => ?_
  rcases ne.lt_or_gt with lt | lt
  · rw [integralMul_eq_integralMul, integralMul_eq_zero (h.field101 l' hl' l hl lt)]
  · exact integralMul_eq_zero (h.field101 l hl l' hl' lt)
theorem le238 {U : Set ℝ} (h : window η l ⊆ U) : eq21 η l ≤ fn231 U := fun μ => by
  by_cases hμ : μ ∈ window η l
  · simpa [windowInd, fn231, hμ, h hμ] using Real.toNNReal_le_toNNReal hμ.1.le
  · simp [windowInd, hμ]
theorem sqrt_mul_pow_mul (h : ModP.Struct39 p η l) {t : ℝ} (ht : 0 < t) (h6 : t ≤ 1) (hη : η ≤ t ^ 2) :
    √(2 * (η * l) ^ 2 * logRatio η) ≤ 4 * t * integralMulRestrictIco p (eq21 η l) (eq21 η l) ∧
      2 * (η * l) ^ 2 * logRatio η ≤ 8 * t * integralMulRestrictIco p (eq21 η l) (eq21 η l) := by
  have zeroLt6 := h.zeroLt6
  have h8 : 0 ≤ logRatio η := by linarith [h.logRatio_le.1]
  have fn230 := div_le4 h
  have one : 1 ≤ lo η l ^ 2 := one_le_pow₀ (by linarith [h.field51])
  have sq : l ^ 2 ≤ 4 * lo η l ^ 2 := by nlinarith [h.field51]
  rw [integralMul_eq_pow_mul h]
  have low : η / 2 ≤ lo η l ^ 2 * logRatio η := h.logRatio_le.1.trans (le_mul_of_one_le_left h8 one)
  have err : 2 * (η * l) ^ 2 * logRatio η ≤ 8 * η ^ 2 * (lo η l ^ 2 * logRatio η) := by
    nlinarith [mul_le_mul_of_nonneg_left sq (mul_nonneg (sq_nonneg η) h8)]
  generalize lo η l ^ 2 * logRatio η = P at low err
  have P0 : 0 ≤ P := by linarith
  have h9 : η ≤ t := hη.trans (by nlinarith)
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, err.trans ?_⟩, err.trans (mul_le_mul_of_nonneg_right ?_ P0)⟩
  · have : η ^ 2 ≤ t ^ 2 * (2 * P) := by rw [pow_two η]; exact mul_le_mul hη (by linarith) zeroLt6.le (sq_nonneg t)
    nlinarith [mul_le_mul_of_nonneg_right this P0]
  · nlinarith [h.ltOneDiv]
end Sec74

variable {W : ModPSystem p} {D : ImpGeZeroImpOmega W} [W.IsDense] (S : ImpImp4 D) {γ γ' : ℝ → ℝ≥0} {n : ℕ}

theorem eq550 {A B : Omega → ZMod (p ^ n)} (hE : IsUniform (paired A B)) : ∃ ℒ : Set W.M.F, ZeroMemSmulGeZero ℒ ∧
    (∀ {γ j}, AdmissibleWtAndNot_mem p γ → j ≤ n → S.G γ n j A ∈ ℒ ∧ S.G γ n j B ∈ ℒ) ∧
    ∀ {γ γ' j j'}, AdmissibleWtAndNot_mem p γ → AdmissibleWtAndNot_mem p γ' → j ≤ n → j' ≤ n → inner_ (S.G γ n j A) (S.G γ' n j' B) = 0 := by
  have two : IsUniform fun ω α => ![A, B] α ω := by
    convert hE.comp (cardDiv (finTwoArrowEquiv _).symm) using 3 with ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, flat, mem, -, neImpImp⟩ := S.inner__eq_zero_of_exists_set two
  have gen : ∀ {γ j} (E : Omega → ZMod (p ^ n)), AdmissibleWtAndNot_mem p γ → j ≤ n → Cone (S.existsLe n E) (S.G γ n j E) :=
    fun E hγ hj => .gen (.inl ⟨_, _, hγ, hj, rfl⟩)
  exact ⟨ℒ, flat, fun hγ hj => ⟨mem 0 _ (gen A hγ hj), mem 1 _ (gen B hγ hj)⟩,
    fun hγ hγ' hj hj' => neImpImp 0 1 _ _ Fin.zero_ne_one (gen A hγ hj) (gen B hγ' hj')⟩

theorem add_eq9 (hγ : AdmissibleWtAndNot_mem p γ) (hγ' : AdmissibleWtAndNot_mem p γ') {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) {A B : Omega → ZMod (p ^ n)}
    (hE : IsUniform (paired A B)) : S.G (γ + γ') n j A ⊞₂ S.G (γ + γ') n j' B =
      (S.G γ n j A ⊞₂ S.G γ n j' B) ⊞₂ (S.G γ' n j A ⊞₂ S.G γ' n j' B) := by
  obtain ⟨ℒ, flat, mem, -⟩ := eq550 S hE
  obtain ⟨hA, hB, -⟩ := isUniform_paired_iff_isUniform.1 hE
  rw [S.add_eq6 hγ hγ' hj hA, S.add_eq6 hγ hγ' hj' hB,
    flat.eq368 (mem hγ hj).1 (mem hγ' hj).1 (mem hγ hj').2 (mem hγ' hj').2]

theorem zero_le_inner_8 (hγ : AdmissibleWtAndNot_mem p γ) {j : ℕ} (hj : j ≤ n) {E : Omega → ZMod (p ^ n)} (hE : IsUniform E) {u : W.M.F}
    (hu : ExistsDependsOnRVCoordsOn u) : 0 ≤ inner_ u (S.G γ n j E) :=
  (zero_le_inner_9 (S.eqvIs3 hγ hj) (S.field126 hγ hγ le_rfl le_rfl hj) hE hu).trans_eq (inner__eq_inner_ _ _)

variable {m : ℕ} {X Y : Omega → ZMod (p ^ (m + 1))}

abbrev eqZeroAddOne (γ : ℝ → ℝ≥0) (X Y : Omega → ZMod (p ^ (m + 1))) : OnePoint (Fbar p) → W.M.F :=
  eqZeroEqGt (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev one9 (γ : ℝ → ℝ≥0) (X Y : Omega → ZMod (p ^ (m + 1))) : OnePoint (Fbar p) → W.M.F :=
  eqGtAddDefEqGt (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev eqGtAddOne (γ : ℝ → ℝ≥0) (X Y : Omega → ZMod (p ^ (m + 1))) (s : ZMod p) : W.M.F :=
  eqGtAddZModPow (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y s

variable (hE : IsUniform (paired X Y))
include hE

omit [W.IsDense] in
theorem isUniform_paired_eq_gt_add2 : IsUniform (paired (fun ω => X ω + Y ω) Y) := by simpa only [one_mul] using NSGeneralPosition2.isUniform_paired_eq_gt_add_mul hE 1

theorem eqZero_add_eq_eqZero (hγ : AdmissibleWtAndNot_mem p γ) (hγ' : AdmissibleWtAndNot_mem p γ') (v) : eqZeroAddOne S (γ + γ') X Y v = eqZeroAddOne S γ X Y v ⊞₂ eqZeroAddOne S γ' X Y v := by
  obtain ⟨hX, hY, -⟩ := isUniform_paired_iff_isUniform.1 hE
  simp only [eqZeroAddOne, eqZeroEqGt]
  rw [← eqZero_eq_eqZero3, add_eq9 S hγ hγ' le_rfl m.le_succ (isUniform_paired_eq_gt_add2 hE), S.add_eq6 hγ hγ' le_rfl hX,
    S.add_eq6 hγ hγ' le_rfl hY]
theorem one_add_eq_one (hγ : AdmissibleWtAndNot_mem p γ) (hγ' : AdmissibleWtAndNot_mem p γ') (v) : one9 S (γ + γ') X Y v = one9 S γ X Y v ⊞₂ one9 S γ' X Y v := by
  obtain ⟨hS, hY, -⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_eq_gt_add2 hE)
  simp only [one9, eqGtAddDefEqGt]
  rw [← eqZero_eq_eqZero3, add_eq9 S hγ hγ' le_rfl m.le_succ hE, S.add_eq6 hγ hγ' le_rfl hS, S.add_eq6 hγ hγ' le_rfl hY]

omit [W.IsDense] in
theorem eqZero_and_one {P : W.M.F → Prop} (box : ∀ x y, P x → P y → P (x ⊞₂ y))
    (h : ∀ j ≤ m + 1, ∀ E, IsUniform E → FactorsThru E (paired X Y) → P (S.G γ (m + 1) j E)) (v) :
    P (eqZeroAddOne S γ X Y v) ∧ P (one9 S γ X Y v) := by
  obtain ⟨hX, hY, -⟩ := isUniform_paired_iff_isUniform.1 hE
  have x := h _ le_rfl X hX fun _ _ e => congrArg Prod.fst e
  have y := fun j hj => h j hj Y hY fun _ _ e => congrArg Prod.snd e
  have s := h _ le_rfl _ (isUniform_paired_iff_isUniform.1 (isUniform_paired_eq_gt_add2 hE)).1 fun _ _ e =>
    congrArg (fun a : ZMod (p ^ (m + 1)) × ZMod (p ^ (m + 1)) => a.1 + a.2) e
  exact ⟨eqZero5 x (box _ _ s (y _ m.le_succ)) (y _ le_rfl) v, eqZero5 (box _ _ x (y _ m.le_succ)) s (y _ le_rfl) v⟩

theorem dependsOnRV_paired_eqZero_and (hγ : AdmissibleWtAndNot_mem p γ) (v) : DependsOnRV (paired X Y) (eqZeroAddOne S γ X Y v) ∧ DependsOnRV (paired X Y) (one9 S γ X Y v) :=
  eqZero_and_one S hE (fun x y hx hy => (zeroZero_abs_dependsOnRV_and _).1.box x hx y hy)
    (fun _ hj _ x2 fn => ((S.eqvIs3 hγ hj).eqv.dependsOnRV x2).mono fn) v
theorem zero_le_inner__eqZero (hγ : AdmissibleWtAndNot_mem p γ) {u : W.M.F} (hu : ExistsDependsOnRVCoordsOn u) (v) :
    0 ≤ inner_ u (eqZeroAddOne S γ X Y v) ∧ 0 ≤ inner_ u (one9 S γ X Y v) :=
  eqZero_and_one S hE (P := fun x => 0 ≤ inner_ u x) (fun x y hx hy => (add_nonneg hx hy).trans (inner__add_inner__inner_ u x y))
    (fun _ hj _ x2 _ => zero_le_inner_8 S hγ hj x2 hu) v

theorem nrm_zero_zeroFbar_eqZero_pow_le_inner_ (hγ : AdmissibleWtAndNot_mem p γ) (hγ' : AdmissibleWtAndNot_mem p γ') (le : γ ≤ γ') :
    nrm (zero7 p (zeroFbarOnePoint p) (eqZeroAddOne S γ X Y)) ^ 2 ≤ inner_ (zero7 p (zeroFbarOnePoint p) (eqZeroAddOne S γ X Y)) (zero7 p (zeroFbarOnePoint p) (eqZeroAddOne S γ' X Y)) ∧
    nrm (zero7 p (zeroFbarOnePoint p) (one9 S γ X Y)) ^ 2 ≤ inner_ (zero7 p (zeroFbarOnePoint p) (one9 S γ X Y)) (zero7 p (zeroFbarOnePoint p) (one9 S γ' X Y)) := by
  have Pred41 : AdmissibleWtAndNot_mem p (γ' - γ) := hγ'.aux36 hγ.1.1
  have split : γ' = γ + (γ' - γ) := funext fun μ => (add_tsub_cancel_of_le (le μ)).symm
  constructor
  · refine nrm_zero_pow_le p (r := eqZeroAddOne S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_
    · rw [← eqZero_add_eq_eqZero S hE hγ Pred41, ← split]
    · exact ((zero_le_inner__eqZero S hE Pred41 ((dependsOnRV_frobLimit (fun v _ => (dependsOnRV_paired_eqZero_and S hE hγ v).1) s).existsDepends hE.1) v).1).trans_eq
        (inner__eq_inner_ _ _)
  · refine nrm_zero_pow_le p (r := one9 S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_
    · rw [← one_add_eq_one S hE hγ Pred41, ← split]
    · exact ((zero_le_inner__eqZero S hE Pred41 ((dependsOnRV_frobLimit (fun v _ => (dependsOnRV_paired_eqZero_and S hE hγ v).2) s).existsDepends hE.1) v).2).trans_eq
        (inner__eq_inner_ _ _)

theorem inner__eqGt_eq_mul (hγ : AdmissibleWtAndNot_mem p γ) (hγ' : AdmissibleWtAndNot_mem p γ') (s : ZMod p) :
    inner_ (eqGtAddOne S γ X Y s) (eqGtAddOne S γ' X Y s) = (8 * m + 5) * integralMulRestrictIco p γ γ' := by
  have x2 := NSGeneralPosition2.isUniform_paired_eq_gt_add_mul hE (s.val : ZMod (p ^ (m + 1)))
  have frame : ∀ {γ}, AdmissibleWtAndNot_mem p γ → S.G γ (m + 1) (m + 1) X ⊞₂ S.G γ (m + 1) (m + 1) Y =
      S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂ S.G γ (m + 1) (m + 1) Y :=
    fun hγ => by simpa only [pow_zero, one_mul] using (S.struct_zMod_pow_mul2 (i := 0) hγ le_rfl le_rfl le_rfl s.val X Y hE).symm
  obtain ⟨ℒ, flat, mem, neImpImp⟩ := eq550 S x2
  obtain ⟨hA, hY, -⟩ := isUniform_paired_iff_isUniform.1 x2
  simp only [eqGtAddOne, eqGtAddZModPow]
  rw [frame hγ, frame hγ']
  generalize (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) = A at *
  have right : ∀ {z}, z ∈ ℒ → ∀ {γ}, AdmissibleWtAndNot_mem p γ → inner_ z ((S.G γ (m + 1) (m + 1) A ⊞₂ S.G γ (m + 1) (m + 1) Y) ⊞₂
      (S.G γ (m + 1) (m + 1) A ⊞₂ S.G γ (m + 1) m Y)) = 2 * inner_ z (S.G γ (m + 1) (m + 1) A) +
        inner_ z (S.G γ (m + 1) (m + 1) Y) + inner_ z (S.G γ (m + 1) m Y) := fun hz _ hγ => by
    obtain ⟨a, b⟩ := mem hγ le_rfl
    have c := (mem hγ m.le_succ).2
    rw [flat.add _ (flat.box _ a _ b) _ (flat.box _ a _ c) _ hz, flat.add _ a _ b _ hz, flat.add _ a _ c _ hz]
    ring
  obtain ⟨a, b⟩ := mem hγ le_rfl
  have c := (mem hγ m.le_succ).2
  rw [right (flat.box _ (flat.box _ a _ b) _ (flat.box _ a _ c)) hγ', inner__eq_inner_ _ (S.G γ' _ _ A),
    inner__eq_inner_ _ (S.G γ' _ (m + 1) Y), inner__eq_inner_ _ (S.G γ' _ m Y), right (mem hγ' le_rfl).1 hγ, right (mem hγ' le_rfl).2 hγ,
    right (mem hγ' m.le_succ).2 hγ, neImpImp hγ' hγ le_rfl le_rfl, neImpImp hγ' hγ le_rfl m.le_succ,
    inner__eq_inner_ (S.G γ' _ (m + 1) Y) (S.G γ _ _ A), inner__eq_inner_ (S.G γ' _ m Y) (S.G γ _ _ A), neImpImp hγ hγ' le_rfl le_rfl,
    neImpImp hγ hγ' le_rfl m.le_succ, S.gram _ _ _ _ _ _ hγ' hγ le_rfl le_rfl hA,
    S.gram _ _ _ _ _ _ hγ' hγ le_rfl le_rfl hY, S.gram _ _ _ _ _ _ hγ' hγ le_rfl m.le_succ hY,
    S.gram _ _ _ _ _ _ hγ' hγ m.le_succ le_rfl hY, S.gram _ _ _ _ _ _ hγ' hγ m.le_succ m.le_succ hY,
    min_self, min_self, min_eq_right m.le_succ, min_eq_left m.le_succ, integralMul_eq_integralMul γ' γ]
  push_cast
  ring

theorem nrm_eqGt_pow_eq (hγ : AdmissibleWtAndNot_mem p γ) (s : ZMod p) : nrm (eqGtAddOne S γ X Y s) ^ 2 = (8 * m + 5) * integralMulRestrictIco p γ γ := by
  rw [← inner__eq_nrm_pow2, inner__eqGt_eq_mul S hE hγ hγ]
theorem dist_eqGt_pow_eq (hγ : AdmissibleWtAndNot_mem p γ) (hγ' : AdmissibleWtAndNot_mem p γ') (s : ZMod p) :
    dist (eqGtAddOne S γ X Y s) (eqGtAddOne S γ' X Y s) ^ 2 = (8 * m + 5) * integralSubPow p γ γ' := by
  rw [dist_pow_eq_pow_add, nrm_eqGt_pow_eq S hE hγ, nrm_eqGt_pow_eq S hE hγ', inner__eqGt_eq_mul S hE hγ hγ', integralSub_eq_integralMul_add hγ.1 hγ'.1]
  ring
theorem eqGt_add_eq_eqGt3 (hγ : AdmissibleWtAndNot_mem p γ) (hγ' : AdmissibleWtAndNot_mem p γ') (s : ZMod p) :
    eqGtAddOne S (γ + γ') X Y s = eqGtAddOne S γ X Y s ⊞₂ eqGtAddOne S γ' X Y s := by
  have sum := hγ.add hγ'
  have norm : nrm (eqGtAddOne S γ X Y s ⊞₂ eqGtAddOne S γ' X Y s) ^ 2 = (8 * m + 5) * integralMulRestrictIco p (γ + γ') (γ + γ') := by
    rw [nrm_pow_eq_nrm_pow_add_nrm, nrm_eqGt_pow_eq S hE hγ, nrm_eqGt_pow_eq S hE hγ', inner__eqGt_eq_mul S hE hγ hγ', integralMul_add_eq_integralMul hγ.1 hγ'.1 sum.1,
      integralMul_eq_integralMul (γ + γ') γ, integralMul_eq_integralMul (γ + γ') γ', integralMul_add_eq_integralMul hγ.1 hγ'.1 hγ.1, integralMul_add_eq_integralMul hγ.1 hγ'.1 hγ'.1, integralMul_eq_integralMul γ' γ]
    ring
  refine eq298 ((sq_le_sq₀ (zero_le_nrm _) (zero_le_nrm _)).1 ?_) ?_
  · rw [norm, nrm_eqGt_pow_eq S hE sum]
  · rw [norm, inner__eqGt_eq_mul S hE sum hγ, inner__eqGt_eq_mul S hE sum hγ', integralMul_add_eq_integralMul hγ.1 hγ'.1 sum.1, mul_add]
theorem sum_mem_inner__eqGt {ι : Type} {t : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ t, AdmissibleWtAndNot_mem p (f i)) (s : ZMod p) (u : W.M.F) :
    ∑ i ∈ t, inner_ u (eqGtAddOne S (f i) X Y s) ≤ inner_ u (eqGtAddOne S (∑ i ∈ t, f i) X Y s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have zero := nrm_eqGt_pow_eq S hE AdmissibleWtAndNot_mem.trivObj s
    rw [integralMul_zero_eq_zero, mul_zero, pow_eq_zero_iff two_ne_zero, nrm_eq_zero_iff] at zero
    rw [Finset.sum_empty, Finset.sum_empty, zero, inner__zero_eq_zero3]
  | insert a t ha ih =>
    have ht : ∀ i ∈ t, AdmissibleWtAndNot_mem p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, eqGt_add_eq_eqGt3 S hE (hf a (Finset.mem_insert_self a t)) (AdmissibleWtAndNot_mem.aux16 ht)]
    exact (add_le_add le_rfl (ih ht)).trans (inner__add_inner__inner_ ..)

end CoreLib.JetTheory.NSAddEq2
