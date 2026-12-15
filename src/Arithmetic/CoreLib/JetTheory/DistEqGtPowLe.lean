module
public import Arithmetic.CoreLib.JetTheory.InnerEqZeroOfExistsSet
public import Arithmetic.CoreLib.JetTheory.PredBigSumUnivEq
public import Arithmetic.CoreLib.JetTheory.IsProbabilityMeasureAndMapEqAnd
import Arithmetic.CoreLib.JetTheory.ConeExistsLe
import Arithmetic.CoreLib.NSAbsFinEq.EqComb

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace CoreLib.JetTheory
open MetricCone ModP
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {D : ImpGeZeroImpOmega W}
namespace ImpImp4
variable (S : ImpImp4 D)

def eqGt3 (γ : ℝ → ℝ≥0) (n : ℕ) : NSAbsFinEq.Struct71 W n := fun E a =>
  bigSum Finset.univ fun α => bigSum Finset.univ fun j : Fin n => a (α, j) • S.G γ n (j + 1) (E α)

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]
  {E : σ → Omega → ZMod (p ^ n)}

omit [W.IsDense] [DecidableEq σ] in
private theorem eqGt_eq_bigSum_univ (γ : ℝ → ℝ≥0) (E : σ → Omega → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    S.eqGt3 γ n E a = bigSum Finset.univ fun α => S.fn215 γ n (fun j => a (α, j)) (E α) := rfl

omit [W.IsDense] in
private theorem eqGt_unit_eq_gt_eq_gt (γ : ℝ → ℝ≥0) (E : Omega → ZMod (p ^ n)) (a : Unit × Fin n → ℝ≥0) :
    S.eqGt3 γ n (fun _ : Unit => E) a = S.fn215 γ n (fun j => a ((), j)) E := by
  rw [eqGt_eq_bigSum_univ, Finset.univ_unique, bigSum_eq4]

omit [W.IsDense] [DecidableEq σ] in
private theorem smulEq2 (γ : ℝ → ℝ≥0) (E : σ → Omega → ZMod (p ^ n)) (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) :
    S.eqGt3 γ n E (t • a) = t • S.eqGt3 γ n E a := by
  rw [eqGt_eq_bigSum_univ, eqGt_eq_bigSum_univ, smul_bigSum_eq_bigSum_eq_gt_smul]
  exact bigSum_eq_bigSum4 fun α _ => S.smul_eq_smul25 γ t _ _

private theorem add_eq_add (hγ : AdmissibleWtAndNot_mem p γ) (hE : IsUniform fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    S.eqGt3 γ n E (a + b) = S.eqGt3 γ n E a ⊞₂ S.eqGt3 γ n E b := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.inner__eq_zero_of_exists_set hE
  have isUniform := (isUniform_eq_gt_iff.1 hE).1
  rw [eqGt_eq_bigSum_univ, eqGt_eq_bigSum_univ, eqGt_eq_bigSum_univ, ← flat.bigSum_eq_bigSum_eq_gt (fun α _ => mem α _ (S.cone_existsLe2 hγ (isUniform α) _))
    fun α _ => mem α _ (S.cone_existsLe2 hγ (isUniform α) _)]
  exact bigSum_eq_bigSum4 fun α _ => S.add_eq20 hγ (isUniform α) _ _

theorem eqGt_single_eq_smul (hγ : AdmissibleWtAndNot_mem p γ) (hE : IsUniform fun ω α => E α ω) (α : σ) (j : Fin n) :
    S.eqGt3 γ n E (Pi.single (α, j) 1) = S.G γ n (j + 1) (E α) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.inner__eq_zero_of_exists_set hE
  have isUniform := (isUniform_eq_gt_iff.1 hE).1
  rw [eqGt_eq_bigSum_univ, flat.bigSum_eq3 (Finset.mem_univ α) (mem α _ (S.cone_existsLe2 hγ (isUniform α) _)) fun β _ e => by
    rw [← S.zero_eq_zero18 γ (E β)]
    exact congrArg (S.fn215 γ n · (E β)) (funext fun k => by simp [e]),
    S.eq_smul_add_one hγ (isUniform α) j fun k e => by simp [e], Pi.single_eq_same, one_smul]

private theorem inner__eq_sum_mul (hγ : AdmissibleWtAndNot_mem p γ) (hγ' : AdmissibleWtAndNot_mem p γ') (hE : IsUniform fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    inner_ (S.eqGt3 γ n E a) (S.eqGt3 γ' n E b) = ∑ x, ∑ y, (a x : ℝ) * NSAbsFinEq.eqMin σ n (integralMulRestrictIco p γ γ') x y * b y := by
  obtain ⟨ℒ, flat, mem, -, neImpImp⟩ := S.inner__eq_zero_of_exists_set hE
  have isUniform := (isUniform_eq_gt_iff.1 hE).1
  rw [eqGt_eq_bigSum_univ, eqGt_eq_bigSum_univ, flat.inner__bigSum_eq_sum_mem_sum_mem (fun α _ => mem α _ (S.cone_existsLe2 hγ (isUniform α) _))
    fun α _ => mem α _ (S.cone_existsLe2 hγ' (isUniform α) _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun β _ e =>
    neImpImp α β _ _ e.symm (S.cone_existsLe2 hγ (isUniform α) _) (S.cone_existsLe2 hγ' (isUniform β) _), S.inner__eq_sum_fin2 hγ hγ' (isUniform α)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun β _ e => by
    simp [NSAbsFinEq.eqMin, e.symm]]
  simp [NSAbsFinEq.eqMin]

private theorem inPolar_eqGt_and_dependsOnRV_eq_gt_eqGt (hγ : AdmissibleWtAndNot_mem p γ) (hE : IsUniform fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    InPolar (S.eqGt3 γ n E a) ∧ DependsOnRV (fun ω α => E α ω) (S.eqGt3 γ n E a) :=
  let ⟨_, flat, mem, hN, _⟩ := S.inner__eq_zero_of_exists_set hE
  hN _ (flat.bigSum_mem fun α _ => mem α _ (S.cone_existsLe2 hγ ((isUniform_eq_gt_iff.1 hE).1 α) _))

private theorem eqGt_eq_eqGt_comp_eq_gt_one (hγ : AdmissibleWtAndNot_mem p γ) (hE : IsUniform fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    S.eqGt3 γ n E a = S.eqGt3 γ n (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.inner__eq_zero_of_exists_set hE
  exact flat.bigSum_univ_eq_bigSum (u := fun α => S.fn215 γ n (fun j => a (α, j)) (E α)) i
    (fun α => mem α _ (S.cone_existsLe2 hγ ((isUniform_eq_gt_iff.1 hE).1 α) _)) fun α hα => by
      rw [show (fun j => a (α, j)) = 0 from funext fun j => ha (α, j) hα, zero_eq_zero18]

private theorem eqGt_eq_gt_eq_gt_bigSum_erase (hγ : AdmissibleWtAndNot_mem p γ) (hE : IsUniform fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.eqGt3 γ n E a = (S.fn215 γ n (fun j => a (α, j)) (E α) ⊞₂ S.fn215 γ n (fun j => a (β, j)) (E β)) ⊞₂
      bigSum ((Finset.univ.erase α).erase β) fun δ => S.fn215 γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.inner__eq_zero_of_exists_set hE
  flat.bigSum_univ_eq (u := fun δ => S.fn215 γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.cone_existsLe2 hγ ((isUniform_eq_gt_iff.1 hE).1 δ) _)

private theorem update_eq_gt_mul_add_mul (hγ : AdmissibleWtAndNot_mem p γ) (hE : IsUniform fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) {α β : σ} (e : α ≠ β)
    (u : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (ha : ∀ m, NSAbsFinEq.fn162 (fun j => a (α, j)) m ≤ NSAbsFinEq.fn162 (fun j => a (β, j)) m) :
    S.eqGt3 γ n (Function.update E α fun ω => u * E α ω + χ * E β ω) a = S.eqGt3 γ n E a := by
  have two := NSGeneralPosition2.isUniform_eq_gt5 hE e
  rw [S.eqGt_eq_gt_eq_gt_bigSum_erase hγ (NSGeneralPosition2.isUniform_eq_gt_update_eq_gt_eq hE e u χ) e, S.eqGt_eq_gt_eq_gt_bigSum_erase hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, S.struct26 hγ χ ha _ _ (by simpa using NSGeneralPosition2.isUniform_eq_gt4 two u 0),
    S.eq_gt_mul_eq2 hγ _ u (isUniform_paired_iff_isUniform.1 two).1]
  refine congrArg _ (bigSum_eq_bigSum4 fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

private theorem admissibleWt_and_eqGt_bigSum (hγ : AdmissibleWtAndNot_mem p γ) (hE : IsUniform fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (δ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, AdmissibleWt p (δ α i)) ∧
      Eq7 Ξ (S.eqGt3 γ n E a) (bigSum Finset.univ fun α => fn244 D n (δ α) (E α)) := by
  have isUniform := (isUniform_eq_gt_iff.1 hE).1
  have hp : 3 ≤ p := le_trans (by norm_num) S.le20
  cases n with
  | zero =>
    refine ⟨0, 0, fun _ _ => NSGeneralPosition2.admissibleWt_zero, zero_iff_eq.2 (bigSum_eq_bigSum4 fun α _ => ?_)⟩
    rw [fn244, Finset.univ_eq_empty, bigSum_empty_eq_zero, Finset.range_zero, bigSum_empty_eq_zero]
  | succ m =>
    have one : ∀ α, mulSum ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => funext fun ω => by
      simp [mulSum, Matrix.one_apply]
    have pDigit_zero_one_zMod_pow_add_one : ∀ α i, eqGtPDigit i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = pDigit p i ∘ E α := fun α i => by
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by omega)⟩
      have d₀ : pDigit p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [pDigit]
      have d₁ : pDigit p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [pDigit, ZMod.val_one]
      funext ω
      simp [eqGtPDigit, mulSum, Matrix.one_apply, apply_ite (pDigit p 0), d₀, d₁]
    choose δ field44 imp2 using fun α => S.ge_zero_admissibleWt_and hγ (isUniform α) fun j => a (α, j)
    have := fn282 hE 1 isUnit_one δ field44 (fun α => S.fn215 γ (m + 1) (fun j => a (α, j)) (E α))
      (fun α => by rw [one]; exact (S.eqvIs8 hγ _).eqv.dependsOnRV (isUniform α)) (fun α => by rw [one]; exact imp2 α) hp
    simp only [pDigit_zero_one_zMod_pow_add_one] at this
    exact ⟨_, δ, field44, this⟩

theorem pred_eqGt2 (hγ : AdmissibleWtAndNot_mem p γ) (hE : IsUniform fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    Pred14 (S.eqGt3 γ n E a) := by
  obtain ⟨Ξ, δ, hδ, imp2⟩ := S.admissibleWt_and_eqGt_bigSum hγ hE a
  have digits := NSGeneralPosition2.isUniform_fin_eq_gt_pDigit_comp hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => pDigit p q.2 ∘ E q.1) digits
  have aux39 := pred_bigSum_univ_eq D (le_trans (by norm_num) S.le20) (E := fun q : σ × Fin n => pDigit p q.2 ∘ E q.1) digits
    (fun q => δ q.1 q.2) fun q => hδ _ _
  rw [flat.bigSum_univ_eq_bigSum_univ_eq_gt fun q => mem _ q (hδ _ _)] at aux39
  rw [bigSum_eq_bigSum4 (u := fun α => fn244 D n (δ α) (E α)) fun α _ =>
    flat.bigSum_range_eq_bigSum2 fun i hi => mem _ (α, ⟨i, hi⟩) (hδ α i)] at imp2
  rwa [Pred14, imp2.lawOn.1, imp2.lawOn.2.1]

theorem addFintype (hγ : AdmissibleWtAndNot_mem p γ) (le : ∀ μ, γ μ ≤ lam) : NSAbsFinEq.AddFintypeDecidableEq (S.eqGt3 γ n) (integralMulRestrictIco p γ γ) (integralRestrictIcoDef p γ) lam where
  add _ a b hE := S.add_eq_add hγ hE a b
  smul E t a _ := S.smulEq2 γ E t a
  gram _ a b hE := S.inner__eq_sum_mul hγ hγ hE a b
  sub _ i _ hE ha := S.eqGt_eq_eqGt_comp_eq_gt_one hγ hE i ha
  field157 E a g hE := by
    rw [eqGt_eq_bigSum_univ, smul_bigSum_eq_bigSum]
    exact bigSum_eq_bigSum4 fun α _ => (S.eqvIs8 hγ _).eqv g _ ((isUniform_eq_gt_iff.1 hE).1 α)
  eq_gt E a α β u χ e hu hE ha := by
    obtain ⟨u, rfl⟩ := hu
    exact S.update_eq_gt_mul_add_mul hγ hE a e u χ ha
  omegaImpZModPowOmega E Z f a hE ind ha := by
    rw [eqGt_unit_eq_gt_eq_gt, eqGt_unit_eq_gt_eq_gt]
    have eqv := (S.eqvIs8 hγ fun j => a ((), j)).eqv
    exact eq_gt_add_smul eqv ((S.eq_gt_lam_mul_sum_smul_ofRV hγ le _).eq_gt_smul_ofRV eqv (mul_le_of_le_one_right' ha)) hE ind f
  mod E E' a hE x2 := by
    rw [eqGt_unit_eq_gt_eq_gt, eqGt_unit_eq_gt_eq_gt]
    simpa using Struct19 (S.eqvIs8 hγ _).eqv (le_iff_le3.1 (S.eq_gt_lam_mul_sum_smul_ofRV hγ le fun j => a ((), j))) hE x2
  omegaImpZMod E Z a hE ind := by
    have mem := S.cone_existsLe2 hγ hE fun j => a ((), j)
    have sub := (S.inPolar_and_dependsOnRV_of_zeroMem_abs hE).2
    have prod := dist_pow_eq_dist4 ind (sub _ mem).1 (inPolar_ofRV3 hE.1) (sub _ (mem.box (S.aux410 E))).1 (sub _ mem).2
      (dependsOnRV_ofRV hE.1) (zeroZero_abs_dependsOnRV_and Z).1.zero (dependsOnRV_ofRV ind.2.1)
    rw [NSAbsFinEq.fn225, one_smul, eqGt_unit_eq_gt_eq_gt, ← S.inner__ofRV_eq_totalOf hγ hE]
    refine (congrArg _ (ofRV_paired_eq_ofRV ind).1).trans ?_
    simpa using prod.2.1
  fintypeDecidableEqImpOmegaImp2 _ _ _ _ := FieldSystem.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' :=
    (dist_pow_eq_dist4 ind (S.inPolar_eqGt_and_dependsOnRV_eq_gt_eqGt hγ hE a).1 (S.inPolar_eqGt_and_dependsOnRV_eq_gt_eqGt hγ hE b).1 (S.add_eq_add hγ hE a b ▸ (S.inPolar_eqGt_and_dependsOnRV_eq_gt_eqGt hγ hE _).1)
      (S.inPolar_eqGt_and_dependsOnRV_eq_gt_eqGt hγ hE a).2 (S.inPolar_eqGt_and_dependsOnRV_eq_gt_eqGt hγ hE b).2 hy.2 hy'.2).1
  mean _ a hE := (S.inPolar_eqGt_and_dependsOnRV_eq_gt_eqGt hγ hE a).1.average
  tail _ a A hE := by
    obtain ⟨int, bound⟩ := (S.pred_eqGt2 hγ hE a).pred_pred_pred_pred 2
    refine (NSAbsFinEq.NSAddFintype.mul_dist_aux_pow _ A int).trans (bound.trans_eq ?_)
    norm_num [Nat.doubleFactorial]

theorem eq_eqGt3 (hγ : AdmissibleWtAndNot_mem p γ) (hE : IsUniform fun ω α => E α ω) {x : W.M.F}
    (hx : Cone {y | ∃ α j, j ≤ n ∧ y = S.G γ n j (E α)} x) : ∃ a, x = S.eqGt3 γ n E a := by
  have zero : 0 = S.eqGt3 γ n E 0 := (bigSum_eq_zero2 fun α _ => S.zero_eq_zero18 γ (E α)).symm
  induction hx with
  | gen h =>
    obtain ⟨α, _ | j, hj, rfl⟩ := h
    · exact ⟨0, (S.zeroEqZero hγ ((isUniform_eq_gt_iff.1 hE).1 α)).trans zero⟩
    · exact ⟨_, (S.eqGt_single_eq_smul hγ hE α ⟨j, hj⟩).symm⟩
  | zero => exact ⟨0, zero⟩
  | box _ _ ih ih' =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := ih'
    exact ⟨a + b, (S.add_eq_add hγ hE a b).symm⟩
  | smul c _ ih =>
    obtain ⟨a, rfl⟩ := ih
    exact ⟨c • a, (S.smulEq2 γ E c a).symm⟩

omit [Fintype σ] in
private theorem eqMin_le_mul {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) : NSAbsFinEq.eqMin σ n κ x y ≤ n * κ := by
  rw [NSAbsFinEq.eqMin]
  split_ifs
  · have : min (x.2 : ℕ) y.2 + 1 ≤ n := (min_le_left _ _).trans_lt x.2.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hκ
  · positivity

theorem dist_eqGt_pow_le (hγ : AdmissibleWtAndNot_mem p γ) (hγ' : AdmissibleWtAndNot_mem p γ') (hE : IsUniform fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    dist (S.eqGt3 γ n E a) (S.eqGt3 γ' n E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * integralSubPow p γ γ' := by
  have nonneg : 0 ≤ integralSubPow p γ γ' := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have gram : ∀ x y, NSAbsFinEq.eqMin σ n (integralSubPow p γ γ') x y =
      NSAbsFinEq.eqMin σ n (integralMulRestrictIco p γ γ) x y + NSAbsFinEq.eqMin σ n (integralMulRestrictIco p γ' γ') x y - 2 * NSAbsFinEq.eqMin σ n (integralMulRestrictIco p γ γ') x y := fun x y => by
    simp only [NSAbsFinEq.eqMin, integralSub_eq_integralMul_add hγ.1 hγ'.1]
    split_ifs <;> ring
  calc dist (S.eqGt3 γ n E a) (S.eqGt3 γ' n E a) ^ 2
      = ∑ x, ∑ y, (a x : ℝ) * NSAbsFinEq.eqMin σ n (integralSubPow p γ γ') x y * a y := by
        rw [dist_pow_eq_pow_add, ← inner__eq_nrm_pow2, ← inner__eq_nrm_pow2, S.inner__eq_sum_mul hγ hγ hE, S.inner__eq_sum_mul hγ' hγ' hE, S.inner__eq_sum_mul hγ hγ' hE]
        simp only [gram, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ x, ∑ y, (a x : ℝ) * (n * integralSubPow p γ γ') * a y := by
        gcongr with x _ y _
        exact eqMin_le_mul nonneg x y
    _ = n * (∑ q, (a q : ℝ)) ^ 2 * integralSubPow p γ γ' := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring

private theorem comb_eq_bigSum_univ {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, window η l ⊆ iooDivDef p) (𝒥 : CombFintypeImp W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, IsUniform E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (windowInd η l) n (j + 1) E)
    (hE : IsUniform fun ω α => E α ω) (w : σ × Λ × Fin n → ℝ≥0) :
    𝒥.comb E w = bigSum Finset.univ fun q => w q • S.G (windowInd η q.2.1) n (q.2.2 + 1) (E q.1) := by
  classical
  obtain ⟨ℒ, flat, mem, -⟩ := S.inner__eq_zero_of_exists_set hE
  have single : ∀ (q : σ × Λ × Fin n) (t : ℝ≥0),
      𝒥.comb E (Pi.single q t) = t • S.G (windowInd η q.2.1) n (q.2.2 + 1) (E q.1) := fun ⟨α, l, j⟩ t => by
    rw [← h l j _ ((isUniform_eq_gt_iff.1 hE).1 α), show Pi.single (α, l, j) t = t • (Pi.single (α, l, j) 1 : _ → ℝ≥0) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], 𝒥.smulEq2 E t _ hE,
      𝒥.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => Pi.single_eq_of_ne
        (fun e => hq ⟨(), (congrArg Prod.fst e).symm⟩) _]
    congr 2
    funext q
    change (Pi.single (α, l, j) 1 : σ × Λ × Fin n → ℝ≥0) (α, q.2) = _
    simp [Pi.single_apply]
  have part : ∀ s : Finset (σ × Λ × Fin n), 𝒥.comb E (∑ q ∈ s, Pi.single q (w q)) =
      bigSum s fun q => w q • S.G (windowInd η q.2.1) n (q.2.2 + 1) (E q.1) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using 𝒥.smulEq2 E 0 0 hE
    | insert q s hq ih =>
      rw [Finset.sum_insert hq, 𝒥.add_eq_add E _ _ hE, ih, single, bigSum_insert_eq_bigSum flat hq fun q _ =>
        mem q.1 _ (S.smul_add_one (admissibleWt_windowInd3 (hΛ _ q.2.1.2)) _ _ _)]
  rw [← part, Finset.univ_sum_single]

theorem eq_eqGt_sum_mem {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, window η l ⊆ iooDivDef p) (𝒥 : CombFintypeImp W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, IsUniform E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (windowInd η l) n (j + 1) E)
    (hE : IsUniform fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    NSAbsFinEq.eq21 𝒥 E a = S.eqGt3 (∑ l ∈ Λ, (lo η l).toNNReal • windowInd η l) n E a := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.inner__eq_zero_of_exists_set hE
  have isUniform := (isUniform_eq_gt_iff.1 hE).1
  have pf : ∀ l : Λ, AdmissibleWtAndNot_mem p (windowInd η l) := fun l => admissibleWt_windowInd3 (hΛ l l.2)
  have term : ∀ α (l : Λ) (j : Fin n) (t : ℝ≥0), t • S.G (windowInd η l) n (j + 1) (E α) ∈ ℒ := fun α l j t =>
    mem α _ (S.smul_add_one (pf l) t j _)
  rw [NSAbsFinEq.eq21, S.comb_eq_bigSum_univ hΛ 𝒥 h hE, flat.bigSum_univ_eq_bigSum_univ_eq_gt fun q : σ × Λ × Fin n => term q.1 q.2.1 q.2.2 _, eqGt3]
  refine bigSum_eq_bigSum4 fun α _ => ?_
  rw [flat.bigSum_univ_eq_bigSum_univ_eq_gt fun q : Λ × Fin n => term α q.1 q.2 _, flat.bigSum_eq_gt_bigSum_eq_gt_eq fun l _ j _ => term α l j _]
  refine bigSum_eq_bigSum4 fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, S.sum_mem_eq_bigSum_eq_gt (fun (l : Λ) _ => (pf l).smul _) j.2 (isUniform α), smul_bigSum_eq_bigSum_eq_gt_smul]
  exact bigSum_eq_bigSum4 fun l _ => by rw [S.smul_eq_smul3 (pf l) _ j.2 (isUniform α), mul_smul]

end ImpImp4
end CoreLib.JetTheory
