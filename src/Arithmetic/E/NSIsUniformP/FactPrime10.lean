import Arithmetic.E.NSIsUniformP.EqCastSuccAdd
import Arithmetic.E.NSIsUniformP.ZeroEqGtZeroFinsetEqGtToNNRealSmul
import Arithmetic.CoreLib.ModP.IsUniformPairedImpEqGt
import Arithmetic.CoreLib.ModP.AdmissibleWtMemIco

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone

namespace FactPrimeNeZero22

theorem le_mul9 {η η' l ρ μ : ℝ} (hl : 0 ≤ l) (hρ : 1 ≤ ρ) (hη : η = η' + 2 / ρ) (hμ : μ ∈ window η' l) :
    l ≤ ρ * (fn235 η l μ : ℝ) := by
  obtain ⟨h₁, h₂⟩ := hμ
  have ρ₀ : 0 < ρ := by linarith
  have key : l / ρ ≤ min (upperEnd η l - μ) (2 * μ - 2 * lo η l) := by
    simp only [lo, upperEnd] at h₁ h₂ ⊢
    subst hη
    have e₁ : l * (1 + (η' + 2 / ρ) / 2) = l * (1 + η' / 2) + l / ρ := by ring
    have e₂ : l * (1 - (η' + 2 / ρ) / 4) = l * (1 - η' / 4) - l / ρ / 2 := by ring
    rw [e₁, e₂]
    exact le_min (by linarith) (by linarith)
  rw [fn235, Real.coe_toNNReal _ ((div_nonneg hl ρ₀.le).trans key)]
  calc l = ρ * (l / ρ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key ρ₀.le

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense]

theorem nrm_le2 {m n : ℕ} {x : OmegaImpZMod W m} (hx : EqvIsUniformImp x) (hle : Le x (ofRV W)) {E : Omega → ZMod (p ^ m)} (hE : IsUniform E)
    (hm : m ≤ n) {t : ℝ} (ht : 0 ≤ t) (hn : n * Real.log p ≤ t ^ 2) : nrm (x E) ≤ t := by
  refine (nrm_le_sqrt_log hx hle hE).trans ?_
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p)
  have : (m : ℝ) * Real.log p ≤ t ^ 2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) lp).trans hn
  exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq ht)

end FactPrimeNeZero22
open FactPrimeNeZero22

theorem factPrime45 : FactPrimeNeZero22 := by
  intro p _ _ W _ n j l ρ t J η η' D L hN hη x2 hρ he hj
  have hp := hN.le2
  obtain ⟨O, hG', -, -⟩ := L.step j
  have hG := L.good j
  have hx₀ : O.Lift (l : ℝ).toNNReal ((window η' l).indicator fun _ => (l : ℝ).toNNReal)
      fun E => (l : ℝ).toNNReal • L.G (j + 1) E := by
    have := hG'.smul x2 hG (l : ℝ).toNNReal
    convert this using 1
    · simp
    · funext μ
      by_cases hμ : μ ∈ window η' l <;> simp [windowInd, hμ]
  obtain ⟨q, hq, h6⟩ := zero_eqGt_zeroFinset_eq_gt_toNNReal_smul (S := window η' l) O x2 hG hη (by exact measurableSet_Ioo) hx₀
  have hx : O.Lift l ((window η' l).indicator fun _ => l) fun E => l • L.G (j + 1) E := by
    simpa only [Real.toNNReal_coe] using hx₀
  simp only [Real.toNNReal_coe] at h6
  have h8 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : 0 ≤ t := by linarith [hN.entropy.2.1]
  have mono : Le (fun E => l • L.G (j + 1) E) fun E => ρ • q E := by
    refine hx.mono x2 hG (hq.smul x2 hG ρ) ?_ fun μ _ => ?_
    · have e0 := hη.zeroLt6
      have hi₀ : 0 ≤ upperEnd η l := by rw [upperEnd]; nlinarith [l.2]
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, upperEndToNNRealDef, Real.coe_toNNReal _ hi₀]
      have a : (l : ℝ) ≤ upperEnd η l := by rw [upperEnd]; nlinarith [l.2]
      nlinarith
    · by_cases hμ : μ ∈ window η' l
      · simp only [Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul]
        rw [← NNReal.coe_le_coe, NNReal.coe_mul]
        exact le_mul9 l.2 h8 he hμ
      · simp [Set.indicator_of_notMem hμ]
  have up := hG.bigSum_eq_gt_lt x2 j.le_succ
  have hl := O.lift_zero_eq_gt_smul_add_one x2 hG l
  have hy := O.lift_zero_eq_gt_smul_add_one x2 hG (upperEndToNNRealDefToNNGe η l)
  refine ⟨q, ⟨⟨hG'.eqvIsEqvIsEqvIs, hG.eqvIsEqvIsEqvIs, hq.eqvIsEqvIsEqvIs⟩, ⟨by simpa using hG'.le, hG.ofRV4 x2, hq.le⟩, ?_⟩, mono⟩
  intro Δ A₁ A₂ Z c hA hi hc
  obtain ⟨-, x3, -⟩ := isUniform_paired_iff_isUniform.1 hA
  have shift : EqEq.IsUniformPairedImpEqGt (fun E => l • L.G (j + 1) E) (fun E => l • (L.G j).up (j + 1) E) :=
    fun _ _ hL => hx.shift x2 hG le_rfl hL
  have h9 : EqEq.IsUniformPairedImpEqGt q (fun E => upperEndToNNRealDefToNNGe η l • (L.G j).up (j + 1) E) :=
    fun _ _ hL => hq.shift x2 hG le_rfl hL
  have label : ∀ v, fn225 (fun E => l • L.G (j + 1) E) (fun E => l • (L.G j).up (j + 1) E) A₁ A₂
      (EqEq.fn144 p (zeroDefGe v)) = l • L.G (j + 1) (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ l • (L.G j).up (j + 1) A₂ :=
    fun v => shift.eq_addMul2 hA _
  have absEqZeroAdd : EqEq.fn144 p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [EqEq.fn144]
  have hu := EqEq.eqGt_eq_eqGt11 label 6
  have ext := (EqEq.injective_eq (EqEq.injective_eq_gt_zeroDef hp)).extend_apply c fun _ => 0
  have add : eqGt5 p (fun v => (zeroDefGe v : ℤ))
      (fun v => (l • L.G (j + 1) (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ l • (L.G j).up (j + 1) A₂) ⊞₂ c v) 6 =
      eqGt5 p (fun v => (zeroDefGe v : ℤ)) (fun v => l • L.G (j + 1) (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ l • (L.G j).up (j + 1) A₂) 6 ⊞₂
        eqGt5 p (fun v => (zeroDefGe v : ℤ)) c 6 := by
    rw [EqEq.eqGt_eq_eqGt11 (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label v) (ext v), EqEq.eqGt_eq_eqGt11 ext]
    refine (hx.eqGt_eq_gt_eq_gt_smul_add x2 hG hA _ hi _ (fun v fn94 => ?_) _).trans (congrArg (· ⊞₂ _) hu.symm)
    obtain ⟨i, rfl⟩ : ∃ i, EqEq.fn144 p (zeroDefGe i) = v := by simpa [EqEq.fn6] using fn94
    exact (ext i).symm ▸ hc i
  set U := eqGt5 p (fun v => (zeroDefGe v : ℤ))
    (fun v => l • L.G (j + 1) (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ l • (L.G j).up (j + 1) A₂) 6
  have h10 : zero3 W (mulSubDiv η l) U = q (addMul A₁ A₂ 6) ⊞₂ upperEndToNNRealDefToNNGe η l • (L.G j).up (j + 1) A₂ := by
    have h11 : zero3 W (mulSubDiv η l) (eqGtEq5 p (zeroFinsetZMod p) (fn225 (fun E => l • L.G (j + 1) E)
        (fun E => l • (L.G j).up (j + 1) E) A₁ A₂) ((6 : ZMod p) : OnePoint (ZMod p))) =
        fn225 q (fun E => upperEndToNNRealDefToNNGe η l • (L.G j).up (j + 1) E) A₁ A₂ ((6 : ZMod p) : OnePoint (ZMod p)) := h6 A₁ A₂ hA
    rw [← absEqZeroAdd, ← EqEq.eq_gt_zeroDef_eq, ← hu, h9.eq_addMul2 hA] at h11
    exact h11
  obtain ⟨x4, -, iL⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hA 6)
  have i1 : InPolar (zero3 W (mulSubDiv η l) U) := h10 ▸
    (projAbs_eq_projAbs_and iL (hq.eqvIsEqvIsEqvIs.inPolar _ x4) (hq.eqvIsEqvIsEqvIs.eqv.dependsOnRV x4) (hy.eqvIsEqvIsEqvIs.eqv.dependsOnRV x3)).2 (hy.eqvIsEqvIsEqvIs.inPolar _ x3)
  have i2 : InPolar U := by
    have := (hx.bigSum_add_one_eqGt x2 hG hA (zeroFinsetZMod p) (NSFn2.zeroFinset_card_eq x2).ge (NSFn2.zMod_onePoint_zMod_not_mem x2)).2 0
    rw [hu, EqEq.eq_gt_zeroDef_eq, absEqZeroAdd]
    simpa using this
  have h14 : ∀ v : Fin 3, DependsOnRV (paired A₁ A₂) (l • L.G (j + 1) (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ l • (L.G j).up (j + 1) A₂) :=
    fun v => dependsOnRV2 ((hx.eqvIsEqvIsEqvIs.eqv.dependsOnRV (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hA _)).1).mono
      (factorsThru_addMul (NSLam.factorsThru_paired3 _ _) (NSLam.factorsThru_paired _ _) _))
      ((hl.eqvIsEqvIsEqvIs.eqv.dependsOnRV x3).mono (NSLam.factorsThru_paired _ _))
  have box := dist_zero_powMul_zero hA hi (dependsOnRV_eqGt (injective_eq_gt_zeroDef_algebraicClosure_zMod hp) h14 6) (dependsOnRV_eqGt (injective_eq_gt_zeroDef_algebraicClosure_zMod hp) hc 6) (mulSubDiv η l) i2 i1
  dsimp only [fn295]
  rw [add, ← h10]
  refine box.trans (mul_le_mul_of_nonneg_right ?_ (zero_le_nrm _))
  have lt : ∀ v : Fin 3, nrm (l • L.G (j + 1) (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ l • (L.G j).up (j + 1) A₂) ≤ 2 * l * t := by
    intro v
    have a := nrm_le2 hG'.eqvIsEqvIsEqvIs (by simpa using hG'.le) (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hA (zeroDefGe v))).1 hj ht hN.entropy.1
    have b := nrm_le2 up.1 up.2.2.1 x3 hj ht hN.entropy.1
    refine (nrm_le_nrm_add_nrm _ _).trans ?_
    rw [nrm_smul_eq_mul_nrm, nrm_smul_eq_mul_nrm]
    nlinarith [l.2]
  have h15 : nrm U ≤ 6 * l * t := by
    refine (nrm_eqGt_le_sum p (injective_eq_gt_zeroDef_algebraicClosure_zMod hp) _ 6).trans ?_
    refine (Finset.sum_le_sum fun v _ => lt v).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p)
  have hH : √(H (paired A₁ A₂)) ≤ 3 / 2 * t := by
    rw [hA.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hj' : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    have : ((j + 1 : ℕ) : ℝ) * Real.log p ≤ t ^ 2 := (mul_le_mul_of_nonneg_right hj' lp).trans hN.entropy.1
    refine (Real.sqrt_le_sqrt (by nlinarith : _ ≤ (3 / 2 * t) ^ 2)).trans_eq (Real.sqrt_sq (by positivity))
  have hθ : (mulSubDiv η l : ℝ) ≤ 2 * l := by exact_mod_cast hN.le.1
  have x5 := mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  nlinarith
