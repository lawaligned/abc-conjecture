import Arithmetic.E.NSIsUniformP.EqCastSuccAdd
import Arithmetic.CoreLib.ModP.InPolarEqGtZeroFinsetEq
import Arithmetic.CoreLib.ModP.IsUniformPairedImpEqGt
import Arithmetic.CoreLib.ModP.LiftToNNRealEqGt

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone

namespace FactPrimeNeZero23
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} [W.IsDense] {D : ImpGeZeroImpOmega W} {η l : ℝ}

omit [W.IsDense] in
theorem ofRV4 (L : Zero4 D η l) (j : ℕ) : Le (L.G j) (ofRV W) := by
  cases j with
  | zero => rw [L.zero]; intro E E' _; rfl
  | succ k =>
    obtain ⟨O, hG', -, -⟩ := L.step k
    simpa using hG'.le

theorem aux298 (h : ModP.Struct39 p η l) (L : Zero4 D η l) (j : ℕ) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    EqvIsUniformImp (aux28 W l.toNNReal fun E => ρ • L.q j E) ∧
      Le (aux28 W l.toNNReal fun E => ρ • L.q j E) fun E => l.toNNReal • L.G (j + 1) E := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hm := O.lift_toNNReal_eq_gt h hG hq hρ
  obtain ⟨S, -, hA, hS⟩ := NSAux15.measurableSet_and_window_subset h hG hG' (x := L.G (j + 1)) (Or.inr rfl)
  refine ⟨hm.eqvIsEqvIsEqvIs, hm.mono h hG hS le_rfl fun μ _ => ?_⟩
  by_cases hμ : μ ∈ window η l
  · rw [Set.indicator_of_mem (hA hμ)]
    exact inf_le_left
  · have : fn235 η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.le201 μ).2.1 e))
    simp [this]


omit [NeZero p] [W.IsDense] in
private theorem eq_addMul2 {j : ℕ} (x y : OmegaImpZMod W (j + 1)) (A₁ A₂ : Omega → ZMod (p ^ (j + 1))) {s : ℕ} (hs : s < p) :
    fn225 x y A₁ A₂ (EqEq.fn144 p s) = x (addMul A₁ A₂ s) ⊞₂ y A₂ := by
  have e : ((s : ZMod p)).val = s := ZMod.val_cast_of_lt hs
  simp only [fn225, EqEq.fn144, Int.cast_natCast]
  have hl : addMul A₁ A₂ (s : ℤ) = fun ω => A₁ ω + (s : ZMod (p ^ (j + 1))) * A₂ ω := funext fun ω => by simp [addMul]
  simp only [absInftyEq, absInftyEqGtAbs, e, hl]

omit [Fact p.Prime] [NeZero p] [W.IsDense] in
private theorem log_le {j n : ℕ} (hp : 1 ≤ p) (hj : j < n) {t : ℝ} (hn : n * Real.log p ≤ t ^ 2) :
    (j + 1) * Real.log p ≤ t ^ 2 := by
  have : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  have lp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  nlinarith

def fn127 (L : Zero4 D η l) (j : ℕ) (A₁ A₂ : Omega → ZMod (p ^ (j + 1))) (v : Fin 3) : W.M.F :=
  l.toNNReal • ofRVPDigitZero (L.G j) (addMul A₁ A₂ (zeroDefGe v)) ⊞₂ l.toNNReal • (L.G j).up (j + 1) A₂

theorem split (h : ModP.Struct39 p η l) (L : Zero4 D η l) {j n : ℕ} (hp : 7 ≤ p) (hj : j < n) {t : ℝ}
    (hn : n * Real.log p ≤ t ^ 2) (ht : 0 ≤ t) (hθ : (mulSubDiv η l : ℝ) ≤ 2 * l) {Δ : Type} (A₁ A₂ : Omega → ZMod (p ^ (j + 1)))
    (Z : Omega → Δ) (c : Fin 3 → W.M.F) (hE : IsUniform (paired A₁ A₂)) (hi : Indep (paired A₁ A₂) Z) (hc : ∀ v, DependsOnRV Z (c v)) :
    dist (fn295 (mulSubDiv η l) fun v => fn127 L j A₁ A₂ v ⊞₂ c v)
      ((L.q j (addMul A₁ A₂ 6) ⊞₂ upperEndToNNRealDefToNNGe η l • (L.G j).up (j + 1) A₂) ⊞₂ fn295 (mulSubDiv η l) c) ^ 2 ≤
        20 * l * t * nrm (projAbsRenSmul (fn295 (mulSubDiv η l) c)) := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hl : 0 ≤ l := by linarith [h.field51]
  obtain ⟨S, hS, hA, hx⟩ := NSAux15.measurableSet_and_window_subset h hG hG' (x := ofRVPDigitZero (L.G j)) (Or.inl rfl)
  obtain ⟨inPolar, h6⟩ := NSAux15.inPolar_eqGt_zeroFinset_eq h hG hq hS hA hx hE
  set x := fn127 L j A₁ A₂ with x2
  set X := fn225 (fun E => l.toNNReal • ofRVPDigitZero (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂
  have lt : ∀ v : Fin 3, zeroDefGe v < p := fun v => by fin_cases v <;> simp [zeroDefGe] <;> omega
  have h8 : ∀ v : Fin 3, X (EqEq.fn144 p (zeroDefGe v)) = x v := fun v => by
    exact eq_addMul2 (fun E => l.toNNReal • ofRVPDigitZero (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂ (lt v)
  set c' := Function.extend (fun v : Fin 3 => EqEq.fn144 p (zeroDefGe v)) c fun _ => 0
  have ext : ∀ v, c' (EqEq.fn144 p (zeroDefGe v)) = c v :=
    (EqEq.injective_eq (EqEq.injective_eq_gt_zeroDef hp)).extend_apply c _
  have absEqZeroAdd : EqEq.fn144 p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [EqEq.fn144]
  have hx₁ : eqGt5 p (fun v => (zeroDefGe v : ℤ)) x 6 = eqGtEq5 p (zeroFinsetZMod p) X (6 : ZMod p) := by
    rw [EqEq.eqGt_eq_eqGt11 h8, EqEq.eq_gt_zeroDef_eq, absEqZeroAdd]
  have hc₁ : eqGt5 p (fun v => (zeroDefGe v : ℤ)) c 6 = eqGtEq5 p (zeroFinsetZMod p) c' (6 : ZMod p) := by
    rw [EqEq.eqGt_eq_eqGt11 ext, EqEq.eq_gt_zeroDef_eq, absEqZeroAdd]
  have hy : ∀ v ∈ zeroFinsetZMod p, DependsOnRV Z (c' v) := fun v fn94 => by
    rw [← EqEq.eq_gt_zeroDef_eq] at fn94
    obtain ⟨i, rfl⟩ : ∃ i, EqEq.fn144 p (zeroDefGe i) = v := by simpa [EqEq.fn6] using fn94
    exact (ext i).symm ▸ hc i
  have box := hx.eqGt_eq_gt_eq_gt_smul_add h hG hE (zeroFinsetZMod p) hi c' hy (6 : ZMod p)
  have hsum : eqGt5 p (fun v => (zeroDefGe v : ℤ)) (fun v => x v ⊞₂ c v) 6 =
      eqGt5 p (fun v => (zeroDefGe v : ℤ)) x 6 ⊞₂ eqGt5 p (fun v => (zeroDefGe v : ℤ)) c 6 := by
    rw [hx₁, hc₁, ← box, EqEq.eqGt_eq_eqGt11 (w := fun s => X s ⊞₂ c' s) (fun v => by simp only [h8, ext]),
      EqEq.eq_gt_zeroDef_eq, absEqZeroAdd]
  set u₁ := eqGt5 p (fun v => (zeroDefGe v : ℤ)) x 6
  set powMulAddPowAdd := eqGt5 p (fun v => (zeroDefGe v : ℤ)) c 6
  have x3 := (isUniform_paired_iff_isUniform.1 hE).2.1
  have d4 : DependsOnRV A₂ ((L.G j).up (j + 1) A₂) := (O.lift_one_zero_add h hG).eqvIsEqvIsEqvIs.eqv.dependsOnRV x3
  have fx : ∀ v, DependsOnRV (paired A₁ A₂) (x v) := fun v => NSIsValid.dependsOnRV2
    (NSIsValid.dependsOnRV_smul2 (((O.lift_one_ofRVP h hG).eqvIsEqvIsEqvIs.eqv.dependsOnRV (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hE _)).1).mono
      (factorsThru_addMul (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.snd e) _)) _) (NSIsValid.dependsOnRV_smul2 (d4.mono fun _ _ e => congrArg Prod.snd e) _)
  have h9 : zero3 W (mulSubDiv η l) u₁ = L.q j (addMul A₁ A₂ 6) ⊞₂ upperEndToNNRealDefToNNGe η l • (L.G j).up (j + 1) A₂ := by
    rw [hx₁]
    refine h6.trans ?_
    have e := eq_addMul2 (L.q j) (fun E => upperEndToNNRealDef η l • (L.G j).up (j + 1) E) A₁ A₂ (s := 6) (by omega)
    simp only [Nat.cast_ofNat] at e
    rw [← absEqZeroAdd]
    exact e
  obtain ⟨x4, -, iL⟩ := isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hE 6)
  have i1 : InPolar u₁ := by rw [hx₁]; exact inPolar
  have i2 : InPolar (zero3 W (mulSubDiv η l) u₁) := by
    rw [h9]
    exact (projAbs_eq_projAbs_and iL (hq.eqvIsEqvIsEqvIs.inPolar _ x4) (hq.eqvIsEqvIsEqvIs.eqv.dependsOnRV x4) (NSIsValid.dependsOnRV_smul2 d4 _)).2
      (((O.lift_one_zero_add h hG).eqvIsEqvIsEqvIs.inPolar _ x3).smul _)
  have key := dist_zero_powMul_zero hE hi (dependsOnRV_eqGt (injective_eq_gt_zeroDef_algebraicClosure_zMod hp) fx 6) (dependsOnRV_eqGt (injective_eq_gt_zeroDef_algebraicClosure_zMod hp) hc 6) (mulSubDiv η l) i1 i2
  rw [h9] at key
  have h10 := log_le (by omega) hj hn
  have h11 : ∀ {y : OmegaImpZMod W (j + 1)}, EqvIsUniformImp y → Le y (ofRV W) → ∀ E, IsUniform E → nrm (y E) ≤ t := fun hy hle E x5 =>
    (nrm_le_sqrt_log hy hle x5).trans (by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      push_cast
      exact (Real.sqrt_le_sqrt h10).trans (Real.sqrt_sq ht).le)
  have h14 : ∀ v, nrm (x v) ≤ 2 * l * t := fun v => by
    refine (NSIsValid.nrm_le_nrm_add_nrm _ _).trans ?_
    rw [nrm_smul_eq_mul_nrm, nrm_smul_eq_mul_nrm, Real.coe_toNNReal _ hl]
    have a := h11 (O.lift_one_ofRVP h hG).eqvIsEqvIsEqvIs (by simpa using (O.lift_one_ofRVP h hG).le) _ (isUniform_paired_iff_isUniform.1 (isUniform_paired_addMul hE (zeroDefGe v))).1
    have b := h11 (O.lift_one_zero_add h hG).eqvIsEqvIsEqvIs (by simpa using (O.lift_one_zero_add h hG).le) _ x3
    nlinarith
  have hu₁ : nrm u₁ ≤ 6 * l * t := (nrm_eqGt_le_sum p (injective_eq_gt_zeroDef_algebraicClosure_zMod hp) x 6).trans (by
    rw [Fin.sum_univ_three]
    linarith [h14 0, h14 1, h14 2])
  have hH : √(H (paired A₁ A₂)) ≤ 3 / 2 * t := by
    refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq (by positivity)).le
    rw [hE.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have h15 : (mulSubDiv η l : ℝ) * √(H (paired A₁ A₂)) ≤ 2 * l * (3 / 2 * t) :=
    mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  change dist (zero3 W (mulSubDiv η l) (eqGt5 p (fun v => (zeroDefGe v : ℤ)) (fun v => x v ⊞₂ c v) 6)) _ ^ 2 ≤ _
  rw [hsum]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (zero_le_nrm _))
  nlinarith [mul_nonneg hl ht]

end FactPrimeNeZero23
theorem factPrime20 : FactPrimeNeZero23 := by
  intro p _ _ W _ n j l ρ t J η D L hN h hj hρ
  have hl : ((l : ℝ)).toNNReal = l := Real.toNNReal_coe
  obtain ⟨O, -, hq, -⟩ := L.step j
  have hG := L.good j
  obtain ⟨nm, h6⟩ := FactPrimeNeZero23.aux298 h L j hρ
  rw [hl] at nm h6
  refine ⟨⟨⟨(O.lift_one_ofRVP h hG).eqvIsEqvIsEqvIs, hG.eqvIsEqvIsEqvIs, hq.eqvIsEqvIsEqvIs⟩, ⟨by simpa using (O.lift_one_ofRVP h hG).le, FactPrimeNeZero23.ofRV4 L j, hq.le⟩,
    fun A₁ A₂ Z c hE hi hc => ?_⟩, nm, h6⟩
  have e := FactPrimeNeZero23.split h L hN.le2 hj hN.entropy.1 (by linarith [hN.entropy.2.1]) (by exact_mod_cast hN.le.1)
    A₁ A₂ Z c hE hi hc
  simpa only [FactPrimeNeZero23.fn127, hl] using e

end Arithmetic2.E.NSIsUniformP
