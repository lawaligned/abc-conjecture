module

public import Arithmetic.CoreLib.ModP.IsUniformAddMulAdd
public import Arithmetic.CoreLib.ModP.LogRatioInvPowLeOne
public import Arithmetic.CoreLib.ModP.AverageEqAverageAnd
import Arithmetic.CoreLib.ModP.NonemptyValLattice

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.FintypeZeroIsValidImp
open MetricCone

section IsUniformEqGtAnd
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]

omit [NeZero q] [NeZero q'] in
theorem zMod_isUniform_toInt_and {s : Sc} (B : Box q q') {E₀ : Omega → ZMod m} (h₀ : IsUniformEqGtAnd s E₀ (toInt B.Y)) :
    ∃ E : Omega → ZMod m, IsUniformEqGtAnd s E (toInt B.Y) ∧ Indep B.X (paired B.Y E) ∧ ∀ v, permute (B.g v) E = E := by
  classical
  have loc4 : Loc B.Y := ⟨_, dependsOn_coordOf_coordIdx_finset_coordIdx_set _ _⟩
  have unit : Indep E₀ fun _ => () := ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [prOf]⟩
  obtain ⟨E, U, hd, hE, -, imp2, linFormEvensAbbrev⟩ := disjoint_and_isUniform_and_indep_and_prOf (V := zModDefOmega m (toInt B.Y))
    (loc4.aux405 fun _ _ e => by simp only [zModDefOmega, toInt, e]) h₀.1 unit B.I
  have f3 : FactorsThru E (paired B.Y (coordsOn U)) := fun _ _ e => linFormEvensAbbrev _ _ <| by
    simp only [paired, zModDefOmega, toInt, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  refine ⟨E, ⟨hE, imp2.trans h₀.2⟩, ?_, fun v => permute_eq6 f3 (funext fun ω => Prod.ext
    (congrFun (B.permuteCoordOfField v) ω) (congrFun (Renaming.permute_eq4 (B.eq_gt_eq_gt2 v) hd (dependsOn_coordsOn_set_coordIdx U)) ω))⟩
  refine (indep11 (Z' := paired B.Y (coordsOn U)) (I' := insert (coordIdx q' B.field67) U) (dependsOn_coordOf_coordIdx_finset_coordIdx_set _ _)
    (fun ω ω' h => Prod.ext (dependsOn_coordOf_coordIdx_finset_coordIdx_set _ _ fun n hn => h n ?_) (dependsOn_coordsOn_set_coordIdx U fun n hn => h n ?_)) ?_).mono
    factorsThru3 (factorsThru_paired4 factorsThru_paired3 f3)
  · simp [show n = _ by simpa using hn]
  · simp [Finset.mem_coe.1 hn]
  · rw [Finset.disjoint_singleton_left, Finset.mem_insert, not_or]
    exact ⟨B.ne, Finset.disjoint_left.1 hd (by simp)⟩

theorem prOf_le_prOf_add_prOf {A B C : Omega → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : prOf A ≤ prOf B + prOf C :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | C ω}) h).trans (measureReal_union_le _ _)

omit [NeZero m] in
theorem prOf_eq_gt_zMod {X : Omega → ZMod q} {Y : Omega → ZMod q'} {E : Omega → ZMod m} (hX : IsUniform X) (hi : Indep X Y) (v : ℕ) :
    prOf (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠ ((fn210 X (fun ω => v * toInt Y ω) ω).val : ZMod m)) ≤
      prOf (fun ω => E ω ≠ zModDefOmega m (toInt Y) ω) + v * q' / q := by
  have wrap := prOf_eq_gt_ne3 (V := fun ω => v * toInt Y ω) (m := v * q') hX
    (hi.mono factorsThru3 fun _ _ e => by simp only [toInt, e]) fun ω => by
      have : ((Y ω).val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt _).le
      simp only [toInt, Int.cast_mul, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]
      gcongr
  refine (prOf_le_prOf_add_prOf fun ω h => ?_).trans (add_le_add le_rfl wrap)
  by_contra! e
  have cast := congrArg (Int.cast : ℤ → ZMod m) e.2
  simp only [toInt, Int.cast_add, Int.cast_mul, Int.cast_natCast] at cast
  exact h (by simp only [e.1, zModDefOmega, toInt, Int.cast_natCast, cast])
end IsUniformEqGtAnd

theorem zMod_one_pow_isUniform_of_abs (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in abs5, ∀ (p : PrimeWindow C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.fn65 n C₀ (k + 1)) (s.fn65 n C₀ k), ∃ E : Omega → ZMod ((p.1 : ℕ) ^ n), IsUniformEqGtAnd s E (toInt B.Y) ∧
      Indep B.X (paired B.Y E) ∧ (∀ v, permute (B.g v) E = E) ∧ ∀ v ≤ s.powMulDef C₀ + 1,
      prOf (fun ω => eq52 p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ eq52 p.1 n (fn210 B.X (fun ω => v * toInt B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [pred_toInt_of_abs_neZero n (C₀ := C₀) (by omega), Pred4.hat, powMul_add_one_mul n h₀, le269 2] with s fn218 hat wrap tendstoAtTop p k hk B
  obtain ⟨hX, hY, hi⟩ := isUniform_paired_iff_isUniform.1 (B.isUniform (s.le187 _ _ _) (s.le187 _ _ _))
  obtain ⟨E₀, x2⟩ := hat (fn218 _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, x3, addOneMulDefEq⟩ := zMod_isUniform_toInt_and B x2
  refine ⟨E, hE, x3, addOneMulDefEq, fun v fn94 => (prOf_eq_gt_zMod hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.powMulDef C₀ + 1 : ℕ) * (s.fn65 n C₀ k : ℝ)) / s.fn65 n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)

theorem dist_le_one (n C₀ : ℕ) : ∀ᶠ s : Sc in abs5, ∀ (p : PrimeWindow C₀ s.J) (W : ModPSystem p.1) [W.IsDense]
    (T : TowerConstants2 W n s.lam s.invPow), ∀ j < n, ∀ L L', IsUniform L → IsUniform L' → prOf (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [lam_pow_mul_sqrt_of_abs_zero 2, log_one_pow_le n C₀, logRatio_invPow_le_one, le_lam 8, le269 2] with s field119 log ⟨_, hi⟩ hl tendstoAtTop p W _
    T j hj L L' hL hL' h
  have fn230 : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have imp2 := dist_le_mul_add_mul_sqrt_binEntropy (T.ltEqvIs j hj).eqv (le_iff_le3.1 (T.field141 j hj)) hL hL' h fn230
  have fn224 := field119 _ _ (by positivity) le_rfl (log p)
  have small : s.lamInvPow 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at imp2
  refine imp2.trans (le_trans ?_ (fn224.trans small))
  gcongr
  nlinarith

theorem dist_aux_le_lamInv (n C₀ : ℕ) : ∀ᶠ s : Sc in abs5, ∀ (p : PrimeWindow C₀ s.J) (W : ModPSystem p.1) [W.IsDense]
    (T : TowerConstants2 W n s.lam s.invPow), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, IsUniform (paired E₁ E₂) →
    dist (fn257 T j E₁ E₂ c) ((fn257 T j E₁ E₂ c).aux11 a) ≤ s.lamInvPow 17 := by
  filter_upwards [dist_aux_le_lamInv_of_abs_valLattice 17, logRatio_invPow_le_one, aux494, le254 (1600 * (n + 1))] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := isUniform_paired_addMul hE c
  obtain ⟨h₁, h₂, -⟩ := isUniform_paired_iff_isUniform.1 hL
  have hG : nrm (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.leIsUniformImpNrmPow j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : nrm (fn257 T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (zero_le_nrm _) (by linarith)
    linarith [nrm_le_nrm_add_nrm (T.q j (addMul E₁ E₂ c)) (upperEndToNNRealDefToNNGe s.invPow s.lam • T.G j E₂), nrm_smul_eq_mul_nrm (upperEndToNNRealDefToNNGe s.invPow s.lam) (T.G j E₂),
      T.ltIsUniformImpNrmLe j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √s.t := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.ltIsUniformPairedImpPred j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √s.t * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√s.t * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√s.t * √s.t) := by gcongr; linarith
    _ = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]

theorem upperEnd_invPow_lam_mul : ∀ᶠ s : Sc in abs5, ∀ {L : Type} [ValLattice L] (x : RFiltration L) (a : ℝ≥0), Pred42 x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * nrm x ^ 2 ≤ a ^ 2 → upperEndToNNRealDefToNNGe s.invPow s.lam * dist x (x.aux11 a) ≤ s.lamInvPow 17 := by
  filter_upwards [dist_aux_le_lamInv_of_abs_valLattice 19, mul_lam_pow_mul_lamInv_add_one 2 1 17, logRatio_invPow_le_one, aux494] with s clip lamInvPow ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have imp2 := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi imp2 dist_nonneg (by linarith)).trans (by simpa using lamInvPow)

theorem eq26 {p : ℕ} [Fact p.Prime] [NeZero p] {field54 : ModPSystem p} {n : ℕ} {lam η : ℝ} (S : Struct63 field54 n lam η)
    (L : ValLatticeTotalOfEq S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0}
    {r : ℕ} {π R : ℝ} (h6 : 0 < ϑ) (hν : Pred16 ν π) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R)
    (hr : R + ϑ ≤ r * ϑ) (g : ι → Ren) {w : S.W.M.F} (hw : StepSubEq w R) {f3 : field54.M.F} (hz : StepEqStepMulDiv f3 ϑ (r * ϑ))
    {ξ : RFiltration L.S} (hξ : L.NeAndNe ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → dist (injectiveCompSmul field54.mass ν ϑ r (fun i => g i • f3) σ 0) (S.fn271 (L.pushforwardDefRFiltration 0 ξ)) ≤
        √(err σ) + dist f3 (S.fn271 w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := nonempty_valLattice2 field54.M field54.mass
  have pos : (0 : ℝ) < ϑ := h6
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have width : 2 * (r * ϑ) * π ≤ ϑ := by
    have : r * π ≤ r ^ 3 * π := by gcongr; exact le_self_pow₀ hr₁ (by norm_num)
    nlinarith
  have fn130 : ∀ i, StepEqStepMulDiv (g i • f3) ϑ (r * ϑ) := fun i => (stepSub_imp_stepSub_smul (g i)).2 hz
  have range : ∀ i, StepSubEq (g i • w) R := fun i => (stepSub_imp_stepSub_smul (δ := 0) (g i)).1 hw
  have range' : ∀ i, StepSubEq (S.fn271 (g i • w)) (r * ϑ) := fun i => StepSubEq.mono (R := R)
    ⟨(congrArg (S.φ.app Unit) (range i).1).trans (map_top _), fun a ha =>
      (congrArg (S.φ.app Unit) ((range i).2 a ha)).trans (map_bot _)⟩ (by linarith)
  obtain ⟨ξ₁, h₁, -⟩ := L'.aux291 hν pos (by positivity) width _ fun i => (fn130 i).2
  obtain ⟨ξ₂, h₂, -⟩ := L'.aux291 hν pos (by positivity) width _ range'
  obtain ⟨err, e₀, e₁, e₂⟩ := dist_injectiveComp_pushforwardDef_pow field54.mass L' h6 hν hπ fn130 h₁
  refine ⟨err, e₀, e₁, fun σ hσ => ?_⟩
  have subLe : dist ξ₁ ξ₂ ≤ dist f3 (S.fn271 w) := (h₁.subLe h₂).trans <|
    Finset.expect_le Finset.univ_nonempty fun i _ => by rw [S.smul_eq_smul36, _root_.dist_smul]
  have compare : dist (S.fn271 (L.pushforwardDefRFiltration 0 ξ)) (L'.pushforwardDefRFiltration 0 ξ₂) ≤ 9 * √r * ϑ :=
    dist_pushforwardDef_field_le S.W.mass field54.mass S.φ S.dimOf L L' h6 hν hπ hR hr range hξ h₂ 0
  linarith [dist_triangle4_right (injectiveCompSmul field54.mass ν ϑ r (fun i => g i • f3) σ 0) (S.fn271 (L.pushforwardDefRFiltration 0 ξ)) (L'.pushforwardDefRFiltration 0 ξ₁)
    (L'.pushforwardDefRFiltration 0 ξ₂), Real.le_sqrt_of_sq_le (e₂ σ hσ 0), L'.dist_pushforwardDef_le_dist 0 ξ₁ ξ₂]

end CoreLib.ModP.FintypeZeroIsValidImp
