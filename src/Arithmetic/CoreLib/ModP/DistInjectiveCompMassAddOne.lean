module

public import Arithmetic.CoreLib.ModP.DependsOnRVPushforwardDef
import Arithmetic.CoreLib.ModP.UpperEndInvPowLamMul
import Arithmetic.CoreLib.ModP.StepSubAndIntegralStepNe
import Arithmetic.CoreLib.ModP.NonemptyValLattice
import Arithmetic.CoreLib.ModP.NonemptyValLattice

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone FintypeZeroIsValidImp

private theorem injective_fin_eq_gt2 (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := fun v w e => by
  simp only [Int.cast_natCast] at e
  exact Fin.ext (((CharP.natCast_eq_natCast A p).1 e).eq_of_lt_of_lt (v.2.trans_le hk) (w.2.trans_le hk))

theorem stepSub_lam_pow_and (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in abs5, ∀ (p : PrimeWindow C₀ s.J) (W : ModPSystem p.1) [W.IsDense]
    (T : TowerConstants2 W n s.lam s.invPow) (L : ValLatticeTotalOfEq W.M W.mass) (j : ℕ), j < n → ∀ E₁ E₂, IsUniform (paired E₁ E₂) →
    ∃ χ : RFiltration L.S, StepSubEq χ (s.lam ^ 2) ∧ L.integralStepTheorem χ ≠ ∞ ∧ (L.integralStepTheorem χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.pushforwardDefRFiltration (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (T.q j (addMul E₁ E₂ i) ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • T.G j E₂) ≤ 3 := by
  filter_upwards [dist_aux_le_lamInv n C₀, logRatio_invPow_le_one, mul_pow_mul_inv, aux494, mul_pow_le_lam 2 2, le_lam 3] with s clip ⟨hw, _⟩
    ⟨_, _, _, hτ, _⟩ ⟨ht, hl, tendstoAtTop⟩ hl₂ h8 p W _ T L j hj E₁ E₂ hE
  have k₁ : s.lam ≤ ⌈s.lam⌉₊ := Nat.le_ceil _
  have k₂ : (⌈s.lam⌉₊ : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have k₃ : 3 ≤ ⌈s.lam⌉₊ := by exact_mod_cast h8.trans k₁
  have imp4 : ⌈s.lam⌉₊ ≤ (p.1 : ℕ) := Nat.ceil_le.2 (le_trans (by nlinarith) (pow_le_one h₀ (by linarith) p))
  have R₂ : (⌈s.lam * s.t⌉₊ : ℝ) ≤ 2 * (s.lam * s.t) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * s.t by positivity), show 1 ≤ s.lam * s.t by nlinarith]
  have R₃ : (⌈s.lam * s.t⌉₊ : ℝ) ≤ s.lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ s.lam by linarith)]
  have root : √(logRatio s.invPow) ≤ 1 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨χ, range, fin, dg, imp2⟩ := stepSub_and_integralStep_ne L p.1 (by omega) (injective_fin_eq_gt2 _ p.1 imp4) (fn257 T j E₁ E₂) ⌈s.lam * s.t⌉₊
    (β := 7 / 10) (fun c => clip p W T j hj _ (Nat.le_ceil _)
      (R₃.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) E₁ E₂ c hE) fun c =>
    (T.field109 j hj _ _ c E₁ E₂ k₃ (injective_fin_eq_gt2 _ p.1 imp4) hE).trans <|
      calc 7 * s.lam * √(logRatio s.invPow) ≤ 7 * ⌈s.lam⌉₊ * (1 / 10) := by gcongr
        _ = _ := by ring
  refine ⟨χ, range.mono R₃, fin, dg.trans ?_, fun i => (imp2 i).trans (by linarith)⟩
  calc _ ≤ 2 * s.lam * (2 * (s.lam * s.t)) ^ 2 / 4 := by gcongr
    _ = s.lam ^ 3 * (2 * s.t ^ 2) := by ring
    _ ≤ s.lam ^ 3 * s.lam := by gcongr
    _ = s.lam ^ 4 := by ring

private theorem of_abs_primeWindow (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in abs5, ∀ (p : PrimeWindow C₀ s.J) (W : ModPSystem p.1)
    [W.IsDense] (T : TowerConstants2 W n s.lam s.invPow) (L : ValLatticeTotalOfEq W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : Omega → ZMod (s.fn65 n C₀ (ex n j + 1))) (Y : Omega → ZMod q') (E : Omega → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : RFiltration L.S), Struct49 T j δ yo → IsUniform X → IsUniform E → Indep X (paired Y E) → DependsOnRV E y →
    dist y (upperEndToNNRealDefToNNGe s.invPow s.lam • T.G j E) ≤ s.lamInvPow 17 →
    (∀ v ≤ s.powMulDef C₀ + 1, prOf (fun ω => eq52 p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      eq52 p.1 n (fn210 X (fun ω => v * toInt Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.powMulDef C₀ + 1) => yo (fn210 X fun ω => ((i : ℕ) + 1 : ℕ) * toInt Y ω) ⊞₂ y
    (∀ i, StepSubEq (z i) (s.lam ^ 5) ∧ nrm (z i) ≤ 2 * s.t ^ 2 * s.lam) → L.NeAndNe (addOneDefBoxOmega _) (s.lamInvPow 16) z ξ →
    StepSubEq ξ (s.lam ^ 5) → Struct49 T j (δ + s.invPowDefDef a * s.lam) (existsRenPermute X (condProj X (L.pushforwardDefRFiltration 0 ξ))) := by
  filter_upwards [pred_lamInv_lam_pow, pred_addOne_algebraicClosure_zMod h₀, stepSub_lam_pow_and n h₀, dist_aux_le_lamInv n C₀, dist_le_one n C₀, upperEnd_invPow_lam_mul,
    mul_log_le_pow n h₀ (ex n 0 + 1), logRatio_invPow_le_one, mul_pow_mul_inv, add_mul_sqrt_mul a, zero_lt_lamInv_and, aux494, mul_pow_le_lam 2 2] with s splits eq48 aux46
    x3 mod x4 log ⟨_, hi⟩ ⟨_, x5, _, hτ, _⟩ sumMemTheorem ⟨h6, _, _⟩ ⟨ht, hl, _⟩ hl₂ p W _ T L j hj q' X Y E yo δ y ξ
    h hX hE iX x2 hy wrap z hz hξ range
  let f : Fin (s.powMulDef C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ := fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have d4 : DependsOnRV (paired Y E) y := x2.mono factorsThru_paired
  have h8 : ∀ i, DependsOnRV (paired X (paired Y E)) (z i) := fun i =>
    dependsOnRV2 ((h.eqv.dependsOnRV (isUniform_eq_gt_and_indep_eq_gt hX iX (f i)).1).mono (factorsThru_eq_gt_paired (f i))) (d4.mono factorsThru_paired)
  have hs : Pred54 L _ _ _ _ _ _ z _ := splits W L _ _ _ z ξ (eq48 p) (fun i => ⟨h8 i, hz i⟩) hξ range
  have hu := dependsOnRV_pushforwardDef L h6.le h8 hξ 0
  have pow : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := pow_le_pow_right₀ (by linarith)
  have lt : s.lam * s.t ≤ s.lam ^ 2 := by nlinarith
  have h9 : ((s.lam * s.t).toNNReal : ℝ) = s.lam * s.t := Real.coe_toNNReal _ (by nlinarith)
  have h10 : ((s.t ^ 2).toNNReal : ℝ) = s.t ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(eqv_existsRen_and_existsRen hX (dependsOnRV_condProj X _)).1, fun X' hX' F hF x6 => ?_, fun F F' hF => ?_⟩
  · refine (isUniform_add_mul_add (ε := Prod.snd) hj h hX iX hE (fun i : Fin (s.powMulDef C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hs hy (a := (s.lam * s.t).toNNReal)
      (h9.trans_le (lt.trans (pow (by norm_num))))
      (fun E₁ E₂ c => x3 p W T j hj _ h9.ge (h9.trans_le (lt.trans (pow (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ hE => ?_) (fun i => wrap _ i.2) (mod p W T j hj) X' hX' F hF x6).trans (by linarith)
    obtain ⟨χ, h11, fin, dg, imp2⟩ := aux46 p W T L j hj E₁ E₂ hE
    exact ⟨χ, h11.mono (pow (by norm_num)), fin, (mul_le_mul_of_nonneg_left dg h6.le).trans x5, imp2⟩
  · refine (isUniform_add_mul_add_existsRen_condProj_eq h hX iX f d4 hu hs (a := (s.t ^ 2).toNNReal) ?_ (by linarith) (fun X' hX' => ?_) F F' hF).trans
      (by linarith)
    · rw [h10]
      nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg s.t), pow (show 2 ≤ 5 by norm_num)]
    · refine x4 _ _ (pred_ofRV hX'.1) (by rw [h10]; nlinarith) ?_
      have := log (ex n j + 1) (by unfold ex; omega)
      rw [nrm_ofRV_pow_eq hX'.1, hX'.H, ZMod.card, h10]
      nlinarith

theorem dist_injectiveComp_mass_addOne (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in abs5, ∀ (p : PrimeWindow C₀ s.J) (field54 : ModPSystem p.1)
    (S : Struct63 field54 n s.lam s.invPow) (j : ℕ), j < n → ∀ (B : Box (s.fn65 n C₀ (ex n j + 1)) (s.fn65 n C₀ (ex n j)))
    (yo : (Omega → ZMod (s.fn65 n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (f3 : field54.M.F),
    Struct49 S.T j δ yo → StepSubEq (yo B.X) R → nrm (yo B.X) ≤ s.t ^ 2 * s.lam → R + 3 * s.lam * s.t ≤ r * s.fn55 16 →
    (r : ℝ) * s.fn55 16 ≤ s.lam ^ 4 → StepEqStepMulDiv f3 (s.fn55 16) (r * s.fn55 16) →
    (∀ E, IsUniformEqGtAnd s E (toInt B.Y) → dist f3 (S.fn271 (yo B.X ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • S.T.G j E)) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.powMulDef C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.fn55 16 : ℝ) ^ 2 ∧ StepSubEq u (R + 2 * s.lam * s.t) ∧
      Struct49 S.T j (δ + s.invPowDefDef a * s.lam) (existsRenPermute B.X (condProj B.X u)) ∧
      ∀ σ, Function.Injective (addOneDefBoxOmega (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (injectiveCompSmul field54.mass (addOneDefBoxOmega _) (s.fn55 16) r (fun i => B.g (i + 1) • f3) σ 0) (S.fn271 u) ≤ √(err σ) + e + 1 := by
  filter_upwards [of_abs_primeWindow n h₀ a, zMod_one_pow_isUniform_of_abs n h₀, pred_addOne_algebraicClosure_zMod h₀, upperEnd_invPow_lam_mul, logRatio_invPow_le_one, mul_pow_mul_inv, zero_lt_lamInv_and, aux494, le254 n]
    with s shadow hat eq48 clip ⟨hw, hi⟩ ⟨fn55, _, x3, hτ, fn130⟩ ⟨h6, _, hπ⟩ ⟨ht, hl, tendstoAtTop⟩ hn p field54 S j hj B yo δ R e r
    f3 h hR hm hr hr' hz he
  obtain ⟨E, hE, x4, addOneMulDefEq, wrap⟩ := hat p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := nonempty_valLattice2 S.W.M S.W.mass
  have hX := (isUniform_paired_iff_isUniform.1 (B.isUniform (s.le187 _ _ _) (s.le187 _ _ _))).1
  have hR₀ : 0 ≤ R := (zero_le_nrm _).trans (hR.nrm_le2 S.W.mass).1
  have lt : 1 ≤ s.lam * s.t := by nlinarith
  rw [fn55] at hr hr'
  have coe : (s.t.toNNReal : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  set y := upperEndToNNRealDefToNNGe s.invPow s.lam • (S.T.G j E).aux11 s.t.toNNReal
  have x2 : DependsOnRV E y := dependsOnRV_smul2 (fun g hg => by rw [smul_aux_eq_smul2, (S.T.eqvIs3 j hj.le).eqv.dependsOnRV hE.1 g hg]) _
  have ry : StepSubEq y (2 * s.lam * s.t) := ((stepSub_aux _ _).smul _).mono (by rw [coe]; gcongr)
  have hy : dist y (upperEndToNNRealDefToNNGe s.invPow s.lam • S.T.G j E) ≤ s.lamInvPow 17 := by
    rw [MetricCone.dist_smul_eq_mul_dist, dist_comm]
    refine clip _ _ (S.T.leIsUniformImpNrmPow j hj.le E hE.1).2 (by rw [coe]; nlinarith) ?_
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(S.T.leIsUniformImpNrmPow j hj.le E hE.1).1, coe]
    nlinarith [mul_le_mul_of_nonneg_left hw (j.cast_nonneg (α := ℝ))]
  have s3 : StepSubEq (yo B.X ⊞₂ y) (R + 2 * s.lam * s.t) := hR.box ry
  have small : R + 2 * s.lam * s.t ≤ s.lam ^ 5 := by
    linarith [pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)]
  have h8 : ∀ i : Fin (s.powMulDef C₀ + 1), StepSubEq (B.g (i + 1) • (yo B.X ⊞₂ y)) (R + 2 * s.lam * s.t) := fun i =>
    (stepSub_imp_stepSub_smul (δ := 0) _).1 s3
  have fn127 : (fun i : Fin (s.powMulDef C₀ + 1) => B.g (i + 1) • (yo B.X ⊞₂ y)) =
      fun i : Fin (s.powMulDef C₀ + 1) => yo (fn210 B.X fun ω => ((i : ℕ) + 1 : ℕ) * toInt B.Y ω) ⊞₂ y :=
    funext fun i => by rw [smulEqSmul, h.eqv _ _ hX, B.permuteCoordOfFieldEqCoordOf, x2 _ (addOneMulDefEq _)]
  have hJ₀ : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨ξ, hξ, range⟩ := L.aux291 (eq48 p) h6 (by positivity)
    (le_trans (by gcongr; linarith [show 0 ≤ s.lam ^ 5 by positivity]) hπ) _ h8
  obtain ⟨err, e₀, e₁, e₂⟩ := eq26 S L (ϑ := s.fn55 16) (r := r) (by rw [← NNReal.coe_pos, fn55]; exact h6) (eq48 p) hJ₀
    (fn130 r hr').1 (by positivity) (by rw [fn55]; linarith) (fun i => B.g (i + 1)) s3 hz (fn55 ▸ hξ)
  refine ⟨L.pushforwardDefRFiltration 0 ξ, err, e₀, e₁, (L.stepSub_pushforwardDef_iff_stepSub 0).2 range, ?_, fun σ hσ => (e₂ σ hσ).trans ?_⟩
  · refine shadow p S.W S.T L j hj B.X B.Y E yo δ y ξ h hX hE.1 x4 x2 hy wrap (fun i => ?_) (fn127 ▸ hξ)
      (range.mono small)
    rw [← fn127]
    refine ⟨(h8 i).mono small, ?_⟩
    rw [nrm, ← smul_zero_eq_zero3 (B.g (i + 1)), _root_.dist_smul, ← nrm]
    nlinarith [nrm_le_nrm_add_nrm (yo B.X) y, (ry.nrm_le2 S.W.mass).1]
  · have h9 := dist_dist2 (yo B.X) (upperEndToNNRealDefToNNGe s.invPow s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.dist_eq_dist9] at h9
    rw [fn55]
    linarith [dist_triangle f3 (S.fn271 (yo B.X ⊞₂ upperEndToNNRealDefToNNGe s.invPow s.lam • S.T.G j E)) (S.fn271 (yo B.X ⊞₂ y)), he E hE,
      (fn130 r hr').2]

end CoreLib.ModP
