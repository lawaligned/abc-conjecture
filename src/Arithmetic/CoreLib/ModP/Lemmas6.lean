module

public import Arithmetic.CoreLib.ModP.OneInvPowLamPow
public import Arithmetic.CoreLib.ModP.DistCondProjSmulOfRVOfExistsAbs
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.PosPath
open MetricCone

variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n C₀ : ℕ} (hA : Struct65 d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem aux17 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, Struct56 d n C₀ j a c → ExistsIsRatLam d n C₀ j a' C' := by
  obtain ⟨r, a₁, hloc⟩ := of_exists_abs2 n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2 + r, fun c => ?_⟩
  obtain ⟨C', x2⟩ := isRat_lam_pow_add_of_exists_abs (n := n) hA h₀ r 3 c (by omega)
  refine ⟨C', fun h => ?_⟩
  filter_upwards [leLam2, h, hloc, x2, field42 (n := n) hA h₀ 4, oneOmega_mul_add_one n h₀, pred42 n h₀, mul_lam_pow_le 1 C',
    one_le_invPow_mul (a₁ + a' + 2), mul_lamInv_one_le_invPow 3 (a' + 1)] with s hs h hloc x2 hcop hper small tendstoAtTop one lamInvPow 𝒮
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yo, shadow⟩ := almostAll_eq_gt shadow
  have hl := hs.zero_lt_lam
  obtain ⟨l', ne⟩ := ne_coordIdx (s.fn65 n C₀ (ex n (j + 1) + 1)) (coordIdx (s.fn65 n C₀ (ex n j + 1)) l)
  obtain ⟨B, rfl, -⟩ := field_eq_field_and (s.le187 n C₀ _) (s.le187 n C₀ _) ne
  have hXY := B.isUniform (s.le187 n C₀ _) (s.le187 n C₀ _)
  obtain ⟨hX, hY, ind⟩ := isUniform_paired_iff_isUniform.1 hXY
  have hW : IsUniform (fn210 B.X (toInt B.Y)) :=
    isUniform14 hX (ind.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (x.val : ℤ)) e)
  obtain ⟨w, hw, x3⟩ := x2 𝒮 B.Y _ y (fun p => yo p B.X) hY.1 hW (small _ (le257 n j)) hy
  have field42 := hcop 𝒮 w _ _ (fun p => condProj B.Y (s.fn258 r • yo p B.X ⊞₂ s.eq24 • ofRV (𝒮 p).W (fn210 B.X (toInt B.Y)))) hw le_rfl
    (by linarith [hs.le_mul_pow3])
  refine ⟨B.field67, w, hw, ((shadow.eq_gt_and x3).eq_gt_and field42).mono ?_ ?_⟩
  · linarith [hs.mul_invPow_add_one_le_invPow a', hs.invPow_le_invPow (show a' + 1 ≤ a₁ + a' + 2 + r by omega), hs.zero_lt_invPow (a' + 1),
      hs.lamInv_le_lamInv (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨sh, almostAll_add_eq_gt, imp2⟩, hp₁⟩, hp₂⟩
  have weight : s.t ^ r * dist (A.pushforwardEqRes p.1 y) ((𝒮 p).fn271 (yo p B.X)) ≤ s.invPowDefDef (a₁ + a' + 2) * s.lam := by
    rw [← hs.pow_mul_invPow_add_eq_invPow r, mul_assoc]
    exact mul_le_mul_of_nonneg_left imp2 (pow_pos hs.zero_lt r).le
  have x7 := mul_le_mul_of_nonneg_right (hs.invPow_le_invPow (show a₁ + a' + 2 ≤ a₁ + a' + 2 + r by omega)) hl.le
  have x4 := mul_le_mul_of_nonneg_right (hs.mul_invPow_le_invPow (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have x5 := mul_le_mul_of_nonneg_right (hs.mul_invPow_le_invPow (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have x6 := mul_le_mul_of_nonneg_right (hs.mul_invPow_add_one_le_invPow a') hl.le
  obtain ⟨yh, mid, hyh⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) B.X B.Y (sh.mono (by linarith))
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ sh almostAll_add_eq_gt).mono (by linarith)) hXY (by linarith [hs.lamInv_le_one 4])
  refine ⟨yh, mid.mono (by linarith), fun E hE => (dist_triangle _ _ _).trans (le_trans (add_le_add hp₁ ?_)
    (show _ + s.invPowDefDef (a' + 1) * s.lam ≤ _ by linarith))⟩
  rw [Struct63.dist_eq_dist9]
  exact hyh E hE

theorem of_exists4 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ExistsIsRatLam d n C₀ j a c → OmegaImpPredImpAbs d n C₀ j a c → Struct44 d n C₀ j a' C' := by
  obtain ⟨a₁, hloc⟩ := dependsOnRV_paired_and_isUniform_of_exists_abs n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, x7⟩ := isRat_add_add_abs hA h₀ 4
  obtain ⟨C₂, hQ⟩ := isRat_lam_pow_lam (n := n) hA h₀ 5 (c + C₁ + 2) (by omega)
  refine ⟨C₂, fun h h' => ?_⟩
  filter_upwards [leLam2, h, h', hloc, x7, hQ, pred42 n h₀, pred_toInt_coordOf_of_abs_one n h₀, zMod_one_pow_isUniform n h₀,
    one_le_eqEq n (C₀ := C₀) (by omega), mul_lam_pow_le 1 (c + 1), one_le_invPow_mul (a₁ + a' + 2), mul_lamInv_one_le_invPow 1 (a' + 1)]
    with s hs h h' hloc x7 hQ small fn218 hat base tendstoAtTop one lamInvPow 𝒮
  set δ := s.invPowDefDef (a₁ + a' + 2) * s.lam
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yh, shadow⟩ := almostAll_eq_gt shadow
  have hl := hs.zero_lt_lam
  have hq := s.le187 n C₀ (ex n (j + 1) + 1)
  obtain ⟨l', ne⟩ := ne_coordIdx (s.fn65 n C₀ 1) (coordIdx (s.fn65 n C₀ (ex n (j + 1) + 1)) l)
  obtain ⟨B, rfl, -⟩ := field_eq_field_and hq (s.le187 n C₀ _) ne
  obtain ⟨G, hG, lift⟩ := h' 𝒮 (toInt B.Y) (fn218 1 B.field67 le_rfl)
    fun ω => (abs_toInt_abs_le2 _ ω).trans (by exact_mod_cast le226 base (one_le12 n j))
  have h6 := hG.smul hA s.eq24
  rw [hs.eq24, ← pow_succ'] at h6
  have range : 4 * (s.lam * (s.t + 1)) ≤ s.lam ^ 4 := by
    have : s.lam * (s.t + 1) ≤ s.lam * s.t ^ 2 := by gcongr; linarith [hs.mul_le_pow2, hs.t]
    linarith [hs.mul_lam_mul_pow_le_lam_pow, hs.pow_le_pow4 (show 2 ≤ 4 by omega), hs.one_le_pow_one2 2]
  have hc := hs.pow_le_pow4 (show c ≤ c + 1 by omega)
  obtain ⟨z, hz, -, x8⟩ := x7 y _ _ _ _ _ hy h6 le_rfl (by linarith [hs.one_le_pow_one2 4])
    (by linarith [hs.le_pow19]) (by linarith [hs.le_pow19])
  have height : s.lam ^ c + s.lam ^ (c + 1) + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    linarith [hs.mul_lam_pow_le_lam_pow (show c + 1 < c + C₁ + 2 by omega), hs.mul_lam_pow_le_lam_pow (show C₁ < c + C₁ + 2 by omega),
      hs.one_le_pow_one2 (c + C₁ + 2)]
  have h8 : ∀ p, ∃ x9 : (𝒮 p).W.M.F, DependsOnRV (paired B.X B.Y) x9 ∧ (EqvEqGt (𝒮 p).T j δ (yh p) →
      (∀ E₁ E₂, IsUniformEqGtAnd s E₁ (toInt B.X) → IsUniformEqGtAnd s E₂ (toInt B.Y) →
        dist x9 (yh p E₁ ⊞₂ s.eq24 • (𝒮 p).T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.invPowDefDef a₁ * s.lam → nrm (projAbsRenSmul (zeroEqGtEq (mulSubDiv s.invPow s.lam) B x9)) ≤ s.invPowDefDef a₁ * s.lam →
        nrm (projAbsRenSmul (condProj B.permuteVariableFact (zeroEqGtEq (mulSubDiv s.invPow s.lam) B x9))) ≤ s.invPowDefDef a₁ * s.lam → ∀ E, IsUniformEqGtAnd s E (toInt B.permuteVariableFact) →
        dist (condProj B.permuteVariableFact (zeroEqGtEq (mulSubDiv s.invPow s.lam) B x9)) ((𝒮 p).T.q j E) ≤ s.invPowDefDef (a' + 1) * s.lam)) := fun p => by
    by_cases mid : EqvEqGt (𝒮 p).T j δ (yh p)
    · exact (hloc p (𝒮 p).W (𝒮 p).T j hj B δ _ mid).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, dependsOnRV_zero _, fun h => absurd h mid⟩
  choose x9 fix x10 using h8
  obtain ⟨w, hw, -, -, x3⟩ := hQ 𝒮 B z _ x9 hq (s.le187 n C₀ _) (small _ (le257 n _)) (small _ (by omega))
    (hz.mono le_rfl height)
    (by linarith [hs.mul_lam_pow_le_lam_pow (show 4 < 5 by omega), hs.one_le_pow_one2 4]) fix
  refine ⟨B.field84, w, hw, AlmostAll.mono (((shadow.eq_gt_and lift).eq_gt_and x8).eq_gt_and x3) ?_ ?_⟩
  · linarith [hs.mul_invPow_add_one_le_invPow a', hs.invPow_le_invPow (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.zero_lt_invPow (a' + 1),
      hs.lamInv_le_lamInv (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨⟨mid, imp2⟩, lift⟩, hp₁⟩, hp₂, hp₃, hp₄⟩ E hE
  obtain ⟨close, last⟩ := x10 p mid
  obtain ⟨E₁, h9⟩ := hat _ B.field84 (Nat.le_add_left 1 _) p
  obtain ⟨E₂, x11⟩ := hat 1 B.field67 le_rfl p
  have hz₀ : dist (A.pushforwardEqRes p.1 z) ((𝒮 p).fn271 (x9 p)) ≤ 8 * δ := by
    have h₁ := close E₁ E₂ h9 x11
    rw [← (𝒮 p).dist_eq_dist9, Struct63.eq539, Struct63.smul_eq_smul43, dist_comm] at h₁
    have h₂ := dist_dist2 (A.pushforwardEqRes p.1 y) (A.pushforwardEqRes p.1 (s.eq24 • G)) ((𝒮 p).fn271 (yh p E₁))
      (s.eq24 • (𝒮 p).fn271 ((𝒮 p).T.G j E₂))
    rw [GlobalSystem.pushforwardEq_smul_eq_smul, MetricCone.dist_smul_eq_mul_dist, hs.eq24, ← GlobalSystem.pushforwardEq_smul_eq_smul] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (lift E₂ x11) hl.le
    linarith [imp2 E₁ h9, hs.lamInv_le_one 4, dist_triangle4 (A.pushforwardEqRes p.1 z) (A.pushforwardEqRes p.1 y ⊞₂ A.pushforwardEqRes p.1 (s.eq24 • G))
      ((𝒮 p).fn271 (yh p E₁) ⊞₂ s.eq24 • (𝒮 p).fn271 ((𝒮 p).T.G j E₂)) ((𝒮 p).fn271 (x9 p))]
  have x4 := mul_le_mul_of_nonneg_right (hs.mul_invPow_le_invPow (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have x5 := mul_le_mul_of_nonneg_right (hs.mul_invPow_le_invPow (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have x6 := mul_le_mul_of_nonneg_right (hs.mul_invPow_add_one_le_invPow a') hl.le
  have := last (by linarith) (by linarith) (by linarith) _ (hE.permute (loc_toInt (isUniform_coordOf hq _).1) (B.g 6))
  rw [← ((𝒮 p).T.ltEqvIs j hj).eqv _ _ hE.1, ← (𝒮 p).dist_eq_dist9, Struct63.smul_eq_smul36] at this
  rw [← dist_smul (B.g 6)]
  exact (dist_triangle _ _ _).trans ((add_le_add hp₂ this).trans (by linarith))

theorem add_one_of_exists {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, Struct44 d n C₀ j a c → OmegaImpPredImpAbs d n C₀ (j + 1) a' C' := by
  obtain ⟨r, hloc⟩ := dist_condProj_smul_ofRV_of_exists_abs n h₀ (a' + 1)
  refine ⟨a' + 1 + r, fun c => ?_⟩
  obtain ⟨C', x2⟩ := isRat_lam_pow_add_of_exists_abs (n := n) hA h₀ r 5 c (by omega)
  refine ⟨C', fun h => ?_⟩
  filter_upwards [leLam2, h, hloc, x2, isRat_add_one_and_of_abs_omega (n := n) hA h₀ 1, pred42 n h₀, nrm_le_one_of_abs_fact n,
    one_le_invPow_mul (a' + 1), mul_lamInv_one_le_invPow 2 (a' + 1)] with s hs h hloc x2 x7 small hG one lamInvPow 𝒮 V fn218 hV
  obtain ⟨l, y, hy, lift⟩ := h 𝒮
  have hl := hs.zero_lt_lam
  have hq := s.le187 n C₀ (ex n (j + 1) + 1)
  obtain ⟨I, hI⟩ := fn218.1
  obtain ⟨g, l', aux55, move⟩ := coordIdx_not_mem_and_permute (s.fn65 n C₀ (ex n (j + 1) + 1)) l I
  have lift' := lift.g (fun p => ((𝒮 p).T.ltEqvIs j hj).eqv) (loc_toInt (isUniform_coordOf hq l).1) g
  rw [show permute g (toInt (coordOf _ l)) = toInt (coordOf _ l') from congrArg toInt move] at lift'
  have hX := isUniform_coordOf hq l'
  have ind := indep11 (dependsOn_coordOf_coordIdx_finset_coordIdx_set _ l') hI (Finset.disjoint_singleton_left.2 aux55)
  choose E₀ x8 last using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj _ V hX ind fn218 hV
  obtain ⟨w, hw, x3⟩ := x2 𝒮 V _ _ (fun p => (𝒮 p).T.q j (E₀ p)) fn218.1 (isUniform14 hX ind) (small _ (le257 n _))
    (hy.g hA g)
  have h6 : s.eq24 ≠ 0 := fun e => hl.ne' (by rw [← hs.eq24, e, NNReal.coe_zero])
  have eqGtAddOne2 : Eq20 𝒮 (2 * s.invPowDefDef (a' + 1)) (5 * s.invPowDefDef (a' + 1)) (s.eq24⁻¹ • w) (fun p => (𝒮 p).T.G (j + 1)) V := by
    refine AlmostAll.mono (AlmostAll.eq_gt_and lift' x3) (by linarith [hs.invPow_le_invPow (show a' + 1 ≤ a' + 1 + r by omega)]) ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have weight : s.t ^ r * dist (A.pushforwardEqRes p.1 (g • y)) ((𝒮 p).fn271 ((𝒮 p).T.q j (E₀ p))) ≤ s.invPowDefDef (a' + 1) * s.lam := by
      rw [← hs.pow_mul_invPow_add_eq_invPow r, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp₁ _ (x8 p)) (pow_pos hs.zero_lt r).le
    have h₁ := last p E hE
    rw [← (𝒮 p).dist_eq_dist9, Struct63.smul_eq_smul43] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add hp₂ h₁)
    have h₃ := MetricCone.dist_smul_eq_mul_dist s.eq24 (A.pushforwardEqRes p.1 (s.eq24⁻¹ • w)) ((𝒮 p).fn271 ((𝒮 p).T.G (j + 1) E))
    rw [GlobalSystem.pushforwardEq_smul_eq_smul, smul_smul, mul_inv_cancel₀ h6, one_smul, hs.eq24, ← GlobalSystem.pushforwardEq_smul_eq_smul] at h₃
    exact le_of_mul_le_mul_left (h₃.ge.trans (by linarith)) hl
  have x9 := hs.mul_invPow_le_one a'.succ_pos
  obtain ⟨G, x10, x11⟩ := x7 𝒮 _ _ _ _ _ _ V (fun p E hE => ⟨((𝒮 p).T.leIsUniformImpNrmPow _ hj E hE).2,
    hG (𝒮 p).T _ hj E hE, (((𝒮 p).T.eqvIs3 _ hj).inPolar E hE).average⟩) fn218 (by linarith) (by linarith)
    (hw.smul hA s.eq24⁻¹) eqGtAddOne2
  refine ⟨G, x10.mono le_rfl ?_, x11.mono ?_ ?_⟩
  · rw [NNReal.coe_inv, hs.eq24]
    exact mul_le_of_le_one_left (pow_pos hl _).le (inv_le_one_of_one_le₀ hs.one_le15)
  all_goals linarith [hs.mul_invPow_add_one_le_invPow a', hs.zero_lt_invPow (a' + 1), hs.zero_lt_lamInv 1]

end CoreLib.ModP.PosPath
