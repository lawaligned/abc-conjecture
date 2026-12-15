module

public import Arithmetic.CoreLib.ModP.ZModOnePowIsUniform
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.PosPath
open MetricCone

variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n C₀ : ℕ} (hA : Struct65 d C) (h₀ : 10 ≤ C₀)

include hA in
theorem omegaImp_zero2 (a : ℕ) : OmegaImpPredImpAbs d n C₀ 0 a 0 := by
  filter_upwards [leLam2] with s hs 𝒮 V _ _
  refine ⟨0, (IsRat.trivObj hA).mono (by linarith [hs.t]) (by simp), AlmostAll.aux255 (hs.zero_lt_invPow a).le fun p E hE => ?_⟩
  have red : A.pushforwardEqRes p.1 0 = 0 := nrm_eq_zero_iff.1 ((pushforwardEq_average_eq_average p.1 0).2.trans nrm_zero_eq_zero)
  beta_reduce
  rw [red, (𝒮 p).T.zeroEqZero E hE.1, Struct63.zero_eq_zero30, dist_self]
  exact (hs.zero_lt_invPow a).le

include h₀
theorem one_invPow_lam_pow {j a c : ℕ} (h : OmegaImpPredImpAbs d n C₀ j a c) : ∀ᶠ s : Sc in abs5, ∀ 𝒮 : fn2 A n C₀ s,
    ∃ (B : boxAddOne s n C₀ j) (G : A.M.F), One2 d 𝒮 B G (s.invPowDefDef a) (s.lam ^ c) := by
  filter_upwards [h, pred_toInt_coordOf_of_abs_one n h₀] with s h x2 𝒮
  obtain ⟨G, hG, lift⟩ := h 𝒮 _ (x2 (ex n j) 0 (one_le12 n j)) (abs_toInt_abs_le2 _)
  obtain ⟨I, hI⟩ := supportedIn2 hG.fin
  obtain ⟨l, hl⟩ := coordIdx_not_mem2 (s.fn65 n C₀ (ex n j + 1)) (insert (coordIdx (s.fn65 n C₀ (ex n j)) 0) I)
  rw [Finset.mem_insert, not_or] at hl
  obtain ⟨B, hX, hY⟩ := field_eq_field_and (s.le187 n C₀ _) (s.le187 n C₀ _) hl.1
  exact ⟨B, G, hG, by rwa [Box.Y, hY], I, hI, hX ▸ hl.2⟩

theorem nrm_le_of_abs_le : ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ) (G : A.M.F), 1 ≤ k →
    ε < 1 → Eq20 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (toInt (coordOf (s.fn65 n C₀ k) l)) → nrm G ≤ 2 := by
  filter_upwards [zMod_one_pow_isUniform n h₀, nrm_le_one_of_abs_fact n, zero_lt25 h₀] with s hat hG hP 𝒮 j hj k l ε G hk hε lift
  obtain ⟨p, hp⟩ := AlmostAll.aux355 lift hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  have := nrm_le_nrm_add_dist (A.pushforwardEqRes p.1 G) ((𝒮 p).fn271 ((𝒮 p).T.G j E))
  rw [(pushforwardEq_average_eq_average p.1 G).2, (Struct63.average_eq_average_and _ _).2] at this
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1]

include hA
theorem isRat_lam_pow_lam (k c : ℕ) (hk : 2 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R : ℝ) (h6 : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Pred11 s q → Pred11 s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, DependsOnRV (paired B.X B.Y) (h6 p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (condProj B.X w) ≤ s.lamInvPow 2 ∧
      nrm w ≤ 3 * nrm z + s.lam * s.t / 5 + 20 ∧ AlmostAll (s.lamInvPow 1) fun p =>
        let e := 3 * dist (A.pushforwardEqRes p.1 z) ((𝒮 p).fn271 (h6 p)) + 20
        let u := zeroEqGtEq (mulSubDiv s.invPow s.lam) B (h6 p)
        dist (B.g 6 • A.pushforwardEqRes p.1 w) ((𝒮 p).fn271 (condProj B.permuteVariableFact u)) ≤ e ∧ nrm (projAbsRenSmul u) ≤ e ∧ nrm (projAbsRenSmul (condProj B.permuteVariableFact u)) ≤ e := by
  obtain ⟨C₁, hQ⟩ := isRat_mul_add_mul (n := n) hA h₀ k
  refine ⟨c + C₁ + 1, ?_⟩
  filter_upwards [leLam2, hQ, mul_lam_pow_le 1 c] with s hs hQ tendstoAtTop 𝒮 q q' B z R h6 hq hq' sq sq' hz hR fix
  unfold Pred11 at sq sq'
  have ht := hs.zero_lt
  obtain ⟨w, hw, imp2, h8, red⟩ := hQ 𝒮 B z R _ h6 hq hq' (by linarith [sq_nonneg s.t]) hz
    (by linarith [hs.one_le_pow_one2 k]) (by linarith) fix
  refine ⟨w, hw.mono ?_ ?_, imp2.trans (hs.lamInv_le_lamInv hk), h8.trans ?_, red.mono (hs.lamInv_le_lamInv (by omega)) fun _ h => h⟩
  · linarith [hs.mul_lam_mul_pow_le_lam_pow, hs.pow_le_pow4 hk, hs.one_le_pow_one2 k]
  · linarith [hs.mul_lam_pow_le_lam_pow (show c < c + C₁ + 1 by omega), hs.mul_lam_pow_le_lam_pow (show C₁ < c + C₁ + 1 by omega),
      hs.one_le_pow_one2 (c + C₁ + 1)]
  · have : √(Real.log q + Real.log q') ≤ s.t / 10 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith [hs.zero_lt_lam]

omit hA h₀ in
theorem struct_add_mul_and {p : Nat.Primes} {lam η : ℝ} (S : Struct63 (p := p) (A.res p) n lam η) {q q' : ℕ} [NeZero q]
    (hq : 2 ≤ q) (B : Box q q') {u : S.W.M.F} {w : A.M.F} {j : ℕ} {δ e : ℝ} {R : ℝ≥0} (hw : StepSubEq w R)
    (h9 : Struct49 S.T j δ (existsRenPermute B.permuteVariableFact (condProj B.permuteVariableFact u))) (imp2 : dist (B.g 6 • A.pushforwardEqRes p w) (S.fn271 (condProj B.permuteVariableFact u)) ≤ e) :
    ∃ yo, Struct49 S.T j (δ + 4 * e) yo ∧ StepSubEq (yo B.X) R ∧ dist (A.pushforwardEqRes p w) (S.fn271 (yo B.X)) ≤ e := by
  have hX := isUniform_coordOf hq B.field84
  have back : permute (B.g 6)⁻¹ B.permuteVariableFact = B.X := permute_inv_permute_eq _ _
  set x := (B.g 6)⁻¹ • condProj B.permuteVariableFact u with hx
  have read : existsRenPermute B.permuteVariableFact (condProj B.permuteVariableFact u) B.X = x := by rw [← back]; exact existsRen_permute_eq_smul (dependsOnRV_condProj _ _) _
  have fix : DependsOnRV B.X x := back ▸ (dependsOnRV_condProj B.permuteVariableFact u).smul _
  have dist_le_mul5 : dist (A.pushforwardEqRes p w) (S.fn271 x) ≤ e := by
    rwa [hx, S.smul_eq_smul36, ← dist_smul (B.g 6), smul_inv_smul]
  have auxLeLiftAuxAbs : dist (A.pushforwardEqRes p w) (S.fn271 (x.aux11 R)) ≤ e := by
    rw [S.aux_eq_aux10, ← ((stepSub_imp_stepSub_pushforwardEq (δ := 0) p).1 hw).aux_eq4]
    exact le_trans (by simpa using (RFiltration.lipschitzWith_one_aux R).dist_le_mul _ _) dist_le_mul5
  obtain ⟨eqv, h10⟩ := eqv_existsRen_and_existsRen hX (y := x.aux11 R) fun g hg => by rw [smul_aux_eq_smul2, fix g hg]
  refine ⟨existsRenPermute B.X (x.aux11 R), (h9.imp2 eqv hX (e := 2 * e) ?_).mono (by linarith), ?_, ?_⟩
  · rw [read, h10, ← S.dist_eq_dist9]
    linarith [dist_triangle_left (S.fn271 x) (S.fn271 (x.aux11 R)) (A.pushforwardEqRes p w)]
  · rw [h10]
    exact stepSub_aux R x
  · rwa [h10]

theorem one_one (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxAddOne s n C₀ j) (G : A.M.F), One2 d 𝒮 B G (s.invPowDefDef a) (s.lam ^ c) →
    ∃ y, Struct43 d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') (s.invPowDefDef a') ∧ nrm y ≤ s.t * s.lam := by
  obtain ⟨a₁, hloc⟩ := dependsOnRV_paired_and_isUniform n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, x2⟩ := mul_add_abs2 hA h₀ 2
  obtain ⟨C₂, hQ⟩ := isRat_lam_pow_lam (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl
  refine ⟨C₂, ?_⟩
  filter_upwards [leLam2, hloc, x2, hQ, pred42 n h₀, zMod_one_pow_isUniform n h₀, nrm_le_of_abs_le (A := A) (n := n) h₀,
    mul_lam_pow_le 1 (c + 1), one_le_invPow_mul (a₁ + a' + 2), mul_lamInv_one_le_invPow 1 (a' + 1)]
    with s hs hloc x2 hQ small hat h8 tendstoAtTop one lamInvPow 𝒮 j hj B G hG
  set ε := s.invPowDefDef (a₁ + a' + 2)
  have hl := hs.zero_lt_lam
  have ht := hs.t
  have hlt : 100 * (s.lam * s.t) ≤ s.lam * s.t ^ 2 := by nlinarith [hs.mul_le_pow2]
  have h10 : 100 * s.lam ≤ s.lam * s.t := by nlinarith
  have hq := s.le187 n C₀ (ex n j + 1)
  have h11 := hG.rat.smul hA s.eq24
  rw [hs.eq24, ← pow_succ'] at h11
  obtain ⟨z, hz, h14, x3⟩ := x2 B.X _ _ _ (isUniform_coordOf hq _) (small _ (le257 n j)) h11
    (by linarith [hs.mul_lam_mul_pow_le_lam_pow]) (by linarith)
  have x4 := h8 𝒮 j hj.le _ _ _ G (one_le12 n j) (by linarith [hs.mul_invPow_le_one (show 0 < a₁ + a' + 2 by omega)])
    hG.lift
  rw [nrm_smul_eq_mul_nrm, hs.eq24] at h14
  choose h6 fix imp2 sh using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, distCondProjLe, x5, x6⟩ := hQ 𝒮 B z _ h6 hq (s.le187 n C₀ _) (small _ (le257 n j))
    (small _ ((Nat.le_succ _).trans (le257 n j)))
    (hz.mono le_rfl (hs.pow_add_pow_le3 (by omega) (by omega)))
    (by linarith [hs.mul_lam_mul_pow_le_lam_pow, hs.le24]) fix
  refine ⟨y, ⟨hy, distCondProjLe, ((x3.eq_gt_and hG.lift).eq_gt_and x6).mono ?_ fun p hp => ?_⟩, by nlinarith [hs.le24]⟩
  · linarith [hs.mul_invPow_add_one_le_invPow a', hs.invPow_le_invPow (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.zero_lt_invPow (a' + 1)]
  obtain ⟨⟨hp₁, hp₂⟩, hp₃, hp₄, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.field67 (one_le12 n j) p
  have hz₀ : dist (A.pushforwardEqRes p.1 z) ((𝒮 p).fn271 (h6 p)) ≤ 4 * (ε * s.lam) := by
    have h₁ := imp2 p E hE
    rw [← (𝒮 p).dist_eq_dist9, eq70, Struct63.eq539, Struct63.smul_eq_smul43, Struct63.smul_eq_smul43,
      Struct63.ofRV_eq_ofRV2 _ (isUniform_coordOf hq _).1, dist_comm] at h₁
    have h₂ := dist_dist2 (A.pushforwardEqRes p.1 (s.eq24 • G)) (s.eq24 • ofRV (A.res p.1) B.X) (s.eq24 • (𝒮 p).fn271 ((𝒮 p).T.G j E))
      (s.eq24 • ofRV (A.res p.1) B.X)
    rw [dist_self, GlobalSystem.pushforwardEq_smul_eq_smul, MetricCone.dist_smul_eq_mul_dist, hs.eq24, ← GlobalSystem.pushforwardEq_smul_eq_smul] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hp₂ E hE) hl.le
    linarith [dist_triangle4 (A.pushforwardEqRes p.1 z) (A.pushforwardEqRes p.1 (s.eq24 • G) ⊞₂ s.eq24 • ofRV (A.res p.1) B.X)
      (s.eq24 • (𝒮 p).fn271 ((𝒮 p).T.G j E) ⊞₂ s.eq24 • ofRV (A.res p.1) B.X) ((𝒮 p).fn271 (h6 p))]
  have x7 := mul_le_mul_of_nonneg_right (hs.mul_invPow_le_invPow (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have x8 := mul_le_mul_of_nonneg_right (hs.mul_invPow_le_invPow (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have x9 := mul_le_mul_of_nonneg_right (hs.mul_invPow_add_one_le_invPow a') hl.le
  have range : StepSubEq y (s.lam ^ 2).toNNReal := by rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, h9, hrange, x10⟩ := struct_add_mul_and (𝒮 p) hq B range (sh p (by linarith))
    (hp₃.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hrange
  exact ⟨yo, h9.mono (by linarith), hrange, by linarith⟩

end CoreLib.ModP.PosPath
