import Arithmetic.E.NSIsUniformP.MulPowMulToNNRealDef
import Arithmetic.CoreLib.ModP.LocEqGt
import Arithmetic.CoreLib.ModP.IsUniformTruncModComp

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP MetricCone CoreLib.ModP.NSIsValid

namespace DefGlobalSystemDegreeFnPredBox

section Word
variable [Arithmetic2.NSDef.Def2] {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n C₀ : ℕ}

theorem fn212 (hA : Struct65 d C) (h₀ : 10 ≤ C₀) (c : ℕ) [Arithmetic2.NSDef.Pred12 (C : ℝ)]
    (h6 : 36 * c + 183 ≤ Arithmetic2.NSDef.Def2.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧ (∀ᶠ s : Sc in Arithmetic2.NSDef.abs5,
    ∀ (𝒮 : Arithmetic2.NSDef.fn2 A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F) (R D : ℝ) (h8 : ∀ p, (𝒮 p).W.M.F)
    (θ : ℝ≥0), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ (Arithmetic2.NSDef.fn284 s) ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, DependsOnRV (paired B.X B.Y) (h8 p)) → (θ : ℝ) ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * (Arithmetic2.NSDef.fn284 s) ^ 2) (3 * D + s.lam ^ C') ∧ AlmostAll (s.lamInvPow c) fun p =>
      dist (B.g 6 • A.pushforwardEqRes p.1 w) ((𝒮 p).fn271 (condProj B.permuteVariableFact (zeroEqGtEq θ B (h8 p)))) ≤
          3 * dist (A.pushforwardEqRes p.1 z) ((𝒮 p).fn271 (h8 p)) + 20 ∧
        nrm (projAbsRenSmul (zeroEqGtEq θ B (h8 p))) ≤ 3 * dist (A.pushforwardEqRes p.1 z) ((𝒮 p).fn271 (h8 p)) + 20) := by
  obtain ⟨C₁, x3, pre⟩ := Arithmetic2.NSDef.abs9 hA h₀ (c + 3) (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
  obtain ⟨C₂, x4, proj⟩ := Arithmetic2.NSDef.add_and_abs (n := n) hA h₀ (c + 3) (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    Arithmetic2.NSDef.field42 (n := n) hA h₀ (c + 3) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.le_one19 h₀,
    Arithmetic2.NSDef.le_lam 18 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.mul_pow_le_lam 1 2 (Arithmetic2.NSDef.le204 (by norm_num)) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.le254 1 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.mul_lam_pow_le 3 m (Arithmetic2.NSDef.le204 (by norm_num)) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.le269 2 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.mul_lam_pow_mul_lamInv_add_one 5 0 c (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.zero_lt_invPow_and_antitone_invPow_and]
    with s pre proj field42 le2 hl x5 ht hm tendstoAtTop small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D h8 θ hq hq' entropy hz hR hD fix hθ
  clear h6 x3 x4
  have h1 : 1 ≤ s.lam := by linarith
  have powerOf : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have h9 : s.lamInvPow (c + 3) ≤ 1 := by simpa [Sc.lamInvPow] using anti (Nat.zero_le (c + 3))
  have h10 : 5 * s.lamInvPow (c + 3) ≤ s.lamInvPow c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨powerOf (by omega), powerOf (by omega), by positivity⟩
  have low : 18 ≤ s.lam * (Arithmetic2.NSDef.fn284 s) ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * (Arithmetic2.NSDef.fn284 s) ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), powerOf (show c + 1 ≤ c + 2 by omega), powerOf (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left x5 (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.coordsOn_eq_log_add B hq hq'] at entropy
  obtain ⟨v, x6, -, x7⟩ := pre (fun i => B.g (zeroDefGe i) • z) R D B.I θ (fun _ => hz.g hA _)
    (hR.trans (powerOf (by omega))) hD entropy hθ
  obtain ⟨u, x8, -, x9⟩ := proj 𝒮 (coordsOn B.I) v _ _ (fun p => eqGt5 p.1 (fun i => (zeroDefGe i : ℤ))
    (fun i => B.g (zeroDefGe i) • h8 p) 6 ⊞₂ θ • leSubTopDef (𝒮 p).W B.I) (isUniform_coordsOn _).1 x6 (by linarith) (by linarith)
  have l2 : Loc B.permuteVariableFact := Loc.permute ⟨_, dependsOn_coordOf_coordIdx_finset_coordIdx_set q B.field84⟩ _
  obtain ⟨w, x2, -, x10⟩ := proj 𝒮 B.permuteVariableFact u _ _ (fun p => zeroEqGtEq θ B (h8 p)) l2 x8 (by linarith) (by linarith)
  have x11 := field42 𝒮 u _ _ (fun p => zeroEqGtEq θ B (h8 p)) x8 (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (x2.g hA _).mono (by linarith) (by linarith [step m]),
    (((x7.eq_gt_and x9).eq_gt_and x10).eq_gt_and x11).mono (by linarith [pos (c + 3)]) ?_⟩
  rintro p ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  have h₁ := h₁ fun i => (𝒮 p).fn271 (B.g (zeroDefGe i) • h8 p)
  rw [← Lift.zeroEq_eq_condProj_coordsOn B hq hq' (le2 p) _ (fix p), Struct63.eq539, Struct63.smul_eq_smul43, Struct63.leSub_eq_leSub_field,
    Struct63.eqGt_eq_eqGt_eq _ (injective_eq_gt_zeroDef_algebraicClosure_zMod (le2 p))] at h₂
  have fn225 : ∀ g : Ren, dist (A.pushforwardEqRes p.1 (g • z)) ((𝒮 p).fn271 (g • h8 p)) = dist (A.pushforwardEqRes p.1 z) ((𝒮 p).fn271 (h8 p)) :=
    fun g => by rw [pushforwardEq_smul_eq_smul_pushforwardEq, Struct63.smul_eq_smul36, _root_.dist_smul]
  simp only [fn225, Fin.sum_univ_three] at h₁
  have h₂ := h₂.trans (add_le_add_left h₁ _)
  rw [pushforwardEq_smul_eq_smul_pushforwardEq, smul_inv_smul]
  exact ⟨by linarith, by linarith [pos (c + 3)]⟩
end Word

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n : ℕ}

omit [Fact p.Prime] in
theorem truncMod_comp_addMul_eq {m : ℕ} (h : m ≤ n) (E₁ E₂ : Omega → ZMod (p ^ n)) (c : ℤ) :
    truncMod p m ∘ addMul E₁ E₂ c = addMul (truncMod p m ∘ E₁) (truncMod p m ∘ E₂) c := by
  have hr : ∀ x : ZMod (p ^ n), truncMod p m x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) x := fun x => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, truncMod]
  funext ω
  simp only [Function.comp, addMul, hr, map_add, map_mul, map_intCast]

theorem prOf_eq_gt_permute_ne_zMod_permute {m : ℕ} [NeZero m] {E : Omega → ZMod m} {V : Omega → ℤ} (hE : Loc E) (hV : Loc V) (g : Ren) :
    prOf (fun ω => permute g E ω ≠ zModDefOmega m (permute g V) ω) = prOf (fun ω => E ω ≠ zModDefOmega m V ω) :=
  prOf_permute_eq_prOf g (NSAbsPrOf.loc_eq_gt2 hE hV fun e v => e ≠ (v : ZMod m))

theorem dependsOnRV_dist_le (f3 : FactPrimeNeZeroModPSystemLam) {field54 : ModPSystem p} {lam η : ℝ} (S : Struct63 field54 n lam η) {m : ℕ}
    [NeZero m] {X : Omega → ZMod m} (hX : IsUniform X) {i : ℕ} (hi : i ≤ n) {x : OmegaImpZMod S.W i} (hx : Eqv x)
    {E₀ : Omega → ZMod (p ^ n)} (h₀ : IsUniformEqGtAnd s E₀ (toInt X)) (r : field54.M.F) (e : ℝ) : ∃ a : S.W.M.F, DependsOnRV X a ∧
      ((∀ E, IsUniformEqGtAnd s E (toInt X) → dist r (S.fn271 (x.up n E)) ≤ e) → dist r (S.fn271 a) ≤ e) := by
  have ex : Eqv fun F : Omega → ZMod (p ^ n) => x (truncMod p i ∘ F) := hx.comp (cardDiv_truncMod_zMod_pow hi)
  refine ⟨condProj X (x.up n E₀), dependsOnRV_condProj _ _, fun H => f3 S hX.1 h₀.1.1 (ex.dependsOnRV h₀.1) fun g hg => ?_⟩
  rw [ex g E₀ h₀.1]
  exact H _ (isUniform_permute h₀ hX.1 (factorsThru_toInt X) hg)

variable {W : ModPSystem p} [W.IsDense] {q q' : ℕ} [NeZero q] [NeZero q']

omit [W.IsDense] in
theorem dependsOnRV_paired_addMul_zeroDef {j : ℕ} {y : OmegaImpZMod W (j + 1)} {y' : OmegaImpZMod W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : Omega → ZMod (p ^ (j + 1))} (hE : IsUniform (paired E E₂)) (v : Fin 3) :
    DependsOnRV (paired E E₂) (y (addMul E E₂ ((zeroDefGe v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  dependsOnRV2 ((hy.dependsOnRV (isUniform_paired_addMul hE _).aux165).mono fun ω ω' h => by
      simp only [addMul, Prod.mk.injEq] at h ⊢
      rw [h.1, h.2])
    (((hy'.comp (cardDiv_truncMod_zMod_pow (Nat.le_succ j))).dependsOnRV hE.snd).mono (NSLam.factorsThru_paired _ _))

theorem smul_eqGt_eq_eqGt3 (hp : 7 ≤ p) {j : ℕ} (θ : ℝ≥0) {y : OmegaImpZMod W (j + 1)} {y' : OmegaImpZMod W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : Omega → ZMod (p ^ (j + 1))} (hE : IsUniform (paired E E₂)) (g : Ren) :
    g • eqGtAddMul θ y y' E E₂ = eqGtAddMul θ y y' (permute g E) (permute g E₂) := by
  rw [eqGtAddMul, eqGtAddMul, smul_eq_gt_smul hp hE.1 (dependsOnRV_paired_addMul_zeroDef hy hy' hE) θ g]
  congr 1
  funext v
  rw [smulEqSmul, hy g _ (isUniform_paired_addMul hE _).aux165, (hy'.comp (cardDiv_truncMod_zMod_pow (Nat.le_succ j))) g _ hE.snd]
  rfl

theorem aux85 (h6 : OmegaImpOmega) (B : Box q q') (hs : Struct23 s (p ^ n) q q') (hp : 7 ≤ p) {j : ℕ}
    (hj : j < n) {θ : ℝ≥0} {y : OmegaImpZMod W (j + 1)} {y' : OmegaImpZMod W j} (hy : Eqv y) (hy' : Eqv y') {a a' : W.M.F} {e : ℝ}
    (ha : ∀ E, IsUniformEqGtAnd s E (toInt B.X) → dist a (y.up n E) ≤ 2 * e) (ha' : ∀ E, IsUniformEqGtAnd s E (toInt B.Y) → dist a' (y'.up n E) ≤ 2 * e)
    (d4 : DependsOnRV B.X a) (hfa' : DependsOnRV B.Y a') {E : Omega → ZMod (p ^ n)} (hE : IsUniform E)
    (h8 : prOf (fun ω => E ω ≠ zModDefOmega _ (toInt B.permuteVariableFact) ω) ≤ s.J⁻¹ ^ 4 / 2) :
    ∃ (g : Ren) (E₂ : Omega → ZMod (p ^ n)), permute g B.permuteVariableFact = B.permuteVariableFact ∧ IsUniform (paired (permute g E) E₂) ∧
      Indep B.Y (paired (permute g E) B.permuteVariableFact) ∧ Indep E₂ (paired (permute g E) B.permuteVariableFact) ∧
      dist (zeroEqGtEq θ B (a ⊞₂ a')) (eqGtAddMul θ y y' (truncMod p (j + 1) ∘ permute g E) (truncMod p (j + 1) ∘ E₂)) ≤ 12 * e := by
  have x3 := hs.isUniform_paired_permuteOmit B 6
  obtain ⟨g, hg, hi₁⟩ := h6 (T := permuteOmitNeZero B 6) (Z := B.Y) (E := E) x3.aux451 hE.1
  obtain ⟨H, hH, h9⟩ := hs.omegaImpZModIsUniformImp B.Y x3.snd
  obtain ⟨g₂, hg₂, hi₂⟩ := h6 (T := B.Y) (Z := paired (permute g E) (permuteOmitNeZero B 6)) (E := H) hi₁.symm hH.1
  set E₁ := permute g E
  set E₂ := permute g₂ H
  have i1 : Indep E₂ (paired E₁ (permuteOmitNeZero B 6)) := NSLam.indep7 hi₂ (NSLam.factorsThru_paired3 _ _)
  have i3 : IsUniform (paired E₁ E₂) :=
    isUniform_paired_iff_isUniform.2 ⟨hE.permute g, hH.permute g₂, (NSLam.indep4 i1 (NSLam.factorsThru_paired3 _ _)).symm⟩
  have loc4 := hs.loc_toInt3 B
  have l2 : Loc (toInt (permuteOmitNeZero B 6)) := x3.aux165.1.aux405 (factorsThru_toInt _)
  have h₁ : prOf (fun ω => E₁ ω ≠ zModDefOmega _ (toInt (permuteOmitNeZero B 6)) ω) ≤ s.J⁻¹ ^ 4 / 2 := by
    have := prOf_eq_gt_permute_ne_zMod_permute hE.1 l2 g
    rw [show permute g (toInt (permuteOmitNeZero B 6)) = toInt (permute g (permuteOmitNeZero B 6)) from rfl, show permute g (permuteOmitNeZero B 6) = permuteOmitNeZero B 6 from hg] at this
    exact this.trans_le h8
  have h₂ : prOf (fun ω => E₂ ω ≠ zModDefOmega _ (toInt B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5 := by
    have := prOf_eq_gt_permute_ne_zMod_permute hH.1 loc4 g₂
    rw [show permute g₂ (toInt B.Y) = toInt (permute g₂ B.Y) from rfl, hg₂] at this
    exact this.trans_le h9
  have share := hs.share
  have h10 : 0 ≤ s.J⁻¹ ^ 5 := hs.zero_le48
  have i4 : IsUniformEqGtAnd s E₂ (toInt B.Y) := ⟨hH.permute g₂, h₂.trans (by linarith)⟩
  have hjn : j + 1 ≤ n := hj
  have h11 : Eqv fun F : Omega → ZMod (p ^ n) => y (truncMod p (j + 1) ∘ F) := hy.comp (cardDiv_truncMod_zMod_pow hjn)
  have label : ∀ v : Fin 3, dist (B.g (zeroDefGe v) • (a ⊞₂ a'))
      (y (addMul (truncMod p (j + 1) ∘ E₁) (truncMod p (j + 1) ∘ E₂) ((zeroDefGe v : ℤ) - 6)) ⊞₂ y'.up (j + 1) (truncMod p (j + 1) ∘ E₂)) ≤
        4 * e := fun v => by
    set F := addMul E₁ E₂ ((zeroDefGe v : ℤ) - 6)
    have hF : IsUniformEqGtAnd s F (toInt (permuteOmitNeZero B (zeroDefGe v))) := by
      refine ⟨(isUniform_paired_addMul i3 _).aux165, ?_⟩
      refine (NSLam.prOf_le_prOf_add_prOf (NSLam.prOf_eq_gt_or (NSLam.prOf_eq_gt_or h₁ h₂) (hs.prOf_eq_gt_ne3 B le_rfl))
        (hs.prOf_eq_gt_ne3 B (zeroDef_le v)) fun ω e₁ e₂ => ?_).trans (by linarith)
      simp only [not_or, not_not, zModDefOmega] at e₁ e₂ ⊢
      simp only [F, addMul, e₁.1.1, e₁.1.2, e₁.2, e₂]
      push_cast
      ring
    have back := ha _ (hs.isUniform_permute_inv_toInt2 B hF)
    have hu : IsUniform (permute (B.g (zeroDefGe v))⁻¹ F) := hF.1.permute _
    rw [← _root_.dist_smul (B.g (zeroDefGe v)), h11 _ _ hu, permute_inv_eq2] at back
    rw [smulEqSmul, hfa' _ (B.permuteCoordOfField _), ← truncMod_comp_addMul_eq hjn]
    have up' : y'.up (j + 1) (truncMod p (j + 1) ∘ E₂) = y'.up n E₂ := by
      simp only [OmegaImpZMod.up]
      congr 1
      funext ω
      exact truncMod_eq_truncMod (Nat.le_succ j) hjn _
    rw [up']
    exact (dist_dist2 _ _ _ _).trans (by linarith [ha' E₂ i4])
  have i2 : IsUniform (paired (truncMod p (j + 1) ∘ E₁) (truncMod p (j + 1) ∘ E₂)) := NSAux15.isUniform_paired_truncMod_comp hjn hjn i3
  have h14 : ∀ v : Fin 3, DependsOnRV (paired B.X B.Y) (B.g (zeroDefGe v) • (a ⊞₂ a')) := fun v =>
    dependsOnRV_paired_smul B (dependsOnRV2 (d4.mono (NSLam.factorsThru_paired3 _ _)) (hfa'.mono (NSLam.factorsThru_paired _ _))) _
  refine ⟨g, E₂, hg, i3, hi₁.symm, i1, ?_⟩
  have subLe := dist_le_sum_dist5 hp (B.isUniform hs.two hs.le14).1 i2.1 h14 (dependsOnRV_paired_addMul_zeroDef hy hy' i2) θ
  simp only [Fin.sum_univ_three] at subLe
  exact subLe.trans (by linarith [label 0, label 1, label 2])

end Prime
end DefGlobalSystemDegreeFnPredBox
open DefGlobalSystemDegreeFnPredBox

theorem defGlobal5 (d4 : DefPredImpPrimeWindowLeSum) (d5 : DefPredImp) (o1 : OmegaImpOmega)
    (f3 : FactPrimeNeZeroModPSystemLam) : DefGlobalSystemDegreeFnPredBox := by
  intro K A d C n acc s hn x3 hC 𝒮 k j B θ v v' R D ς e y y₄ y' hA adm hk hk' hj hθ fn94 hv' hR hD he heqv h6
    hX hY
  obtain ⟨C₁, rfl, box⟩ := Arithmetic2.NSDef.isRat_add_add_abs (C₀ := 10) hA le_rfl 2 (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
  obtain ⟨C₂, rfl, x4⟩ := fn212 (n := n) (C₀ := 10) hA le_rfl 2 (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
  obtain ⟨box, x4, sizes, le2, hl, ht, tendstoAtTop, small, -, -, pos, anti⟩ := Arithmetic2.NSDef.of_abs_iff.1
    (box.and <| x4.and <| (Arithmetic2.NSDef.struct_one_pow n le_rfl).and <| (Arithmetic2.NSDef.le_one19 le_rfl).and <|
      (Arithmetic2.NSDef.le_lam 3 (Arithmetic2.NSDef.le204 (by norm_num))).and <|
      (Arithmetic2.NSDef.le254 1 (Arithmetic2.NSDef.le204 (by norm_num))).and <|
      (Arithmetic2.NSDef.mul_lam_pow_le 3 8 (Arithmetic2.NSDef.le204 (by norm_num)) (Arithmetic2.NSDef.fn261 (by intro _ _; omega))).and <|
      (Arithmetic2.NSDef.mul_lam_pow_mul_lamInv_add_one 2 0 1 (Arithmetic2.NSDef.le204 (by norm_num))).and Arithmetic2.NSDef.zero_lt_invPow_and_antitone_invPow_and) s adm.ok
  obtain ⟨-, -, -, -, -, -, x5, x6⟩ := d5 adm
  have hjn : j + 1 ≤ n := hj
  have h1 : 1 ≤ s.lam := by linarith
  have hJ1 : 1 ≤ s.J := by nlinarith [one_le_pow₀ (n := 8) h1]
  have sz : ∀ p : PrimeWindow 10 s.J, Struct23 s (((p.1 : ℕ)) ^ n) (s.fn65 n 10 k) (s.fn65 n 10 1) := fun p => sizes p 1 k le_rfl (by omega)
  have two := Sc.le187 s n 10 k
  have le14 := Sc.le187 s n 10 1
  have uXY := B.isUniform two le14
  have hat : ∀ p : PrimeWindow 10 s.J, 2 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 / 2 := fun p => by
    linarith [(sz p).share, (sz p).zero_le48]
  have mono : Monotone fun i => (s.fn65 n 10 i : ℝ) := monotone_nat_of_le_succ fun i => by
    have := x5 i
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(s.fn65 n 10 i).cast_nonneg (α := ℝ)]
  have h8 : 0 ≤ Real.log (size n s 0) := Real.log_nonneg (by exact_mod_cast (Sc.le187 s n 10 _).trans' one_le_two)
  have entropy : Real.log (s.fn65 n 10 k) + Real.log (s.fn65 n 10 1) ≤ Arithmetic2.NSDef.fn284 s ^ 2 := by
    have l₁ := Real.log_le_log (by show (0 : ℝ) < s.fn65 n 10 k; exact_mod_cast (show 0 < s.fn65 n 10 k by omega)) (mono (show k ≤ 3 * n + 51 - 0 by omega))
    have l₂ := Real.log_le_log (by show (0 : ℝ) < s.fn65 n 10 1; exact_mod_cast (show 0 < s.fn65 n 10 1 by omega)) (mono (show 1 ≤ 3 * n + 51 - 0 by omega))
    have : (1 : ℝ) ≤ n := by exact_mod_cast adm.order
    nlinarith
  have h9 : ∀ p : PrimeWindow 10 s.J, ∃ a : (𝒮 p).W.M.F, DependsOnRV B.X a ∧ ((∀ E, IsUniformEqGtAnd s E (toInt B.X) →
      dist (A.pushforwardEqRes p.1 v) ((𝒮 p).fn271 ((y p).up n E)) ≤ e) → dist (A.pushforwardEqRes p.1 v) ((𝒮 p).fn271 a) ≤ e) := fun p => by
    obtain ⟨E₀, x7, hpr⟩ := (sz p).fn218 B.X uXY.aux165
    exact dependsOnRV_dist_le f3 (𝒮 p) uXY.aux165 hjn (heqv p).1 ⟨x7, hpr.trans (by linarith [(sz p).share, (sz p).zero_le48])⟩ _ e
  have h10 : ∀ p : PrimeWindow 10 s.J, ∃ a : (𝒮 p).W.M.F, DependsOnRV B.Y a ∧ ((∀ E, IsUniformEqGtAnd s E (toInt B.Y) →
      dist (A.pushforwardEqRes p.1 v') ((𝒮 p).fn271 ((y' p).up n E)) ≤ e) → dist (A.pushforwardEqRes p.1 v') ((𝒮 p).fn271 a) ≤ e) := fun p => by
    obtain ⟨E₀, x7, hpr⟩ := (sz p).omegaImpZModIsUniformImp B.Y uXY.snd
    exact dependsOnRV_dist_le f3 (𝒮 p) uXY.snd hj.le (heqv p).2 ⟨x7, hpr.trans (by linarith [(sz p).share, (sz p).zero_le48])⟩ _ e
  choose a fa field57 using h9
  choose a' fa' na' using h10
  have h11 : ∀ p, DependsOnRV (paired B.X B.Y) (a p ⊞₂ a' p) := fun p =>
    dependsOnRV2 ((fa p).mono (NSLam.factorsThru_paired3 _ _)) ((fa' p).mono (NSLam.factorsThru_paired _ _))
  have field51 : 9 ≤ s.lam ^ 2 := by nlinarith
  have h14 : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
  obtain ⟨z, x8, -, x9⟩ := box v v' R R D D fn94 hv' (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨w, x2, x10⟩ := x4 𝒮 B z _ _ (fun p => a p ⊞₂ a' p) θ two le14 entropy x8 (by nlinarith)
    (by rw [show 3 * 2 + 2 = 8 from rfl]; linarith) h11 hθ
  have lt := one_le_pow₀ (n := 2) ht
  have h15 : s.lam ^ 9 ≤ s.lam ^ 255 := pow_le_pow_right₀ h1 (by norm_num)
  refine ⟨B.g 6 • w, fun p => condProj B.permuteVariableFact (zeroEqGtEq θ B (a p ⊞₂ a' p)), (x2.g hA _).mono (by nlinarith [mul_le_mul hl lt (by norm_num) (by linarith)])
    (by rw [show 3 * 2 + 2 = 8 from rfl, show 36 * 2 + 183 = 255 from rfl]; nlinarith [pow_succ s.lam 8, mul_le_mul_of_nonneg_left hl (pow_nonneg (by linarith : (0 : ℝ) ≤ s.lam) 8)]), fun p => dependsOnRV_condProj _ _, (((x9.eq_gt_and x10).eq_gt_and hX).eq_gt_and hY).mono
    (by rw [pow_zero, mul_one] at small; linarith) fun p ⟨⟨⟨hz, hw⟩, hx⟩, hy⟩ => ?_⟩
  have h16 : s.lamInvPow 2 ≤ 1 := by simpa [Sc.lamInvPow] using anti (Nat.zero_le 2)
  have h17 : dist (A.pushforwardEqRes p.1 z) ((𝒮 p).fn271 (a p ⊞₂ a' p)) ≤ 2 * e + 1 := by
    rw [Struct63.eq539]
    linarith [dist_triangle (A.pushforwardEqRes p.1 z) (A.pushforwardEqRes p.1 v ⊞₂ A.pushforwardEqRes p.1 v') ((𝒮 p).fn271 (a p) ⊞₂ (𝒮 p).fn271 (a' p)),
      dist_dist2 (A.pushforwardEqRes p.1 v) (A.pushforwardEqRes p.1 v') ((𝒮 p).fn271 (a p)) ((𝒮 p).fn271 (a' p)), field57 p hx, na' p hy]
  have x11 := (h6 p)
  have logMaxLeAdd : ∀ E, IsUniformEqGtAnd s E (toInt B.X) → dist (a p) ((y p).up n E) ≤ 2 * e := fun E hE => by
    rw [← Struct63.dist_eq_dist9 (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).fn271 (a p)) ((𝒮 p).fn271 ((y p).up n E)) (A.pushforwardEqRes p.1 v), hx E hE, field57 p hx,
      dist_comm (A.pushforwardEqRes p.1 v) ((𝒮 p).fn271 (a p))]
  have h18 : ∀ E, IsUniformEqGtAnd s E (toInt B.Y) → dist (a' p) ((y' p).up n E) ≤ 2 * e := fun E hE => by
    rw [← Struct63.dist_eq_dist9 (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).fn271 (a' p)) ((𝒮 p).fn271 ((y' p).up n E)) (A.pushforwardEqRes p.1 v'), hy E hE, na' p hy,
      dist_comm (A.pushforwardEqRes p.1 v') ((𝒮 p).fn271 (a' p))]
  have imp2 := fun E : Omega → ZMod ((p.1 : ℕ) ^ n) => aux85 (E := E) o1 B (sz p) (le2 p) hj (θ := θ) (heqv p).1 (heqv p).2 logMaxLeAdd h18 (fa p) (fa' p)
  refine ⟨?_, fun E' E₂' x12 => ?_, fun E hE hpr => ?_⟩
  · rw [pushforwardEq_smul_eq_smul_pushforwardEq]
    exact hw.1.trans (by linarith)
  · obtain ⟨E₀, x7, hpr⟩ := (sz p).fn218 (permuteOmitNeZero B 6) ((sz p).isUniform_paired_permuteOmit B 6).aux165
    obtain ⟨g, E₂, -, i2, -, -, hn⟩ := imp2 E₀ x7 (hpr.trans (hat p))
    obtain ⟨h, rfl, rfl⟩ := IsUniform.permute_eq_and_permute_eq (NSAux15.isUniform_paired_truncMod_comp hjn hjn i2) x12
    rw [← smul_eqGt_eq_eqGt3 (le2 p) θ (heqv p).1 (heqv p).2 (NSAux15.isUniform_paired_truncMod_comp hjn hjn i2), (projAbs_smul_eq_projAbs_and_smul_projAbs _ _).1]
    linarith [nrm_projAbs_le_nrm_projAbs (eqGtAddMul θ (y p) (y' p) (truncMod (p.1 : ℕ) (j + 1) ∘ permute g E₀) (truncMod (p.1 : ℕ) (j + 1) ∘ E₂))
      (zeroEqGtEq θ B (a p ⊞₂ a' p)), dist_comm (eqGtAddMul θ (y p) (y' p) (truncMod (p.1 : ℕ) (j + 1) ∘ permute g E₀) (truncMod (p.1 : ℕ) (j + 1) ∘ E₂))
      (zeroEqGtEq θ B (a p ⊞₂ a' p)), hw.2]
  · obtain ⟨g, E₂, hg, i2, iY, i1, hn⟩ := imp2 E hE hpr
    have mulCastSuccDef := NSAux15.isUniform_paired_truncMod_comp hjn hjn i2
    have hu : DependsOnRV (paired B.Y (permuteOmitNeZero B 6)) (zeroEqGtEq θ B (a p ⊞₂ a' p)) := by
      have : DependsOnRV (coordsOn B.I) (zeroEqGtEq θ B (a p ⊞₂ a' p)) := by
        rw [Lift.zeroEq_eq_condProj_coordsOn B two le14 (le2 p) θ (h11 p)]
        exact dependsOnRV_condProj _ _
      exact this.mono (NSLam.factorsThru2 (B.factorsThru_coordsOn two le14).2 (factorsThru_paired_permuteOmit B 6))
    have hc := (dependsOnRV4 (le2 p) mulCastSuccDef.1 (dependsOnRV_paired_addMul_zeroDef (heqv p).1 (heqv p).2 mulCastSuccDef) θ).mono
      (NSLam.factorsThru_paired4 (NSLam.factorsThru_paired _ _) (NSLam.factorsThru_paired3 _ _))
    have x13 := condProj_eq_condProj3 iY (NSLam.factorsThru_paired _ _) hu
    have x14 := condProj_eq_condProj3 (E := truncMod (p.1 : ℕ) (j + 1) ∘ permute g E) (V := truncMod (p.1 : ℕ) (j + 1) ∘ E₂) (NSLam.indep7 i1 fun ω ω' h => congrArg (truncMod (p.1 : ℕ) (j + 1)) h)
      (fun ω ω' h => congrArg (truncMod (p.1 : ℕ) (j + 1)) (congrArg Prod.fst h)) hc
    have h19 : Eqv fun F : Omega → ZMod ((p.1 : ℕ) ^ n) => y₄ p (truncMod (p.1 : ℕ) (j + 1) ∘ F) := (h6 p).1.comp (cardDiv_truncMod_zMod_pow hjn)
    have key : dist (condProj B.permuteVariableFact (zeroEqGtEq θ B (a p ⊞₂ a' p))) (y₄ p (truncMod (p.1 : ℕ) (j + 1) ∘ permute g E)) ≤ 12 * e := by
      rw [(h6 p).2 _ _ mulCastSuccDef, ← x13, eqGtAddMul, ← x14]
      exact (dist_condProj_le_dist _ _ _).trans hn
    rw [← _root_.dist_smul g, dependsOnRV_condProj _ _ g hg]
    exact (h19 g E hE).symm ▸ key
end Arithmetic2.E.NSIsUniformP
