module

public import Arithmetic.CoreLib.ModP.DistLeMulAddMulSqrtBinEntropy
import Arithmetic.CoreLib.ModP.ProjAbsMem
import Arithmetic.CoreLib.ModP.ZeroEqEqCondProjCoordsOn
import Arithmetic.CoreLib.ModP.IsUniformAndIndep
import Arithmetic.CoreLib.FinSystem.DimOfEqAppEqApp
import Arithmetic.CoreLib.RFiltration.TendstoEqGtDistAuxAtTopZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone

variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n C₀ : ℕ}

abbrev fn2 (A : GlobalSystem) (n C₀ : ℕ) (s : Sc) := ∀ p : PrimeWindow C₀ s.J, Struct63 (p := p.1) (A.res p.1) n s.lam s.invPow
def Eq20 {s : Sc} (𝒮 : fn2 A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : PrimeWindow C₀ s.J, (Omega → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : Omega → ℤ) : Prop :=
  AlmostAll ς fun p => ∀ E, IsUniformEqGtAnd s E V → dist (A.pushforwardEqRes p.1 y) ((𝒮 p).fn271 (x p E)) ≤ e

section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {field54 : ModPSystem p} {lam η : ℝ} (S : Struct63 field54 n lam η)
theorem Struct63.dist_eq_dist9 (x y : S.W.M.F) : dist (S.fn271 x) (S.fn271 y) = dist x y :=
  (FinSystem.isometry4 S.φ S.dimOf).dist_eq x y
theorem Struct63.eq539 (x y : S.W.M.F) : S.fn271 (x ⊞₂ y) = S.fn271 x ⊞₂ S.fn271 y := FinSystem.eq551 S.φ S.dimOf x y
theorem Struct63.smul_eq_smul43 (c : ℝ≥0) (x : S.W.M.F) : S.fn271 (c • x) = c • S.fn271 x :=
  RFiltration.pushforward_smul_eq_smul _ S.dimOf (S.φ.app Unit).map_top' c x
theorem Struct63.smul_eq_smul36 (g : Ren) (x : S.W.M.F) : S.fn271 (g • x) = g • S.fn271 x := S.smulEqSmul3 g x
theorem Struct63.aux_eq_aux10 (a : ℝ≥0) (x : S.W.M.F) : S.fn271 (x.aux11 a) = (S.fn271 x).aux11 a :=
  RFiltration.pushforward_aux_eq_aux _ S.dimOf (S.φ.app Unit).map_top' a x
theorem Struct63.average_eq_average_and (x : S.W.M.F) : (S.fn271 x).average = x.average ∧ nrm (S.fn271 x) = nrm x :=
  ⟨FinSystem.average_eq_average4 S.φ S.dimOf x, (RFiltration.inner__le_inner__pushforward_and_nrm _ S.dimOf (S.φ.app Unit).map_top' x x).2⟩
theorem Struct63.zero_eq_zero30 : S.fn271 0 = 0 := FinSystem.zero_eq_zero29 S.φ S.dimOf
theorem Struct63.ofRV_eq_ofRV2 {Γ : Type} {Z : Omega → Γ} (h : Loc Z) : S.fn271 (ofRV S.W Z) = ofRV field54 Z := S.varPathCoordIdxIsTame _ (ker_isTame h)
theorem Struct63.leSub_eq_leSub_field (I : Finset CoordIdx) : S.fn271 (leSubTopDef S.W I) = leSubTopDef field54 I := S.varPathCoordIdxIsTame _ ⟨I, VarPath.leSub_tame le_top⟩
theorem Struct63.proj_abs_mem_smul (Γ : Subgroup Ren) [Finite Γ] (x : S.W.M.F) :
    S.fn271 (Convexity.proj {y | ∀ g ∈ Γ, g • y = y} x) = Convexity.proj {y | ∀ g ∈ Γ, g • y = y} (S.fn271 x) := by
  have := Fintype.ofFinite Γ
  have fixed : ∀ {X : Type} [MulAction Ren X], {y : X | ∀ g ∈ Γ, g • y = y} = MulAction.fixedPoints Γ X :=
    Set.ext fun _ => ⟨fun h g => h g g.2, fun h g hg => h ⟨g, hg⟩⟩
  have : IsIsometricSMul Γ S.W.M.F := ⟨fun g => isometry_smul _ g.1⟩
  have : IsIsometricSMul Γ field54.M.F := ⟨fun g => isometry_smul _ g.1⟩
  rw [fixed, fixed, ← Convexity.structureEq_univ_eq_gt_one_div_card, ← Convexity.structureEq_univ_eq_gt_one_div_card]
  refine (Convexity.structureEq_eq_structureEq_eq_gt _ _ _ (fun _ _ => by positivity) (by simp) (FinSystem.isometry4 S.φ S.dimOf)).trans ?_
  congr 1
  exact funext fun g : Γ => S.smulEqSmul3 g.1 x
theorem Struct63.eqGt_eq_eqGt_eq {k : ℕ} {c : Fin k → ℤ} (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    (z : Fin k → S.W.M.F) (s : ℤ) : S.fn271 (eqGt5 p c z s) = eqGt5 p c (fun v => S.fn271 (z v)) s :=
  (eqGt_eq_gt_eq3 p hc S.φ S.dimOf z s).symm
end Inc

namespace Eq20
variable {s : Sc} {𝒮 : fn2 A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : PrimeWindow C₀ s.J, (Omega → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : Omega → ℤ}
theorem mono (h : Eq20 𝒮 ς e y x V) {arg33 e' : ℝ} (h6 : ς ≤ arg33) (he : e ≤ e') : Eq20 𝒮 arg33 e' y x V :=
  AlmostAll.mono h h6 fun _ H E hE => (H E hE).trans he
theorem g (h : Eq20 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : Ren) :
    Eq20 𝒮 ς e (g • y) x (permute g V) := AlmostAll.mono h le_rfl fun p H E hE => by
  have back : ∀ {Γ : Type} (Z : Omega → Γ), permute g⁻¹ (permute g Z) = Z ∧ permute g (permute g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω => congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.permute (hV.permute g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, Struct63.smul_eq_smul36, pushforwardEq_smul_eq_smul_pushforwardEq, _root_.dist_smul]
  exact H _ hat
end Eq20
private theorem log_card_zMod_one_pow_le (n C₀ : ℕ) : ∀ᶠ s : Sc in abs5, ∀ p : PrimeWindow C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [mul_pow_le_lam (n * (C₀ + 1)) 1, aux494, le269 2] with s hl ⟨ht, _, tendstoAtTop⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * s.t) := by gcongr; exact this
    _ = n * (C₀ + 1) * s.t ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans tendstoAtTop
set_option linter.unusedVariables false in
theorem add_lamInv_of_abs_omega (h₀ : 10 ≤ C₀) (c : ℕ) : ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : Omega → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (ofRV (𝒮 p).W)) → Pred4 s n C₀ V' →
    prOf (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → Eq20 𝒮 ς e y x V → Eq20 𝒮 ς (e + s.lamInvPow c) y x V' := by
  filter_upwards [lam_pow_mul_sqrt_of_abs_zero (c + 1), log_card_zMod_one_pow_le n C₀, le269 4, le_lam 4, zero_lt_invPow_and_antitone_invPow_and]
    with s field119 card tendstoAtTop hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx fn218 x3 h
  refine AlmostAll.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, isUniform, imp2⟩ := fn218.2 p
  have h10 : 0 ≤ s.J⁻¹ := by positivity
  have h11 : s.J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hat : IsUniformEqGtAnd s E₀ V := by
    refine ⟨isUniform, (NSLam.prOf_le_prOf_add_prOf imp2 x3 fun ω h₁ h₂ => ?_).trans ?_⟩
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, zModDefOmega, zModDefOmega, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left h11 (pow_nonneg h10 4)]
  have field16 : prOf (fun ω => E₀ ω ≠ E ω) ≤ s.J⁻¹ ^ 3 := by
    refine (NSLam.prOf_le_prOf_add_prOf imp2 hE.2 fun ω h₁ h₂ => ?_).trans ?_
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left h11 (pow_nonneg h10 4), mul_le_mul_of_nonneg_left h11 (pow_nonneg h10 3),
        pow_nonneg h10 3]
  have fn230 : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ h10 h11 3).trans (by norm_num)
  have le : IsUniformPairedImp 0 (x p) fun E => (1 : ℝ≥0) • ofRV (𝒮 p).W E := by simpa only [one_smul] using le_iff_le3.1 (hx p).2
  have move := dist_le_mul_add_mul_sqrt_binEntropy (hx p).1 le isUniform hE.1 field16 fn230
  have fn224 := (field119 _ _ (pow_nonneg h10 3) le_rfl (card p)).trans (anti (Nat.le_succ c))
  have four : 4 ≤ s.lam ^ (c + 1) := hl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [Struct63.dist_eq_dist9]
  refine move.trans (le_trans ?_ fn224)
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  gcongr

variable (hA : Struct65 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem isRat_add_one_and_of_abs_omega (c : ℕ) : ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : Omega → ℤ),
    (∀ p E, IsUniform E → Pred42 (x p E) ∧ nrm (x p E) ≤ 1 ∧ (x p E).average = 0) → Pred4 s n C₀ V → ς < 1 → e ≤ 1 / 2 →
    IsRat d y R B → Eq20 𝒮 ς e y x V →
    ∃ y', IsRat d y' (s.t + 1) B ∧ Eq20 𝒮 ς (e + s.lamInvPow c) y' x V := by
  filter_upwards [dist_aux_le_lamInv_of_abs_valLattice (c + 1), Pred4.hat, zero_lt25 h₀, le254 100, aux494, mul_lam_pow_mul_lamInv_add_one 2 0 0, zero_lt_invPow_and_antitone_invPow_and]
    with s clip hat hn ht ⟨_, h8, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx fn218 h6 he hy h
  set a := s.t.toNNReal
  have ha : (a : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √s.t ≤ s.t := by
    have : 10 ≤ √s.t := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ s.t by linarith)]
  have imp2 : ∀ p E, IsUniform E → dist (A.pushforwardEqRes p.1 y) ((𝒮 p).fn271 (x p E)) ≤ e →
      dist (A.pushforwardEqRes p.1 (y.aux11 a)).average2 ((𝒮 p).fn271 (x p E)) ≤ e + s.lamInvPow (c + 1) ∧
        |(y.aux11 a).average| ≤ e + s.lamInvPow (c + 1) := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := clip (x p E) a sub (ha.trans_le (h8.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
      ((mul_le_of_le_one_right (by positivity) hn).trans (root.trans_eq ha.symm))
    have h₂ := (RFiltration.lipschitzWith_one_aux a).dist_le_mul (A.pushforwardEqRes p.1 y) ((𝒮 p).fn271 (x p E))
    rw [← Struct63.dist_eq_dist9, Struct63.aux_eq_aux10, dist_comm] at h₁
    rw [NNReal.coe_one, one_mul, ← GlobalSystem.pushforwardEq_aux_eq_pushforwardEq2] at h₂
    have h₃ := (dist_triangle _ _ _).trans (add_le_add (h₂.trans H) h₁)
    have h₄ := dist_average_le_dist_average (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass (A.pushforwardEqRes p.1 (y.aux11 a))
      (((𝒮 p).average_eq_average_and _).1.trans mean)
    rw [GlobalSystem.pushforwardEq_average_eq_average] at h₄
    exact ⟨h₄.1.trans h₃, h₄.2.trans h₃⟩
  obtain ⟨p, hp⟩ := AlmostAll.aux355 h h6 hn
  obtain ⟨E, hE⟩ := hat fn218 p
  have mean := (imp2 p E hE.1 (hp E hE)).2
  have fn230 : s.lamInvPow (c + 1) ≤ 1 / 2 := by
    have := anti (show 0 + 0 + 1 ≤ c + 1 by omega)
    rw [pow_zero, Sc.lamInvPow, Sc.lamInvPow, pow_zero] at small
    rw [Sc.lamInvPow, Sc.lamInvPow] at this
    rw [Sc.lamInvPow]
    linarith
  refine ⟨_, (hy.aux11 hA a).mono (by linarith) le_rfl, AlmostAll.mono h le_rfl fun p H E hE => ?_⟩
  rw [Lift.pushforwardEq_average_eq_pushforwardEq]
  exact (imp2 p E hE.1 (H E hE)).1.trans (by linarith [anti (Nat.le_succ c)])
theorem add_and_abs (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) {Γ : Type} (Z : Omega → Γ) (v : A.M.F)
    (R B : ℝ) (h9 : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (condProj Z v) ≤ s.lamInvPow c ∧ AlmostAll (s.lamInvPow c) fun p =>
      dist (A.pushforwardEqRes p.1 w) ((𝒮 p).fn271 (condProj Z (h9 p))) ≤ dist (A.pushforwardEqRes p.1 v) ((𝒮 p).fn271 (h9 p)) + s.lamInvPow c := by
  obtain ⟨C', hC'⟩ := Lift.add_add_abs hA h₀ (c + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hC', mul_lam_pow_mul_lamInv_add_one 3 0 c, le_lam 1, zero_lt_invPow_and_antitone_invPow_and]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B h9 eqGt5 fn94 hR hB
  rw [pow_zero, mul_one, add_zero] at small
  have x3 := pos (c + 1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.dist_projAbs_condProj_le eqGt5 v x3).and
    (eventually_all.2 fun p => Lift.dist_projAbs_condProj_le eqGt5 (h9 p) x3)).exists
  have := Lift.finite4 Z I
  obtain ⟨w, hw, imp2, x2⟩ := mean (Lift.fn172 Z I) v R B fn94 (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add imp2 hI).trans (by linarith)),
    x2.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.dist_projAbs_le_dist (Lift.fn172 Z I) (A.pushforwardEqRes p.1 v) ((𝒮 p).fn271 (h9 p))
  have h₃ := hIP p
  rw [← Struct63.dist_eq_dist9, Struct63.proj_abs_mem_smul] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
theorem field42 (c : ℕ) : ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) (v : A.M.F) (R B : ℝ) (h9 : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → AlmostAll (s.lamInvPow c) fun p =>
      nrm (projAbsRenSmul (h9 p)) ≤ dist (A.pushforwardEqRes p.1 v) ((𝒮 p).fn271 (h9 p)) + s.lamInvPow c := by
  obtain ⟨C', hC'⟩ := add_and_abs (n := n) hA h₀ (c + 1)
  filter_upwards [hC', mul_lam_pow_mul_lamInv_add_one 2 0 c, le_lam 1, zero_lt_invPow_and_antitone_invPow_and]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B h9 fn94 hR hB
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, imp2, x2⟩ := proj 𝒮 (fun _ => ()) v R B h9 ⟨∅, fun _ _ _ => rfl⟩ fn94
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [condProj_eq_gt_eq, (inPolar_iff_projAbs_eq v).1 (inPolar3 fn94.mean)] at imp2
  refine x2.mono (anti c.le_succ) fun p h => ?_
  rw [condProj_eq_gt_eq] at h
  have := dist_triangle_left ((𝒮 p).fn271 (projAbsRenSmul (h9 p))) 0 (A.pushforwardEqRes p.1 w)
  rw [← nrm, ← nrm, ((𝒮 p).average_eq_average_and _).2, (pushforwardEq_average_eq_average p.1 w).2, nrm.eq_1 w] at this
  linarith
theorem isRat_mul_add_mul (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in abs5, ∀ (𝒮 : fn2 A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F)
    (R D : ℝ) (h10 : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ s.t ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, DependsOnRV (paired B.X B.Y) (h10 p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * s.t ^ 2) (3 * D + s.lam ^ C') ∧ dist w (condProj B.X w) ≤ s.lamInvPow c ∧
      nrm w ≤ 3 * nrm z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ AlmostAll (s.lamInvPow c) fun p =>
        let e := 3 * dist (A.pushforwardEqRes p.1 z) ((𝒮 p).fn271 (h10 p)) + 20
        let u := zeroEqGtEq (mulSubDiv s.invPow s.lam) B (h10 p)
        dist (B.g 6 • A.pushforwardEqRes p.1 w) ((𝒮 p).fn271 (condProj B.permuteVariableFact u)) ≤ e ∧ nrm (projAbsRenSmul u) ≤ e ∧ nrm (projAbsRenSmul (condProj B.permuteVariableFact u)) ≤ e := by
  obtain ⟨C₁, pre⟩ := Lift.abs9 hA h₀ (c + 3)
  obtain ⟨C₂, proj⟩ := add_and_abs (n := n) hA h₀ (c + 3)
  set m := C₁ + C₂
  refine ⟨m + 1, ?_⟩
  filter_upwards [pre, proj, field42 (n := n) hA h₀ (c + 3), Lift.le_one19 h₀, le_lam 18, mul_pow_le_lam 1 2, le254 1,
    mul_lam_pow_le 3 m, le269 2, mul_lam_pow_mul_lamInv_add_one 5 0 c, zero_lt_invPow_and_antitone_invPow_and]
    with s pre proj field42 le2 hl h8 ht hm tendstoAtTop small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D h10 hq hq' entropy hz hR hD fix
  have h1 : 1 ≤ s.lam := by linarith
  have powerOf : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have h11 : s.lamInvPow (c + 3) ≤ 1 := by simpa [Sc.lamInvPow] using anti (Nat.zero_le (c + 3))
  have h14 : 5 * s.lamInvPow (c + 3) ≤ s.lamInvPow c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨powerOf (by omega), powerOf (by omega), by positivity⟩
  have low : 18 ≤ s.lam * s.t ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * s.t ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), powerOf (show c + 1 ≤ c + 2 by omega), powerOf (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left h8 (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.coordsOn_eq_log_add B hq hq'] at entropy ⊢
  obtain ⟨v, x3, h15, x4⟩ := pre (fun i => B.g (zeroDefGe i) • z) R D B.I (mulSubDiv s.invPow s.lam) (fun _ => hz.g hA _)
    (hR.trans (powerOf (by omega))) hD entropy (Lift.mulSub_invPow_lam_le (by linarith))
  obtain ⟨u, x5, x6, x7⟩ := proj 𝒮 (coordsOn B.I) v _ _ (fun p => eqGt5 p.1 (fun i => (zeroDefGe i : ℤ))
    (fun i => B.g (zeroDefGe i) • h10 p) 6 ⊞₂ mulSubDiv s.invPow s.lam • leSubTopDef (𝒮 p).W B.I) (isUniform_coordsOn _).1 x3 (by linarith)
    (by linarith)
  have l2 : Loc B.permuteVariableFact := Loc.permute ⟨_, dependsOn_coordOf_coordIdx_finset_coordIdx_set q B.field84⟩ _
  obtain ⟨w, x8, x9, x10⟩ := proj 𝒮 B.permuteVariableFact u _ _ (fun p => zeroEqGtEq (mulSubDiv s.invPow s.lam) B (h10 p)) l2 x5
    (by linarith) (by linarith)
  have x11 := field42 𝒮 u _ _ (fun p => zeroEqGtEq (mulSubDiv s.invPow s.lam) B (h10 p)) x5 (by linarith) (by linarith)
  have x12 := field42 𝒮 w _ _ (fun p => condProj B.permuteVariableFact (zeroEqGtEq (mulSubDiv s.invPow s.lam) B (h10 p))) x8 (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (x8.g hA _).mono (by linarith) (by linarith [step m]), ?_, ?_,
    ((((x4.eq_gt_and x7).eq_gt_and x10).eq_gt_and x11).eq_gt_and x12).mono (by linarith) ?_⟩
  ·
    have cc := (zeroZero_abs_dependsOnRV_and (X := A.M.F) B.permuteVariableFact).1.isClosedConvex (zeroZero_abs_dependsOnRV_and B.permuteVariableFact).2
    rw [← _root_.dist_smul (B.g 6), smul_condProj_eq_condProj, smul_inv_smul]
    exact ((Convexity.dist_proj_le_dist cc w (Convexity.proj_mem cc u)).trans x9).trans (by linarith [pos (c + 3)])
  · have h16 : ∀ (g : Ren) (y : A.M.F), nrm (g • y) = nrm y := fun g y => by
      rw [nrm, nrm, ← _root_.dist_smul g y, smul_zero_eq_zero3]
    have h₁ := Lift.nrm_condProj_le_nrm B.permuteVariableFact u
    have h₂ := Lift.nrm_condProj_le_nrm (coordsOn B.I) v
    simp only [h16, Fin.sum_univ_three] at h15 ⊢
    unfold nrm at h₁ h₂ h15 ⊢
    linarith [dist_triangle w (condProj B.permuteVariableFact u) 0, dist_triangle u (condProj (coordsOn B.I) v) 0]
  · rintro p ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    have h₁ := h₁ fun i => (𝒮 p).fn271 (B.g (zeroDefGe i) • h10 p)
    rw [← Lift.zeroEq_eq_condProj_coordsOn B hq hq' (le2 p) _ (fix p), Struct63.eq539, Struct63.smul_eq_smul43, Struct63.leSub_eq_leSub_field,
      Struct63.eqGt_eq_eqGt_eq _ (injective_eq_gt_zeroDef_algebraicClosure_zMod (le2 p))] at h₂
    have fn225 : ∀ g : Ren, dist (A.pushforwardEqRes p.1 (g • z)) ((𝒮 p).fn271 (g • h10 p)) = dist (A.pushforwardEqRes p.1 z) ((𝒮 p).fn271 (h10 p)) :=
      fun g => by rw [pushforwardEq_smul_eq_smul_pushforwardEq, Struct63.smul_eq_smul36, _root_.dist_smul]
    simp only [fn225, Fin.sum_univ_three] at h₁
    have h₂ := h₂.trans (add_le_add_left h₁ _)
    rw [pushforwardEq_smul_eq_smul_pushforwardEq, smul_inv_smul]
    exact ⟨by linarith, by linarith [pos (c + 3)], by linarith⟩

end CoreLib.ModP
