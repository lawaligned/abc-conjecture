import Arithmetic.CoreLib.ModP.DistLeMulAddMulSqrtBinEntropy
import Arithmetic.CoreLib.ModP.ProjAbsMem
import Arithmetic.CoreLib.ModP.ZeroEqEqCondProjCoordsOn
import Arithmetic.CoreLib.ModP.IsUniformAndIndep
import Arithmetic.CoreLib.FinSystem.DimOfEqAppEqApp
import Arithmetic.CoreLib.RFiltration.TendstoEqGtDistAuxAtTopZero
import Arithmetic.NSDef.PowLeLam
import Arithmetic.CoreLib.ModP.Lemmas3
import Arithmetic.CoreLib.ModP.Lemmas8
import Arithmetic.CoreLib.ModP.AverageEqAverageAnd
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
variable [Arithmetic2.NSDef.Def2]
open MetricCone
variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ} {n C₀ : ℕ}
abbrev _root_.Arithmetic2.NSDef.fn2 (A : GlobalSystem) (n C₀ : ℕ) (s : Sc) := ∀ p : PrimeWindow C₀ s.J, Struct63 (p := p.1) (A.res p.1) n s.lam (Arithmetic2.NSDef.invPow s)
def _root_.Arithmetic2.NSDef.Eq20 {s : Sc} (𝒮 : Arithmetic2.NSDef.fn2 A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : PrimeWindow C₀ s.J, (Omega → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : Omega → ℤ) : Prop :=
  AlmostAll ς fun p => ∀ E, IsUniformEqGtAnd s E V → dist (A.pushforwardEqRes p.1 y) ((𝒮 p).fn271 (x p E)) ≤ e
namespace Eq20
variable {s : Sc} {𝒮 : Arithmetic2.NSDef.fn2 A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : PrimeWindow C₀ s.J, (Omega → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : Omega → ℤ}
theorem _root_.Arithmetic2.NSDef.Eq20.mono (h : Arithmetic2.NSDef.Eq20 𝒮 ς e y x V) {arg33 e' : ℝ} (h6 : ς ≤ arg33) (he : e ≤ e') : Arithmetic2.NSDef.Eq20 𝒮 arg33 e' y x V :=
  AlmostAll.mono h h6 fun _ H E hE => (H E hE).trans he
theorem _root_.Arithmetic2.NSDef.Eq20.g (h : Arithmetic2.NSDef.Eq20 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : Ren) :
    Arithmetic2.NSDef.Eq20 𝒮 ς e (g • y) x (permute g V) := AlmostAll.mono h le_rfl fun p H E hE => by
  have back : ∀ {Γ : Type} (Z : Omega → Γ), permute g⁻¹ (permute g Z) = Z ∧ permute g (permute g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω => congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.permute (hV.permute g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, Struct63.smul_eq_smul36, pushforwardEq_smul_eq_smul_pushforwardEq, _root_.dist_smul]
  exact H _ hat
end Eq20
private theorem _root_.Arithmetic2.NSDef.log_card_zMod_one_pow_le (n C₀ : ℕ)
    [Arithmetic2.NSDef.Pred12 (n : ℝ)] [Arithmetic2.NSDef.Pred12 (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ p : PrimeWindow C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [Arithmetic2.NSDef.log_le5,
    Arithmetic2.NSDef.mul_pow_le_lam (n * (C₀ + 1)) 1 (Arithmetic2.NSDef.mul_add_one_le3 n C₀) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.aux494,
    Arithmetic2.NSDef.le269 2 (Arithmetic2.NSDef.le204 (by norm_num))] with s x4 hl ⟨ht, _, tendstoAtTop⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * (Arithmetic2.NSDef.fn284 s)) := by gcongr; exact this.trans (mul_le_mul_of_nonneg_left x4 (by positivity))
    _ = n * (C₀ + 1) * (Arithmetic2.NSDef.fn284 s) ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans tendstoAtTop
set_option linter.unusedVariables false in
theorem _root_.Arithmetic2.NSDef.add_lamInv_of_abs_omega (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic2.NSDef.Pred12 (n : ℝ)] [Arithmetic2.NSDef.Pred12 (C₀ : ℝ)] (h8 : 4 * c + 5 ≤ Arithmetic2.NSDef.Def2.be) : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ (𝒮 : Arithmetic2.NSDef.fn2 A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : Omega → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (ofRV (𝒮 p).W)) → Pred4 s n C₀ V' →
    prOf (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → Arithmetic2.NSDef.Eq20 𝒮 ς e y x V → Arithmetic2.NSDef.Eq20 𝒮 ς (e + s.lamInvPow c) y x V' := by
  filter_upwards [Arithmetic2.NSDef.lam_pow_mul_sqrt_of_abs_zero (c + 1) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.log_card_zMod_one_pow_le n C₀,
    Arithmetic2.NSDef.le269 4 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.le_lam 4 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.zero_lt_invPow_and_antitone_invPow_and]
    with s field119 card tendstoAtTop hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx fn218 x4 h
  clear h8
  refine AlmostAll.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, isUniform, imp2⟩ := fn218.2 p
  have h10 : 0 ≤ s.J⁻¹ := by positivity
  have h11 : s.J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hat : IsUniformEqGtAnd s E₀ V := by
    refine ⟨isUniform, (NSLam.prOf_le_prOf_add_prOf imp2 x4 fun ω h₁ h₂ => ?_).trans ?_⟩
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
theorem _root_.Arithmetic2.NSDef.isRat_add_one_and_of_abs_omega (c : ℕ)
    (h8 : 4 * c + 5 ≤ Arithmetic2.NSDef.Def2.be) : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ (𝒮 : Arithmetic2.NSDef.fn2 A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : Omega → ℤ),
    (∀ p E, IsUniform E → Pred42 (x p E) ∧ nrm (x p E) ≤ 1 ∧ (x p E).average = 0) → Pred4 s n C₀ V → ς < 1 → e ≤ 1 / 2 →
    IsRat d y R B → Arithmetic2.NSDef.Eq20 𝒮 ς e y x V →
    ∃ y', IsRat d y' ((Arithmetic2.NSDef.fn284 s) + 1) B ∧ Arithmetic2.NSDef.Eq20 𝒮 ς (e + s.lamInvPow c) y' x V := by
  filter_upwards [Arithmetic2.NSDef.dist_aux_le_lamInv_of_abs_valLattice (c + 1) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.zMod_one_pow_isUniform_of_abs_omega,
    Arithmetic2.NSDef.zero_lt25 h₀,
    Arithmetic2.NSDef.le254 100 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.aux494,
    Arithmetic2.NSDef.mul_lam_pow_mul_lamInv_add_one 2 0 0 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.zero_lt_invPow_and_antitone_invPow_and]
    with s clip hat hn ht ⟨_, h10, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx fn218 h6 he hy h
  clear h8
  set a := (Arithmetic2.NSDef.fn284 s).toNNReal
  have ha : (a : ℝ) = (Arithmetic2.NSDef.fn284 s) := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √(Arithmetic2.NSDef.fn284 s) ≤ (Arithmetic2.NSDef.fn284 s) := by
    have : 10 ≤ √(Arithmetic2.NSDef.fn284 s) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ (Arithmetic2.NSDef.fn284 s) by linarith)]
  have imp2 : ∀ p E, IsUniform E → dist (A.pushforwardEqRes p.1 y) ((𝒮 p).fn271 (x p E)) ≤ e →
      dist (A.pushforwardEqRes p.1 (y.aux11 a)).average2 ((𝒮 p).fn271 (x p E)) ≤ e + s.lamInvPow (c + 1) ∧
        |(y.aux11 a).average| ≤ e + s.lamInvPow (c + 1) := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := clip (x p E) a sub (ha.trans_le (h10.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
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
theorem _root_.Arithmetic2.NSDef.add_and_abs (c : ℕ)
    [Arithmetic2.NSDef.Pred12 (C : ℝ)] (h8 : 30 * c + 49 ≤ Arithmetic2.NSDef.Def2.be) : ∃ C' : ℕ, C' = 30 * c + 47 ∧ (∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ (𝒮 : Arithmetic2.NSDef.fn2 A n C₀ s) {Γ : Type} (Z : Omega → Γ) (v : A.M.F)
    (R B : ℝ) (h9 : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (condProj Z v) ≤ s.lamInvPow c ∧ AlmostAll (s.lamInvPow c) fun p =>
      dist (A.pushforwardEqRes p.1 w) ((𝒮 p).fn271 (condProj Z (h9 p))) ≤ dist (A.pushforwardEqRes p.1 v) ((𝒮 p).fn271 (h9 p)) + s.lamInvPow c) := by
  obtain ⟨C', x2, hC'⟩ := Arithmetic2.NSDef.add_add_abs hA h₀ (c + 1) (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    Arithmetic2.NSDef.mul_lam_pow_mul_lamInv_add_one 3 0 c (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.le_lam 1 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.zero_lt_invPow_and_antitone_invPow_and]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B h9 eqGt5 fn94 hR hB
  clear h8 x2
  rw [pow_zero, mul_one, add_zero] at small
  have x4 := pos (c + 1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.dist_projAbs_condProj_le eqGt5 v x4).and
    (eventually_all.2 fun p => Lift.dist_projAbs_condProj_le eqGt5 (h9 p) x4)).exists
  have := Lift.finite4 Z I
  obtain ⟨w, hw, imp2, x3⟩ := mean (Lift.fn172 Z I) v R B fn94 (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add imp2 hI).trans (by linarith)),
    x3.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.dist_projAbs_le_dist (Lift.fn172 Z I) (A.pushforwardEqRes p.1 v) ((𝒮 p).fn271 (h9 p))
  have h₃ := hIP p
  rw [← Struct63.dist_eq_dist9, Struct63.proj_abs_mem_smul] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
theorem _root_.Arithmetic2.NSDef.field42 (c : ℕ)
    [Arithmetic2.NSDef.Pred12 (C : ℝ)] (h8 : 30 * c + 79 ≤ Arithmetic2.NSDef.Def2.be) : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ (𝒮 : Arithmetic2.NSDef.fn2 A n C₀ s) (v : A.M.F) (R B : ℝ) (h9 : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → AlmostAll (s.lamInvPow c) fun p =>
      nrm (projAbsRenSmul (h9 p)) ≤ dist (A.pushforwardEqRes p.1 v) ((𝒮 p).fn271 (h9 p)) + s.lamInvPow c := by
  obtain ⟨C', x2, hC'⟩ := Arithmetic2.NSDef.add_and_abs (n := n) hA h₀ (c + 1) (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
  filter_upwards [hC',
    Arithmetic2.NSDef.mul_lam_pow_mul_lamInv_add_one 2 0 c (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.le_lam 1 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.zero_lt_invPow_and_antitone_invPow_and]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B h9 fn94 hR hB
  clear h8 x2
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, imp2, x3⟩ := proj 𝒮 (fun _ => ()) v R B h9 ⟨∅, fun _ _ _ => rfl⟩ fn94
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [condProj_eq_gt_eq, (inPolar_iff_projAbs_eq v).1 (inPolar3 fn94.mean)] at imp2
  refine x3.mono (anti c.le_succ) fun p h => ?_
  rw [condProj_eq_gt_eq] at h
  have := dist_triangle_left ((𝒮 p).fn271 (projAbsRenSmul (h9 p))) 0 (A.pushforwardEqRes p.1 w)
  rw [← nrm, ← nrm, ((𝒮 p).average_eq_average_and _).2, (pushforwardEq_average_eq_average p.1 w).2, nrm.eq_1 w] at this
  linarith
end CoreLib.ModP
