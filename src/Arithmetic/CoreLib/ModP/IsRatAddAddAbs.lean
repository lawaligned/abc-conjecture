import Arithmetic.CoreLib.ModP.ToInt
import Arithmetic.CoreLib.ModP.PushforwardEqSmulEqSmulPushforwardEq
import Arithmetic.CoreLib.RFiltration.DistAuxEqAbs
import Arithmetic.NSDef.PowLeLam
import Arithmetic.CoreLib.ModP.PredOfAbsOmega
import Arithmetic.CoreLib.ModP.DistAuxLeLamInvOfAbsValLattice
import Arithmetic.CoreLib.ModP.AlmostAllLamInvPrimeWindowEq
import Arithmetic.CoreLib.DegreeFn.OneNamespaceGlobalSystem
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
variable [Arithmetic2.NSDef.Def2]
open MetricCone
variable {A : GlobalSystem} {d : DegreeFn A} {C : ℝ}
private theorem _root_.Arithmetic2.NSDef.zero_lt_lamInv_add_one_and_mul (k : ℝ) (c : ℕ)
    (hT : k ≤ Arithmetic2.NSDef.Def2.T) :
    ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, 0 < s.lamInvPow (c + 1) ∧ k * s.lamInvPow (c + 1) ≤ s.lamInvPow c ∧ s.lamInvPow c ≤ 1 := by
  filter_upwards [Arithmetic2.NSDef.mul_lam_pow_mul_lamInv_add_one k 0 c hT,
    Arithmetic2.NSDef.zero_lt_invPow_and_antitone_invPow_and] with s hk ⟨_, _, pos, anti⟩
  exact ⟨pos _, by simpa using hk, by simpa [Sc.lamInvPow] using anti (Nat.zero_le c)⟩
private theorem _root_.Arithmetic2.NSDef.almostAll_lamInv_primeWindow_eq_of_abs_primes {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ)
    (h6 : b + 2 * c + 1 ≤ Arithmetic2.NSDef.Def2.be) : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) →
    AlmostAll (s.lamInvPow c) fun p : PrimeWindow C₀ s.J => s.lam ^ b * f p.1 ≤ s.lamInvPow c ^ 2 := by
  filter_upwards [Arithmetic2.NSDef.pow_le6 h₀,
    Arithmetic2.NSDef.mul_lam_pow_le 1 c (Arithmetic2.NSDef.le204 (by norm_num)) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.mul_lam_pow_le 1 (b + 2 * c) (Arithmetic2.NSDef.le204 (by norm_num)) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.le269 2 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.le_lam 1 (Arithmetic2.NSDef.le204 (by norm_num))] with s fn98 hc hb tendstoAtTop hl f h0 sum
  clear h6
  rw [one_mul] at hc hb
  have h8 : 0 < s.J := by linarith
  have lamInvPow : s.lamInvPow c = (s.lam ^ c)⁻¹ := inv_pow _ _
  refine (AlmostAll.almostAll_eq_gt_one f h0 (inv_pos.2 h8) sum ?_).mono le_rfl fun p hp => ?_
  · calc 2 * s.J ^ 6 ≤ s.J * s.J ^ 6 := by gcongr
      _ = s.J⁻¹ * s.J⁻¹ * s.J ^ 9 := by field
      _ ≤ s.lamInvPow c * s.J⁻¹ * ModP.fn98 C₀ s.J := by rw [lamInvPow]; gcongr
  · calc s.lam ^ b * f p.1 ≤ s.lam ^ b * (s.lam ^ (b + 2 * c))⁻¹ := by
          gcongr
          exact hp.trans (by gcongr)
      _ = s.lamInvPow c ^ 2 := by rw [lamInvPow]; field
variable (hA : Struct65 d C) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include hA
private theorem _root_.Arithmetic2.NSDef.isRat_pow_lam_pow_of_abs_varPath (c : ℕ)
    [Arithmetic2.NSDef.Pred12 (C : ℝ)] (h6 : 4 * c + 5 ≤ Arithmetic2.NSDef.Def2.be) : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ x : VarPath CoordIdx, x.IsTame → nrm (A.F x) ^ 2 ≤ (Arithmetic2.NSDef.fn284 s) ^ 2 →
    ∃ w, IsRat d w ((Arithmetic2.NSDef.fn284 s) ^ 2) (s.lam ^ 1) ∧ dist w (A.F x) ≤ s.lamInvPow c := by
  filter_upwards [Arithmetic2.NSDef.dist_aux_le_lamInv_of_abs_valLattice (c + 1) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.zero_lt_lamInv_add_one_and_mul 2 c (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.le254 121 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.mul_pow_le_lam 1 2 (Arithmetic2.NSDef.le204 (by norm_num)) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.mul_pow_le_lam (2 * C) 1 (Arithmetic2.NSDef.mul_le19 C) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.le_lam 1 (Arithmetic2.NSDef.le204 (by norm_num))]
    with s clip ⟨δ₀, δ₁, δ₂⟩ ht hl hC hl₁ x hx norm
  clear h6
  have hn : nrm (A.F x) ≤ (Arithmetic2.NSDef.fn284 s) := (pow_le_pow_iff_left₀ (zero_le_nrm _) (by linarith) two_ne_zero).1 norm
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = (Arithmetic2.NSDef.fn284 s) ^ 2 - 1 := ⟨⟨_, by nlinarith⟩, rfl⟩
  have field35 : 10 * √(Arithmetic2.NSDef.fn284 s) * nrm (A.F x) ≤ a := by
    have root : 11 ≤ √(Arithmetic2.NSDef.fn284 s) := Real.le_sqrt_of_sq_le (by linarith)
    have sq : √(Arithmetic2.NSDef.fn284 s) * √(Arithmetic2.NSDef.fn284 s) = (Arithmetic2.NSDef.fn284 s) := Real.mul_self_sqrt (by linarith)
    calc 10 * √(Arithmetic2.NSDef.fn284 s) * nrm (A.F x) ≤ 10 * √(Arithmetic2.NSDef.fn284 s) * (Arithmetic2.NSDef.fn284 s) := by gcongr
      _ ≤ ((Arithmetic2.NSDef.fn284 s) - 1) * (Arithmetic2.NSDef.fn284 s) := by gcongr; nlinarith
      _ ≤ a := by nlinarith
  have tail := clip (A.F x) a (pred54 hx) (by linarith [le_self_pow₀ hl₁ (c.add_one_ne_zero)]) field35
  obtain ⟨fin, height⟩ := hA.field39 x _ 0 δ₀ a hx
  have imp2 : dist (((A.F x).aux26 _ 0 δ₀).aux11 a) (A.F x) ≤ s.lamInvPow c := by
    have subLe := (RFiltration.lipschitzWith_one_aux a).dist_le_mul (A.F x) ((A.F x).aux26 _ 0 δ₀)
    have round := RFiltration.dist_aux_le_mul_sqrt_totalOf (θ := 0) δ₀ (A.F x)
    rw [totalOf_sub_unit_eq2 A, Real.sqrt_one, mul_one] at round
    rw [NNReal.coe_one, one_mul] at subLe
    rw [dist_comm] at tail
    linarith [dist_triangle_left (((A.F x).aux26 _ 0 δ₀).aux11 a) (A.F x) ((A.F x).aux11 a)]
  obtain ⟨average2, mean⟩ := dist_average_le_dist_average (totalOf_sub_unit_eq2 A) (((A.F x).aux26 _ 0 δ₀).aux11 a) (A.toFieldSystem.average_eq_zero_eq hx).1
  refine ⟨_, (IsRat.average2 hA fin (stepSub_aux a _)).mono (by linarith) (height.trans ?_), average2.trans imp2⟩
  have := mul_le_mul_of_nonneg_left (show nrm (A.F x) + s.lamInvPow (c + 1) ≤ 2 * (Arithmetic2.NSDef.fn284 s) by linarith) hA.nonneg
  rw [pow_one] at hC ⊢
  linarith
theorem _root_.Arithmetic2.NSDef.abs8 (c : ℕ)
    [Arithmetic2.NSDef.Pred12 (C : ℝ)] (h6 : 4 * c + 5 ≤ Arithmetic2.NSDef.Def2.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ {Γ : Type} (Z : Omega → Γ), Loc Z → H Z ≤ (Arithmetic2.NSDef.fn284 s) ^ 2 →
    ∃ w, IsRat d w ((Arithmetic2.NSDef.fn284 s) ^ 2) (s.lam ^ C') ∧ dist w (ofRV A.toFieldSystem Z) ≤ s.lamInvPow c) :=
  ⟨1, rfl, (Arithmetic2.NSDef.isRat_pow_lam_pow_of_abs_varPath hA c (Arithmetic2.NSDef.fn261 (by intro _ _; omega))).mono fun _ h _ _ eqGt5 hH => h _ (ker_isTame eqGt5) ((nrm_ofRV_pow_eq eqGt5).trans_le hH)⟩
theorem _root_.Arithmetic2.NSDef.abs7 (c : ℕ)
    [Arithmetic2.NSDef.Pred12 (C : ℝ)] (h6 : 4 * c + 5 ≤ Arithmetic2.NSDef.Def2.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ I : Finset CoordIdx, H (coordsOn I) ≤ (Arithmetic2.NSDef.fn284 s) ^ 2 →
    ∃ w, IsRat d w ((Arithmetic2.NSDef.fn284 s) ^ 2) (s.lam ^ C') ∧ dist w (leSubTopDef A.toFieldSystem I) ≤ s.lamInvPow c) :=
  ⟨1, rfl, (Arithmetic2.NSDef.isRat_pow_lam_pow_of_abs_varPath hA c (Arithmetic2.NSDef.fn261 (by intro _ _; omega))).mono fun _ h I hH => h _ (leSub_top_isTame I) ((pred_leSub_and_nrm I).2.trans_le hH)⟩
include h₀
private theorem _root_.Arithmetic2.NSDef.dist_le_mul_lamInv_of_abs_isRat (c : ℕ)
    [Arithmetic2.NSDef.Pred12 (C : ℝ)] (h6 : 3 * c + 4 ≤ Arithmetic2.NSDef.Def2.be) : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.lamInvPow (c + 1) ∧ dist z' z ≤ 2 * s.lamInvPow (c + 1) ∧ A.RangeStepFinite (y' ⊞₂ z') ∧
      StepSubEq (y' ⊞₂ z') (R + R' + 4 * s.lamInvPow (c + 1)) ∧ d.D (y' ⊞₂ z') ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      AlmostAll (s.lamInvPow (c + 1)) fun p : PrimeWindow C₀ s.J =>
        dist (A.pushforwardEqRes p.1 (y' ⊞₂ z')) (A.pushforwardEqRes p.1 y' ⊞₂ A.pushforwardEqRes p.1 z') ≤ s.lamInvPow (c + 1) ∧
        dist y' z' ≤ dist (A.pushforwardEqRes p.1 y') (A.pushforwardEqRes p.1 z') + s.lamInvPow (c + 1) := by
  filter_upwards [Arithmetic2.NSDef.almostAll_lamInv_primeWindow_eq_of_abs_primes h₀ (c + 1) (c + 1) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.zero_lt_lamInv_add_one_and_mul 2 c (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.le_lam 16 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.le_lam (8 * C) (Arithmetic2.NSDef.mul_le18 C),
    Arithmetic2.NSDef.mul_lam_pow_le 1 (3 * c + 2) (Arithmetic2.NSDef.le204 (by norm_num)) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.le269 3 (Arithmetic2.NSDef.le204 (by norm_num))] with s setsEqAbs ⟨δ₀, δ₁, δ₂⟩ hl hC x3 tendstoAtTop y z R R' B B' hy hz hR hR' hB hB'
  clear h6
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  obtain ⟨y', z', f, ny, nz, fin, range, height, f₀, sum, loc⟩ :=
    dist_le_mul_and_dist_le_mul (S := 2 * s.lam ^ c) hA hy hz δ₀ (by linarith) (by linarith)
  have mul_mul_add : C * (2 * s.lam ^ c) * (2 * (2 * s.lam ^ c) / s.lamInvPow (c + 1)) ≤ s.lam ^ (3 * c + 2) :=
    calc _ = 8 * C * s.lam ^ (3 * c + 1) := by rw [Sc.lamInvPow, inv_pow, div_inv_eq_mul]; ring
      _ ≤ s.lam * s.lam ^ (3 * c + 1) := by gcongr
      _ = _ := by ring
  have total : B + B' + s.lam ^ (3 * c + 2) ≤ s.J ^ 6 :=
    calc B + B' + s.lam ^ (3 * c + 2) ≤ 3 * s.J ^ 3 := by linarith [le_self_pow₀ (by linarith : 1 ≤ s.J) three_ne_zero]
      _ ≤ s.J ^ 3 * s.J ^ 3 := by gcongr; exact tendstoAtTop.trans (le_self_pow₀ (by linarith) three_ne_zero)
      _ = s.J ^ 6 := by ring
  refine ⟨y', z', ny, nz, fin, range, by linarith,
    (setsEqAbs f f₀ fun T => by linarith [sum T]).mono le_rfl fun p hp => ?_⟩
  have small : 8 * (2 * s.lam ^ c) * f p.1 ≤ s.lamInvPow (c + 1) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by rw [pow_succ]; nlinarith) (f₀ _)) hp
  obtain ⟨sum, prod⟩ := loc p.1
  have := mul_nonneg (dist_nonneg (x := A.pushforwardEqRes p.1 y') (y := A.pushforwardEqRes p.1 z')) δ₀.le
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg δ₀.le two_ne_zero).1 (sum.trans small),
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (by nlinarith)⟩
theorem _root_.Arithmetic2.NSDef.isRat_add_add_abs (c : ℕ)
    [Arithmetic2.NSDef.Pred12 (C : ℝ)] (h6 : 3 * c + 4 ≤ Arithmetic2.NSDef.Def2.be) : ∃ C' : ℕ, C' = 3 * c + 2 ∧ (∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 →
    ∃ w, IsRat d w (R + R' + 1) (B + B' + s.lam ^ C') ∧ dist w (y ⊞₂ z) ≤ s.lamInvPow c ∧
      AlmostAll (s.lamInvPow c) fun p : PrimeWindow C₀ s.J => dist (A.pushforwardEqRes p.1 w) (A.pushforwardEqRes p.1 y ⊞₂ A.pushforwardEqRes p.1 z) ≤ s.lamInvPow c) := by
  refine ⟨3 * c + 2, by omega, ?_⟩
  filter_upwards [Arithmetic2.NSDef.dist_le_mul_lamInv_of_abs_isRat hA h₀ c (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.zero_lt_lamInv_add_one_and_mul 9 c (Arithmetic2.NSDef.le204 (by norm_num))] with s pair ⟨δ₀, δ₁, δ₂⟩ y z R R' B B' hy hz hR hR' hB hB'
  clear h6
  obtain ⟨y', z', ny, nz, fin, range, height, setsEqAbs⟩ := pair y z R R' B B' hy hz hR hR' hB hB'
  have imp2 := dist_dist2 y' z' y z
  obtain ⟨average2, mean⟩ := dist_average_le_dist_average (totalOf_sub_unit_eq2 A) (y' ⊞₂ z') (x := y ⊞₂ z)
    (by rw [RFiltration.average_eq_average_add_average, hy.mean, hz.mean, add_zero])
  refine ⟨_, (IsRat.average2 hA fin range).mono (by linarith) height, by linarith,
    setsEqAbs.mono (by linarith) fun p hp => ?_⟩
  have shift := pushforwardEq p.1 (y' ⊞₂ z').average2 (y' ⊞₂ z')
  rw [RFiltration.average2, RFiltration.dist_aux_eq_abs (totalOf_sub_unit_eq2 A), abs_neg, ← RFiltration.average2] at shift
  linarith [hp.1, pushforwardEq p.1 y' y, pushforwardEq p.1 z' z,
    dist_dist2 (A.pushforwardEqRes p.1 y') (A.pushforwardEqRes p.1 z') (A.pushforwardEqRes p.1 y) (A.pushforwardEqRes p.1 z),
    dist_triangle4 (A.pushforwardEqRes p.1 (y' ⊞₂ z').average2) (A.pushforwardEqRes p.1 (y' ⊞₂ z')) (A.pushforwardEqRes p.1 y' ⊞₂ A.pushforwardEqRes p.1 z')
      (A.pushforwardEqRes p.1 y ⊞₂ A.pushforwardEqRes p.1 z)]
private theorem _root_.Arithmetic2.NSDef.mul_add_abs (c : ℕ)
    [Arithmetic2.NSDef.Pred12 (C : ℝ)] (h6 : 6 * c + 7 ≤ Arithmetic2.NSDef.Def2.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (N * (R + 1)) (N * (B + s.lam ^ C')) ∧ dist w (aux14 u N) ≤ N * s.lamInvPow (2 * c + 1) ∧
      AlmostAll (N * s.lamInvPow (2 * c + 1)) fun p : PrimeWindow C₀ s.J =>
        dist (A.pushforwardEqRes p.1 w) (aux14 (fun i => A.pushforwardEqRes p.1 (u i)) N) ≤ N * s.lamInvPow (2 * c + 1)) := by
  obtain ⟨C', x2, box⟩ := Arithmetic2.NSDef.isRat_add_add_abs hA h₀ (2 * c + 1) (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [box,
    Arithmetic2.NSDef.le_lam 2 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.mul_lam_pow_le 3 c (Arithmetic2.NSDef.le204 (by norm_num)) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.mul_lam_pow_le 1 C' (Arithmetic2.NSDef.le204 (by norm_num)) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.le269 2 (Arithmetic2.NSDef.le204 (by norm_num))] with s box hl hc hC tendstoAtTop u N R B hu hN hR hB
  clear h6 x2
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have range : s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ (2 * c + 1) :=
    calc s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ c * (s.lam ^ c * s.lam) := by gcongr; nlinarith
      _ = _ := by ring
  have height : s.lam ^ c * (3 * s.J ^ 2) ≤ s.J ^ 3 :=
    calc s.lam ^ c * (3 * s.J ^ 2) = 3 * s.lam ^ c * s.J ^ 2 := by ring
      _ ≤ s.J * s.J ^ 2 := by gcongr
      _ = _ := by ring
  induction N with
  | zero =>
    refine ⟨0, by simpa using IsRat.trivObj hA, by simp [aux14], .aux255 (by simp) fun p => ?_⟩
    simpa [aux14] using nrm_eq_zero_iff.1 ((pushforwardEq_average_eq_average (A := A) p.1 0).2.trans nrm_zero_eq_zero)
  | succ N ih =>
    have hN' : (N : ℝ) ≤ s.lam ^ c := le_trans (by simp) hN
    obtain ⟨w, rat, imp2, setsEqAbs⟩ := ih (fun i hi => hu i (hi.trans N.lt_succ_self)) hN'
    have hw : N * (R + 1) ≤ s.lam ^ (2 * c + 1) :=
      calc N * (R + 1) ≤ N * (s.lam ^ c + 1) := by gcongr
        _ ≤ _ := le_trans (by gcongr) range
    have hw' : N * (B + s.lam ^ C') ≤ s.J ^ 3 :=
      calc N * (B + s.lam ^ C') ≤ N * (3 * s.J ^ 2) := by gcongr; nlinarith
        _ ≤ _ := le_trans (by gcongr) height
    obtain ⟨w', x3, distFrobIterInv, x4⟩ := box w (u N) _ _ _ _ rat (hu N N.lt_succ_self) hw (by nlinarith) hw'
      (by nlinarith)
    simp only [aux14, Nat.cast_succ]
    refine ⟨w', x3.mono (by linarith) (by linarith), ?_, (setsEqAbs.eq_gt_and x4).mono (by linarith) fun p hp => ?_⟩
    · have := dist_dist2 w (u N) (aux14 u N) (u N)
      rw [dist_self] at this
      linarith [dist_triangle w' (w ⊞₂ u N) (aux14 u N ⊞₂ u N)]
    · have := dist_dist2 (A.pushforwardEqRes p.1 w) (A.pushforwardEqRes p.1 (u N)) (aux14 (fun i => A.pushforwardEqRes p.1 (u i)) N) (A.pushforwardEqRes p.1 (u N))
      rw [dist_self] at this
      linarith [hp.1, hp.2, dist_triangle (A.pushforwardEqRes p.1 w') (A.pushforwardEqRes p.1 w ⊞₂ A.pushforwardEqRes p.1 (u N))
        (aux14 (fun i => A.pushforwardEqRes p.1 (u i)) N ⊞₂ A.pushforwardEqRes p.1 (u N))]
theorem _root_.Arithmetic2.NSDef.add_add_abs2 (c : ℕ)
    [Arithmetic2.NSDef.Pred12 (C : ℝ)] (h6 : 6 * c + 7 ≤ Arithmetic2.NSDef.Def2.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (geZeroInv u N) ≤ s.lamInvPow c ∧
      AlmostAll (s.lamInvPow c) fun p : PrimeWindow C₀ s.J => dist (A.pushforwardEqRes p.1 w) (geZeroInv (fun i => A.pushforwardEqRes p.1 (u i)) N) ≤ s.lamInvPow c) := by
  obtain ⟨C', x2, x3⟩ := Arithmetic2.NSDef.mul_add_abs hA h₀ c (Arithmetic2.NSDef.fn261 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [x3,
    Arithmetic2.NSDef.mul_lam_pow_mul_lamInv_add_one 1 c c (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.zero_lt_invPow_and_antitone_invPow_and] with s x3 small ⟨_, _, pos, anti⟩ u N R B N₀ hu hN hR hB
  clear h6 x2
  obtain ⟨w, rat, imp2, setsEqAbs⟩ := x3 u N R B hu hN hR hB
  have cancel : ∀ r : ℝ, (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * r) = r := fun r => by
    rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 N₀.ne')]
  have mean : ∀ r : ℝ, r ≤ N * s.lamInvPow (2 * c + 1) → (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * r ≤ s.lamInvPow c := fun r hr =>
    (mul_le_mul_of_nonneg_left hr (NNReal.coe_nonneg _)).trans ((cancel _).trans_le (anti (by omega)))
  refine ⟨(N : ℝ≥0)⁻¹ • w, by simpa only [cancel] using rat.smul hA (N : ℝ≥0)⁻¹,
    (MetricCone.dist_smul_eq_mul_dist _ _ _).trans_le (mean _ imp2), setsEqAbs.mono ?_ fun p hp => ?_⟩
  · rw [one_mul, ← two_mul] at small
    exact (mul_le_mul_of_nonneg_right hN (pos _).le).trans small
  · rw [GlobalSystem.pushforwardEq_smul_eq_smul]
    exact (MetricCone.dist_smul_eq_mul_dist _ _ _).trans_le (mean _ hp)
theorem _root_.Arithmetic2.NSDef.dist_pushforwardEq_one_oneNamespace_of_abs (c : ℕ)
    [Arithmetic2.NSDef.Pred12 (C : ℝ)] (h6 : 3 * c + 2 ≤ Arithmetic2.NSDef.Def2.be) : ∀ᶠ s : Sc in Arithmetic2.NSDef.abs5, ∀ {k : ℕ} (E : GlobalSystem.Data2FinImpMatrixFin A k), (E.eq_add : ℝ) ≤ s.lam ^ c →
    Real.log (2 * E.H * E.eq_add) ≤ s.lam ^ c → ∑ v, d.D (E.z v) ≤ s.J ^ 4 →
    AlmostAll (s.lamInvPow c) fun p : PrimeWindow C₀ s.J => ∀ E' : ProjLine.Data2 (A.res p.1).M k, E.EqCastMatAnd p.1 E' →
      ∀ x : ℤ × ℤ, E'.Pred49 (x.1, x.2) →
      dist (A.pushforwardEqRes p.1 (E.eq20 (oneNamespaceGlobalSystem x))) (E'.eq20 (x.1, x.2)) ≤ s.lamInvPow c := by
  filter_upwards [Arithmetic2.NSDef.almostAll_lamInv_primeWindow_eq_of_abs_primes h₀ (c + 1) c (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.le_lam 4 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.mul_lam_pow_le 4 c (Arithmetic2.NSDef.le204 (by norm_num)) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.mul_lam_pow_le C (3 * c) (Arithmetic2.NSDef.le247 C) (Arithmetic2.NSDef.fn261 (by intro _ _; omega)),
    Arithmetic2.NSDef.le269 1 (Arithmetic2.NSDef.le204 (by norm_num)),
    Arithmetic2.NSDef.zero_lt_invPow_and_antitone_invPow_and]
    with s setsEqAbs hl hc hC tendstoAtTop ⟨_, _, pos, _⟩ k E hR x3 hD
  clear h6
  obtain ⟨fn198, x4, sum, loc⟩ := hA.goodReduction E
  have C₀' := hA.nonneg
  have mul_mul_add : C * E.eq_add ^ 2 * Real.log (2 * E.H * E.eq_add) ≤ s.J ^ 4 :=
    calc C * E.eq_add ^ 2 * Real.log (2 * E.H * E.eq_add) ≤ C * E.eq_add ^ 2 * s.lam ^ c := by gcongr
      _ ≤ C * (s.lam ^ c) ^ 2 * s.lam ^ c := by gcongr
      _ = C * s.lam ^ (3 * c) := by ring
      _ ≤ s.J ^ 4 := hC.trans (le_self_pow₀ tendstoAtTop four_ne_zero)
  refine (setsEqAbs fn198 x4 fun T => (sum T).trans ?_).mono le_rfl fun p hp E' red x off => ?_
  · calc 2 * E.eq_add * (∑ v, d.D (E.z v) + C * E.eq_add ^ 2 * Real.log (2 * E.H * E.eq_add))
        ≤ 2 * E.eq_add * (2 * s.J ^ 4) := by gcongr; linarith
      _ = 4 * E.eq_add * s.J ^ 4 := by ring
      _ ≤ s.J * s.J ^ 4 := by gcongr; linarith
      _ = s.J ^ 5 := by ring
      _ ≤ s.J ^ 6 := pow_le_pow_right₀ tendstoAtTop (by norm_num)
  · refine (pow_le_pow_iff_left₀ dist_nonneg (pos c).le two_ne_zero).1 (((loc p.1 E' red).2 x off).trans ?_)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (x4 _)) hp
    rw [pow_succ, mul_comm]
    gcongr
end CoreLib.ModP
