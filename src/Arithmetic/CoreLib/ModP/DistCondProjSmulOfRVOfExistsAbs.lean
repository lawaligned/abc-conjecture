module

public import Arithmetic.CoreLib.ModP.DistLeMulAddMulSqrtBinEntropy
import Arithmetic.CoreLib.ModP.DistEqGtSubMulToIntUpperEnd
import Arithmetic.CoreLib.ModP.CondProjSmulEqGtEqGt2
import Arithmetic.CoreLib.ModP.NrmSmulOfRVLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone NSLam

private theorem eq_add_one_add {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by unfold ex; omega
private theorem aux237 (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by unfold ex; omega
private theorem le257 (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
private theorem eqEq_le_add_one (s : Sc) (n C₀ k : ℕ) : s.eqEq16 n C₀ ≤ s.fn65 n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)
private theorem sqrt_lam_pow_div {s : Sc} {n C₀ p : ℕ} (h : Lam s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / s.fn258 (2 * a)) = s.invPowDefDef a * s.lam := by
  have ht : 0 < s.t := by linarith [h.le6]
  have := h.zero_lt_lam
  rw [(h.one_le17 _).2, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by unfold Sc.invPowDefDef; positivity), Sc.invPowDefDef, inv_pow]
  field_simp
  ring

variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem oneOmega_mul_add_one : ∀ᶠ s : Sc in abs5, ∀ (p : PrimeWindow C₀ s.J) (W : ModPSystem p.1) [W.IsDense] (T : TowerConstants2 W n s.lam s.invPow)
    (j : ℕ), j < n → ∀ (δ : ℝ) (yo : (Omega → ZMod (s.fn65 n C₀ (ex n j + 1))) → W.M.F), Struct49 T j δ yo →
    Pred38 T s j δ (s.fn65 n C₀ (ex n j)) yo → OneOmegaImp T j (10 * δ + 1) (2 * s.fn65 n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [lam_one n h₀, pred_toInt_of_abs_neZero n (by omega : 1 ≤ C₀)] with s num fn218 p W _ T j hj δ yo hS hP
  have h := num p
  have hq := h.log_card_zMod_le (le257 n j)
  have omegaImpZModIsUniformImp := fun (Y : Omega → ZMod (s.fn65 n C₀ (ex n j))) hY =>
    (fn218 _ Y (by rw [aux237 n j]; exact eqEq_le_add_one s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, h6, -⟩ := isUniform_and_indep_of_exists_omega (ZMod (s.fn65 n C₀ (ex n j + 1))) (Z := fun _ => ()) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', x2, x5⟩ := isUniform_and_indep_of_exists_omega (ZMod (s.fn65 n C₀ (ex n j + 1))) h6.1
    exact dist_nonneg.trans (hS.up E' E (isUniform_paired3 x2 h6 x5))
  refine ⟨fun X V hX hi hV => (dist_le_mul_add h hj hq hS hP omegaImpZModIsUniformImp ?_ hX hi hV).trans (by linarith),
    fun X E hu => (dist_eq_gt_sub_mul_toInt_upperEnd h hj hq hS hP omegaImpZModIsUniformImp ?_ hu).trans (by linarith)⟩
  · exact h.div_le (by exact_mod_cast NeZero.pos _) (by rw [eq_add_one_add hj]; exact h.ratio _)
  · rw [aux237 n j]
    exact_mod_cast h.pow_div_add_one _
theorem of_exists_abs2 (a' : ℕ) : ∃ r a : ℕ, ∀ᶠ s : Sc in abs5, ∀ (p : PrimeWindow C₀ s.J) (W : ModPSystem p.1) [W.IsDense]
    (T : TowerConstants2 W n s.lam s.invPow) (j : ℕ), j < n → ∀ (yo : (Omega → ZMod (s.fn65 n C₀ (ex n j + 1))) → W.M.F)
    (X : Omega → ZMod (s.fn65 n C₀ (ex n j + 1))) (X' : Omega → ZMod (s.fn65 n C₀ (ex n (j + 1) + 1))),
    Struct49 T j (s.invPowDefDef a * s.lam) yo → OneOmegaImp T j (s.invPowDefDef a * s.lam) (2 * s.fn65 n C₀ (ex n (j + 1) + 1)) yo →
    IsUniform (paired X X') →
    let v := condProj X' (s.fn258 r • yo X ⊞₂ s.eq24 • ofRV W (fn210 X (toInt X')))
    nrm (projAbsRenSmul v) ≤ s.invPowDefDef a * s.lam →
    ∃ yh, EqvEqGt T j (s.invPowDefDef a' * s.lam) yh ∧ ∀ E, IsUniformEqGtAnd s E (toInt X') → dist v (yh E) ≤ s.invPowDefDef a' * s.lam := by
  refine ⟨2 * (a' + 1), 2 * (a' + 1) + (2 * (2 * (a' + 1)) + 1) + 1, ?_⟩
  set r := 2 * (a' + 1) with hr
  filter_upwards [lam_one n h₀, pred_toInt_of_abs_neZero n (by omega : 1 ≤ C₀), one_le_invPow_mul (r + (2 * r + 1) + 1), zero_lt_invPow_and_antitone_invPow_and,
    mul_pow_mul_invPow_add_one_le 10 r (a' + 1), mul_pow_mul_invPow_add_one_le 30 (2 * r + 1) r, mul_pow_mul_invPow_add_one_le 5 0 a']
    with s num fn218 one ⟨pos, anti, _⟩ lin aux22 last p W _ T j hj yo X X' hS hP hu v fn94
  have h := num p
  have hl := h.zero_lt_lam
  have ht : 0 < s.t := by linarith [h.le6]
  obtain ⟨E₀, x5, x6⟩ := (fn218 _ X' (eqEq_le_add_one s n C₀ _) (isUniform_paired_iff_isUniform.1 hu).2.1).2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.one_le17 r
  have e₁ : 10 * (s.fn258 r * (s.invPowDefDef (r + (2 * r + 1) + 1) * s.lam)) ≤ s.invPowDefDef (a' + 1) * s.lam := by
    have := anti (show a' + 1 + r + 1 ≤ r + (2 * r + 1) + 1 by omega)
    calc _ = 10 * s.t ^ r * s.invPowDefDef (r + (2 * r + 1) + 1) * s.lam := by rw [ρ₂]; ring
      _ ≤ 10 * s.t ^ r * s.invPowDefDef (a' + 1 + r + 1) * s.lam := by gcongr
      _ ≤ _ := by gcongr
  have e₂ : √(2 * (3 * s.fn258 r * s.lam * s.t) * (5 * (s.fn258 r * (s.invPowDefDef (r + (2 * r + 1) + 1) * s.lam)))) ≤
      s.invPowDefDef (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (pos _) hl).le, ?_⟩
    calc _ = 30 * s.t ^ (2 * r + 1) * s.invPowDefDef (r + (2 * r + 1) + 1) * s.lam ^ 2 := by rw [ρ₂]; ring
      _ ≤ s.invPowDefDef r * s.lam ^ 2 := by gcongr
      _ = _ := by rw [hr, Sc.invPowDefDef, Sc.invPowDefDef]; ring
  obtain ⟨yh, hM, hd⟩ := aux17 h hj (h.log_card_zMod_le (le257 n j)) (h.pow_div_add_one _) (h.mul_pow_add_one_le_add_one _) ρ₁ one e₁ e₂
    (sqrt_lam_pow_div h (a' + 1)).le hS hP hu x5 x6 fn94
  have fin : 5 * (s.invPowDefDef (a' + 1) * s.lam) ≤ s.invPowDefDef a' * s.lam := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using last) hl.le
  exact ⟨yh, hM.mono fin, fun E hE => (hd E hE).trans fin⟩
theorem dist_condProj_smul_ofRV_of_exists_abs (a' : ℕ) : ∃ r : ℕ, ∀ᶠ s : Sc in abs5, ∀ (p : PrimeWindow C₀ s.J) (W : ModPSystem p.1) [W.IsDense]
    (T : TowerConstants2 W n s.lam s.invPow) (j : ℕ), j < n → ∀ (X' : Omega → ZMod (s.fn65 n C₀ (ex n (j + 1) + 1))) (V : Omega → ℤ),
    IsUniform X' → Indep X' V → Pred4 s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.fn65 n C₀ (ex n (j + 1))) →
    ∃ E₀, IsUniformEqGtAnd s E₀ (toInt X') ∧ ∀ E, IsUniformEqGtAnd s E V →
      dist (condProj V (s.fn258 r • T.q j E₀ ⊞₂ s.eq24 • ofRV W (fn210 X' V))) (s.eq24 • T.G (j + 1) E) ≤ s.invPowDefDef a' * s.lam := by
  refine ⟨2 * (a' + 1), ?_⟩
  filter_upwards [lam_one n h₀, pred_toInt_of_abs_neZero n (by omega : 1 ≤ C₀), one_le_invPow_mul (a' + 1), mul_pow_mul_invPow_add_one_le 4 0 a',
    mul_pow_le_lam 1 (2 * (a' + 1))] with s num fn218 one last hρ p W _ T j hj X' V hX hi hV hm
  have h := num p
  obtain ⟨X₀, x5, x6⟩ := (fn218 _ X' (eqEq_le_add_one s n C₀ _) hX).2 p
  obtain ⟨L₀, x3, x4⟩ := hV.2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.one_le17 (2 * (a' + 1))
  have hP0 : (0 : ℝ) ≤ ((p.1 : ℕ) : ℝ) ^ n := by positivity
  have hle : (p.1 : ℕ) ^ n ≤ s.fn65 n C₀ (ex n (j + 1) + 1) := by
    exact_mod_cast (by linarith [h.mul_pow_add_one_le_add_one (ex n (j + 1)), h.pow_le_pow_add_one] :
      ((p.1 : ℕ) : ℝ) ^ n ≤ s.fn65 n C₀ (ex n (j + 1) + 1))
  have h6 : (s.fn65 n C₀ (ex n (j + 1)) : ℝ) / s.fn65 n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 := by
    refine h.div_le (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.ratio _))
    have : 0 < s.J := by linarith [h.le9]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) (s.fn65 n C₀ (ex n (j + 1)))]
  obtain ⟨E₀, x7, hd⟩ := add_one_of_exists h (T := T) hj (h.leMulAddLogLe _ (le257 n (j + 1))) (h.pow_div_add_one _) hle ρ₁
    (by rw [ρ₂]; linarith) hX hi hm h6 x5 x6 x3 x4
  refine ⟨E₀, x7, fun E hE => (hd E hE).trans ?_⟩
  have := mul_le_mul_of_nonneg_right last h.zero_lt_lam.le
  simp only [pow_zero, mul_one, add_zero] at this
  rw [sqrt_lam_pow_div h]
  linarith
theorem dist_condProj_eq_gt_of_abs_primeWindow (c : ℕ) : ∀ᶠ s : Sc in abs5, ∀ (p : PrimeWindow C₀ s.J) (W : ModPSystem p.1) [W.IsDense]
    (x x' : (Omega → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : Omega → ℤ) (Q : ℤ) (E' : Omega → ZMod ((p.1 : ℕ) ^ n)),
    EqvIsUniformImp x → EqvIsUniformImp x' → Le x (ofRV W) → Le x' (ofRV W) → Loc X → Loc Y → Pred4 s n C₀ (fun ω => X ω + Q * Y ω) →
    IsUniform E' → Indep E' (fun ω => X ω + Q * Y ω) → prOf (fun ω => E' ω ≠ zModDefOmega _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, IsUniform (paired E₁ E₂) ∧ prOf (fun ω => E₁ ω ≠ zModDefOmega _ X ω ∨ E₂ ω ≠ zModDefOmega _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, IsUniformEqGtAnd s E (fun ω => X ω + Q * Y ω) →
        dist (condProj (fun ω => X ω + Q * Y ω) (x (addMul E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.lamInvPow c := by
  filter_upwards [lam_one n h₀, lam_pow_mul_pow_le_lamInv (c + 1), mul_lam_pow_mul_lamInv_add_one 8 0 c, le_lam 1]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ fn218 x2 hi x5
  obtain ⟨L₀, x3, x4⟩ := fn218.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := eqEq7 (num p) hx hx' le x3 x4 x2 hi x5
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (zero_le_pow2 s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith

end CoreLib.ModP
