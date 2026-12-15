import Arithmetic.E.NSIsUniformP.MulPowMulToNNRealDef
import Arithmetic.CoreLib.ModP.DistLeMul
import Arithmetic.CoreLib.ModP.IsUniformCoordOf2
import Arithmetic.CoreLib.ModP.PrOfEqGtPermute
import Arithmetic.CoreLib.GlobalSystem.PushforwardEqSmulEqSmul

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP MetricCone
open Arithmetic2.NSDef (Def2 fn284 invPow invPowDefDef fn75)

section Order
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

private theorem isUniform_mul_eq_gt {δ : ℝ} {x y : (Omega → Γ) → W.M.F} (h : IsUniformPairedImp δ x y) (c : ℝ≥0) :
    IsUniformPairedImp (c * δ) (fun E => c • x E) fun E => c • y E := fun E E' hE => by
  rw [← smul_eq_smul, ← smul_eq_smul, MetricCone.dist_smul_eq_mul_dist]
  exact mul_le_mul_of_nonneg_left (h E E' hE) c.2

private theorem isUniform12 {δ δ' : ℝ} {x y : (Omega → Γ) → W.M.F} (h : IsUniformPairedImp δ x y) (hδ : δ ≤ δ') : IsUniformPairedImp δ' x y :=
  fun E E' hE => (h E E' hE).trans hδ

omit [AddCommGroup Γ] in
private theorem eqvIs_eq_gt_smul {x : (Omega → Γ) → W.M.F} (hx : EqvIsUniformImp x) (c : ℝ≥0) : EqvIsUniformImp fun E => c • x E :=
  ⟨NSIsValid.eqv_smul hx.eqv c, fun E hE => (hx.inPolar E hE).smul c⟩

variable [NeZero p] [W.IsDense]

private theorem isUniform_mul2 (hT : FactPrimeNeZero4) {b : ℝ} {x y z : (Omega → Γ) → W.M.F} (hx : Eqv x) (hy : EqvIsUniformImp y)
    (hz : Eqv z) (h : Le x y) (h' : IsUniformPairedImp b y z) : IsUniformPairedImp (2 * b) x z :=
  isUniform_of_isUniform_iff.2 fun E' x2 => by
    simpa using hT hx hy (hz.dependsOnRV x2) (le_iff_le3.1 h) (isUniform_of_isUniform_iff.1 h' E' x2)

private theorem isUniform_mul (hT : FactPrimeNeZero4) {b : ℝ} {x y z : (Omega → Γ) → W.M.F} (hx : Eqv x) (hy : EqvIsUniformImp y)
    (hz : Eqv z) (h : IsUniformPairedImp b x y) (h' : Le y z) : IsUniformPairedImp (2 * b) x z :=
  isUniform_of_isUniform_iff.2 fun E' x2 => by
    simpa using hT hx hy (hz.dependsOnRV x2) h (isUniform_of_isUniform_iff.1 (le_iff_le3.1 h') E' x2)

omit [NeZero p] in
private theorem nrm_le_mul_sqrt {x : (Omega → Γ) → W.M.F} {R : ℝ≥0} (hR : 0 < R) (hx : EqvIsUniformImp x)
    (h : Le x fun E => R • ofRV W E) {E : Omega → Γ} (hE : IsUniform E) :
    nrm (x E) ≤ R * √(Real.log (Fintype.card Γ)) := by
  have h' : Le (fun E => R⁻¹ • x E) (ofRV W) := by
    simpa [smul_smul, inv_mul_cancel₀ hR.ne'] using h.smul R⁻¹
  have key := NSIsValid.nrm_le_sqrt_log (eqvIs_eq_gt_smul hx R⁻¹) h' hE
  rw [nrm_smul_eq_mul_nrm] at key
  have hR' : (0 : ℝ) < R := hR
  calc nrm (x E) = R * (((R⁻¹ : ℝ≥0) : ℝ) * nrm (x E)) := by push_cast; field_simp
    _ ≤ _ := by gcongr
end Order

section ZeroZero2
variable [Def2] {n a : ℕ} {s : Sc}

private theorem le_and (h : Pred6 n a s) :
    (10 : ℝ) ^ 6 ≤ fn284 s ∧ (2 : ℝ) ^ n ≤ s.J ∧ fn284 s ^ 2 ≤ s.lam ∧ 1 ≤ s.lam ∧ s.lam ^ 530 ≤ s.J ∧
      fn284 s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam := by
  obtain ⟨hT, x3, hbe, -⟩ := h.ok
  have ht : (10 : ℝ) ^ 6 ≤ fn284 s := (Arithmetic2.NSDef.le204 le_rfl).trans hT
  have h6 : 1 ≤ fn284 s := le_trans (by norm_num) ht
  have hE : fn284 s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
    (pow_le_pow_right₀ h6 h.exponent).trans x3
  have h8 : 1 ≤ s.lam := (one_le_pow₀ h6).trans hE
  have h9 : s.lam ^ 530 ≤ s.J := (pow_le_pow_right₀ h8 Def2.le5).trans hbe
  have hl : s.lam ≤ s.lam ^ 530 := le_self_pow₀ h8 (by norm_num)
  refine ⟨ht, ?_, (pow_le_pow_right₀ h6 (by nlinarith)).trans hE, h8, h9, hE⟩
  calc (2 : ℝ) ^ n ≤ fn284 s ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    _ ≤ fn284 s ^ ((12 * a + 12) * (n + 1) + 9) := pow_le_pow_right₀ h6 (by nlinarith)
    _ ≤ s.J := hE.trans (hl.trans h9)

private theorem pred_toInt2 (h : Pred6 n a s) {q : ℕ} [NeZero q] {X : Omega → ZMod q} (hX : IsUniform X)
    (hq : s.fn65 n 10 1 ≤ q) : Pred4 s n 10 (toInt X) := by
  obtain ⟨-, x3, -, h8, h9, -⟩ := le_and h
  have tendstoAtTop : 1 ≤ s.J := h8.trans ((le_self_pow₀ h8 (by norm_num)).trans h9)
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  have : NeZero ((p.1 : ℕ) ^ n) := ⟨(pow_pos p.1.2.pos n).ne'⟩
  have hbase : s.J ^ (10 * n + 60) ≤ (q : ℝ) := by
    have h1 : (s.fn65 n 10 1 : ℝ) ≤ q := by exact_mod_cast hq
    refine le_trans ?_ h1
    simp only [Sc.fn65, Sc.eqEq16, pow_one]
    push_cast
    have := Nat.le_ceil (s.J ^ ((n + 4) * 10 + 20))
    rw [show (n + 4) * 10 + 20 = 10 * n + 60 by ring] at this ⊢
    linarith
  have hp : ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2.2
  have hpn : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 5 ≤ q := by
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n * s.J ^ 5 ≤ (2 * s.J ^ 10) ^ n * s.J ^ 5 := by gcongr
      _ = 2 ^ n * s.J ^ (10 * n + 5) := by ring
      _ ≤ s.J * s.J ^ (10 * n + 5) := by gcongr
      _ = s.J ^ (10 * n + 6) := by ring
      _ ≤ s.J ^ (10 * n + 60) := pow_le_pow_right₀ tendstoAtTop (by omega)
      _ ≤ q := hbase
  have hm : (p.1 : ℕ) ^ n ≤ q := by
    have : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ q :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ tendstoAtTop)).trans hpn
    exact_mod_cast this
  obtain ⟨E, hE, -, hτ⟩ := NSAbsPrOf.aux180 hm hX (NSAbsPrOf.indep_eq_gt2 hX.1)
  refine ⟨E, hE, ?_⟩
  have hrs : zModDefOmega ((p.1 : ℕ) ^ n) (toInt X) = fun ω => ((X ω).val : ZMod ((p.1 : ℕ) ^ n)) :=
    funext fun ω => by simp [zModDefOmega, toInt]
  rw [hrs]
  refine hτ.trans ?_
  have h16 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have h17 : (0 : ℝ) < s.J ^ 5 := by positivity
  rw [div_le_iff₀ h16, inv_pow]
  have key : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ q / s.J ^ 5 := by rw [le_div_iff₀ h17]; exact hpn
  have : q / s.J ^ 5 ≤ 2 * (s.J ^ 5)⁻¹ * q := by
    rw [div_eq_inv_mul]
    nlinarith [inv_pos.2 h17]
  linarith
end ZeroZero2

section LeSumAdd

private theorem sqrt_le3 {x c : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 2) : √x ≤ c :=
  (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hc).le

private theorem mul_le_mul_and {P Θ ε ρ t l J σ e d : ℝ} (ht : 10 ^ 6 ≤ t) (hρ : 1 ≤ ρ) (hΘ : 202 * ρ ≤ Θ)
    (hε : 0 < ε) (h10 : t ^ 6 ≤ ε ^ 3 * l) (h11 : 0 ≤ σ) (hσ1 : σ ≤ 1) (h14 : σ ^ 2 = t * ε) (hP : 1 ≤ P)
    (hl : 40 * ρ * P * t ^ 2 ≤ l) (tendstoAtTop : l ^ 530 ≤ J) (he : e = P * ε * l) (hd : d = P * σ * l) :
    30 ≤ e ∧ 3 * (6 * P * l * t ^ 2) ≤ l ^ 2 ∧ 3 * (3 * P * l ^ 255) ≤ J ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) ≤ l ^ 2 ∧
    ρ * (6 * (3 * P * l ^ 255) + 2 * l ^ 255) ≤ J ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * (P * Θ) * l * t ^ 2 ∧
    ρ * (6 * (3 * P * l ^ 255) + 2 * l ^ 255) + l ^ 138 ≤ 3 * (P * Θ) * l ^ 255 ∧
    9 * P * ε + 9 * P * ε + (2 * (9 * P * ε) + l⁻¹ ^ 1) + (2 * (9 * P * ε) + l⁻¹ ^ 1 + 3 * l⁻¹ ^ 1) ≤
      9 * (P * Θ) * ε ∧
    2 * (9 * P * ε) + l⁻¹ ^ 1 + 2 * l⁻¹ ^ 1 ≤ 9 * (P * Θ) * ε ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)))) + 2 * ρ * (12 * e) + 1 + 1 ≤ P * Θ * σ * l ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)) + 2 * (12 * e)) + 1 +
      2 * √(6 * ρ * l * t * (ρ * (7 * e) + 2 * ρ * (12 * e) + 5))) ≤ P * Θ * σ * l ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 5 ≤ 2 * (P * Θ * ε * l) ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 4 ≤ P * Θ * ε * l := by
  have h6 : 1 ≤ t := le_trans (by norm_num) ht
  have h16 : 1 ≤ t ^ 2 := one_le_pow₀ h6
  have hP0 : 0 ≤ P := by linarith
  have h17 : 0 ≤ ρ := by linarith
  have h18 : 0 ≤ Θ := by linarith
  have h19 : t * ε ≤ 1 := by rw [← h14]; nlinarith
  have h20 : ε ≤ 1 := by nlinarith
  have h22 : ε ≤ σ := (pow_le_pow_iff_left₀ hε.le h11 two_ne_zero).1 (by rw [h14]; nlinarith)
  have h24 : P * t ^ 2 ≤ ρ * P * t ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hρ (by positivity : 0 ≤ P * t ^ 2)]
  have h25 : ρ * P ≤ ρ * P * t ^ 2 := le_mul_of_one_le_right (by positivity) h16
  have hA : 1 ≤ ρ * P := one_le_mul_of_one_le_of_one_le hρ hP
  have h8 : 1 ≤ l := by linarith
  have h15 : 0 ≤ l := by linarith
  have h26 : ε ^ 3 ≤ ε := by
    have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h27 : t ^ 6 ≤ ε * l := h10.trans (mul_le_mul_of_nonneg_right h26 h15)
  have h28 : 10 ^ 6 ≤ t ^ 6 := le_trans ht (le_self_pow₀ h6 (by norm_num))
  have h29 : ε * l ≤ P * (ε * l) := le_mul_of_one_le_left (by linarith) hP
  subst he hd
  have h30 : 30 ≤ P * ε * l := by linarith
  have hed : P * ε * l ≤ P * σ * l := by gcongr
  have h33 : 30 ≤ P * σ * l := h30.trans hed
  have h34 : l * t * (P * ε * l) ≤ (P * σ * l) ^ 2 := by
    have h35 : P ≤ P ^ 2 := by nlinarith
    have : l * t * (P * ε * l) = P * (σ ^ 2 * l ^ 2) := by rw [h14]; ring
    rw [this]
    linarith [mul_le_mul_of_nonneg_right h35 (by positivity : 0 ≤ σ ^ 2 * l ^ 2)]
  have hlt : 30 * (l * t) ≤ (P * σ * l) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left h30 (by positivity : 0 ≤ l * t)]
  have hs1 : √(20 * l * t * (19 * (P * ε * l))) ≤ 20 * (P * σ * l) :=
    sqrt_le3 (by positivity) (by linarith [sq_nonneg (P * σ * l)])
  have h36 : √(6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5)) ≤
      14 * (ρ * (P * σ * l)) := by
    refine sqrt_le3 (by positivity) ?_
    have e1 : 6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5) =
        186 * (ρ ^ 2 * (l * t * (P * ε * l))) + ρ * (30 * (l * t)) := by ring
    rw [e1]
    have f1 := mul_le_mul_of_nonneg_left h34 (sq_nonneg ρ)
    have f2 := mul_le_mul_of_nonneg_left hlt h17
    have h37 : ρ * (P * σ * l) ^ 2 ≤ ρ ^ 2 * (P * σ * l) ^ 2 := by
      have : ρ ≤ ρ ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    linarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg (P * σ * l))]
  have h38 : P * σ * l ≤ ρ * (P * σ * l) := le_mul_of_one_le_left (by positivity) hρ
  have h39 : ρ * (P * ε * l) ≤ ρ * (P * σ * l) := mul_le_mul_of_nonneg_left hed h17
  have h40 : 30 ≤ ρ * (P * ε * l) := h30.trans (le_mul_of_one_le_left (by positivity) hρ)
  have x3 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * σ * l)
  have x4 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * ε * l)
  have x5 := mul_le_mul_of_nonneg_left hs1 h17
  have hinv : l⁻¹ ^ 1 ≤ P * ε := by
    rw [pow_one, inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hPε : 0 ≤ P * ε := by positivity
  have h41 : P * ε ≤ ρ * (P * ε) := le_mul_of_one_le_left hPε hρ
  have hX := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ * (l * t ^ 2))
  have hY := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ * l ^ 255)
  have h42 : 1 ≤ l * t ^ 2 := one_le_mul_of_one_le_of_one_le h8 h16
  have h43 : 1 ≤ l ^ 255 := one_le_pow₀ h8
  have h44 : l ^ 138 ≤ l ^ 255 := pow_le_pow_right₀ h8 (by norm_num)
  have h45 : l * l ^ 255 ≤ J := by
    calc l * l ^ 255 = l ^ 256 := by ring
      _ ≤ l ^ 530 := pow_le_pow_right₀ h8 (by norm_num)
      _ ≤ J := tendstoAtTop
  have h46 : 0 ≤ ρ * P * t ^ 2 := by positivity
  have h47 : P ≤ P * t ^ 2 := le_mul_of_one_le_right hP0 h16
  have h48 : 18 * P * t ^ 2 ≤ l := by linarith
  have h49 : 20 * (ρ * P) ≤ l := by linarith
  have h50 : 9 * P ≤ l := by linarith
  have x6 := mul_le_mul_of_nonneg_right h48 h15
  have x7 := mul_le_mul_of_nonneg_right hl h15
  have x8 := mul_le_mul_of_nonneg_right h49 (by positivity : 0 ≤ l ^ 255)
  have x9 := mul_le_mul_of_nonneg_right h50 (by positivity : 0 ≤ l ^ 255)
  have x10 := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ l * t ^ 2)
  have x11 := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ l ^ 255)
  have x12 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * (l * t ^ 2))
  have x13 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * l ^ 255)
  have x14 := mul_le_mul_of_nonneg_right hΘ hPε
  refine ⟨h30, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩
end LeSumAdd

private theorem abs_toInt_abs_le3 {q : ℕ} [NeZero q] (X : Omega → ZMod q) (ω : Omega) : |(toInt X ω : ℝ)| ≤ q := by
  simp only [toInt]
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (ZMod.val_lt _).le

theorem defGlobal8 (d4 : DefPredImpPrimeWindowLeSum) (d5 : DefPredImp) (d6 : DefGlobalSystemDegreeFnPredBox)
    (d7 : DefGlobalSystemDegreeFnPredNeZero) (f3 : FactPrimeNeZero18) (f4 : FactPrimeNeZero12) (f5 : FactPrimeNeZero22)
    (f6 : FactPrimeNeZero26) (f7 : FactPrimeNeZero4) (f8 : FactPrimeNeZero11)
    (f9 : FactPrimeNeZero2) (f10 : FactPrimeNeZero3) (f11 : FactPrimeNeZero5) : DefGlobalSystemDegreeFn9 := by
  intro _ A d C n a s _ _ _ 𝒮 T hA hadm k j hkj hjn h1 h0
  obtain ⟨y, x3, x4, hyL⟩ := h1
  obtain ⟨y', x5, x6, x7⟩ := h0
  have h16 := d4 hadm
  obtain ⟨h17, x8, h10, hsq, -, -, x9, x10⟩ := d5 hadm
  obtain ⟨ht, -, x11, h8, h9, x12⟩ := le_and hadm
  have h6 : 1 ≤ fn284 s := le_trans (by norm_num) ht
  have h18 : 0 ≤ fn284 s := by linarith
  have h19 : (1 : ℝ) ≤ mulPowMulToNNRealDef n a s := by exact_mod_cast h17
  have hε : 0 < mulAddMul2 n a s := pow_pos (inv_pos.2 (by linarith)) _
  have h20 : 1 ≤ mul2 a s := by linarith
  have h11 := Real.sqrt_nonneg (fn284 s * mulAddMul2 n a s)
  have hσ1 : √(fn284 s * mulAddMul2 n a s) ≤ 1 := by nlinarith [one_le_pow₀ (n := n + 1) h20]
  have h14 : √(fn284 s * mulAddMul2 n a s) ^ 2 = fn284 s * mulAddMul2 n a s := Real.sq_sqrt (by positivity)
  have h22 : (s.eq24 : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hn : (n : ℝ) ≤ fn284 s := (Arithmetic2.NSDef.le247 (n : ℝ)).trans hadm.ok.1
  have h24 : 40 * (mulPowMulToNNRealDef n a s : ℝ) * mul2 a s ^ k * fn284 s ^ 2 ≤ s.lam := by
    have h25 : (mulPowMulToNNRealDef n a s : ℝ) = 8 * n * fn284 s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
    have hk : mul2 a s ^ k ≤ fn284 s ^ ((2 * a + 2) * n) := by
      rw [mul2, ← pow_mul]
      exact pow_le_pow_right₀ h6 (Nat.mul_le_mul_left _ (by omega))
    have h26 : (320 : ℝ) ≤ fn284 s ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 3)
    rw [h25]
    calc 40 * (8 * n * fn284 s ^ (2 * a)) * mul2 a s ^ k * fn284 s ^ 2
        ≤ 40 * (8 * fn284 s * fn284 s ^ (2 * a)) * fn284 s ^ ((2 * a + 2) * n) * fn284 s ^ 2 := by gcongr
      _ = 320 * fn284 s ^ (2 * a + (2 * a + 2) * n + 3) := by ring
      _ ≤ fn284 s ^ 3 * fn284 s ^ (2 * a + (2 * a + 2) * n + 3) := by gcongr
      _ = fn284 s ^ (2 * a + (2 * a + 2) * n + 6) := by ring
      _ ≤ fn284 s ^ ((12 * a + 12) * (n + 1) + 9) := pow_le_pow_right₀ h6 (by nlinarith)
      _ ≤ s.lam := x12
  obtain ⟨n1, x13, zeroDefGe, x14, x15, h27, h28, h29, h30, h33, h34, x16, x17⟩ :=
    mul_le_mul_and (e := mul2 a s ^ k * mulAddMul2 n a s * s.lam) (d := mul2 a s ^ k * √(fn284 s * mulAddMul2 n a s) * s.lam) ht h19
      x8 hε h10 h11 hσ1 h14 (one_le_pow₀ h20) h24 h9 rfl rfl
  rw [← show s.lamInvPow 1 = s.lam⁻¹ ^ 1 from rfl] at h29 h30
  set θ := mulSubDiv (addDivMulPow n a s) s.eq24 with h35
  have h7 : ∀ p : PrimeWindow 10 s.J, 7 ≤ (p.1 : ℕ) := fun p => (h16 p).1.le2
  choose y₄ x18 using fun p => f3 (W := (𝒮 p).W) θ (h7 p) (x3 p) (x5 p)
  have hθ : (θ : ℝ) ≤ 2 * s.lam := by
    have hη : 0 ≤ addDivMulPow n a s := add_nonneg (by unfold invPow; positivity) (by positivity)
    rw [h35, mulSubDiv, Real.coe_toNNReal', h22]
    exact max_le (by nlinarith) (by linarith)
  have h36 : ∀ {i i' : ℕ}, i ≤ i' → s.fn65 n 10 i ≤ s.fn65 n 10 i' := fun h => by
    have hb : 1 ≤ s.eqEq16 n 10 := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by
      have : (1 : ℝ) ≤ s.J := h8.trans ((le_self_pow₀ h8 (by norm_num)).trans h9)
      positivity)).ne'
    exact Nat.add_le_add_right (Nat.pow_le_pow_right hb h) 2
  have x19 := s.le187 n 10 1
  have x20 := s.le187 n 10 (2 * n + 50 - k)
  have : NeZero (s.fn65 n 10 1) := ⟨by omega⟩
  have : NeZero (s.fn65 n 10 (2 * n + 50 - k)) := ⟨by omega⟩
  obtain ⟨B, -, -⟩ := field_eq_field_and x20 x19 (field84 := 0) (field67 := 1) fun h => Nat.zero_ne_one (congrArg Prod.snd h)
  have hX : IsUniform B.X := PosPath.isUniform_coordOf x20 B.field84
  have hY : IsUniform B.Y := PosPath.isUniform_coordOf x19 B.field67
  have i1 : IsUniform B.permuteVariableFact := hX.permute _
  have h1K : s.fn65 n 10 1 ≤ s.fn65 n 10 (2 * n + 50 - k) := h36 (by omega)
  obtain ⟨u1, x21, x22⟩ := hyL (toInt B.X) (pred_toInt2 hadm hX h1K) (abs_toInt_abs_le3 B.X)
  obtain ⟨u0, x23, x24⟩ := x7 (toInt B.Y) (pred_toInt2 hadm hY le_rfl)
    fun ω => (abs_toInt_abs_le3 B.Y ω).trans (by exact_mod_cast h36 (by omega))
  obtain ⟨u, b, hu, x25, x26⟩ := d6 (𝒮 := 𝒮) (k := 2 * n + 50 - k) (j := j) B (θ := θ) (y := y) (y₄ := y₄)
    (y' := y') hA hadm (by omega) (by omega) hjn hθ x21 x23 x13 zeroDefGe n1 (fun p => ⟨x3 p, x5 p⟩) x18 x22 x24
  have hJ1 : (1 : ℝ) ≤ s.J := h8.trans ((le_self_pow₀ h8 (by norm_num)).trans h9)
  have hj1 : j + 1 ≤ n := hjn
  have hK' : 2 * n + 49 - k + 1 = 2 * n + 50 - k := by omega
  have hpn : ∀ p : PrimeWindow 10 s.J, ((p.1 : ℕ) : ℝ) ^ n ≤ 2 * (s.fn65 n 10 (2 * n + 49 - k) : ℝ) := fun p =>
    (h16 p).2.2.2.trans (by
      have : (s.fn65 n 10 1 : ℝ) ≤ s.fn65 n 10 (2 * n + 49 - k) := by exact_mod_cast h36 (by omega)
      linarith only [this, (by positivity : (0 : ℝ) ≤ s.fn65 n 10 1)])
  have hsize : ∀ p : PrimeWindow 10 s.J, 2 * ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤ 2 * (s.fn65 n 10 (2 * n + 49 - k) : ℝ) ∧
      2 * (s.fn65 n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 5 ≤ (s.fn65 n 10 (2 * n + 50 - k) : ℕ) ∧
      Real.log (s.fn65 n 10 (2 * n + 50 - k) : ℕ) ≤ s.J := fun p => by
    have hp1 : (1 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast (p.1.2.one_lt).le
    refine ⟨?_, ?_, ?_⟩
    · have := (h16 p).2.2.2
      have h2 : ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤ ((p.1 : ℕ) : ℝ) ^ n := pow_le_pow_right₀ hp1 hj1
      have h3 : (s.fn65 n 10 1 : ℝ) ≤ s.fn65 n 10 (2 * n + 49 - k) := by exact_mod_cast h36 (by omega)
      linarith only [this, h2, h3]
    · have := x9 (2 * n + 49 - k)
      rw [hK'] at this
      calc 2 * (s.fn65 n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 5 ≤ 2 * (s.fn65 n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 45 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ1 (by norm_num)) (by positivity)
        _ ≤ _ := this
    · have hle : (s.fn65 n 10 (2 * n + 50 - k) : ℝ) ≤ (size n s 0 : ℕ) := by exact_mod_cast h36 (by omega)
      have hpos : (0 : ℝ) < s.fn65 n 10 (2 * n + 50 - k) := by exact_mod_cast (by omega : 0 < s.fn65 n 10 (2 * n + 50 - k))
      have h15 : 0 ≤ Real.log (size n s 0 : ℕ) := Real.log_nonneg (by
        exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (s.le187 n 10 (3 *       n + 51 - 0)))
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      have h37 : s.lam ≤ s.J := (le_self_pow₀ h8 (by norm_num)).trans h9
      calc Real.log (s.fn65 n 10 (2 * n + 50 - k) : ℕ) ≤ Real.log (size n s 0 : ℕ) := Real.log_le_log hpos hle
        _ ≤ 400 * n * Real.log (size n s 0 : ℕ) := le_mul_of_one_le_left h15 (by linarith only [hn1])
        _ ≤ s.J := by linarith only [x10, x11, h37]
  have h38 : ∀ p, LocIsUniformComp B.permuteVariableFact id (b p) (j + 1) (2 * (s.fn65 n 10 (2 * n + 49 - k) : ℝ)) s.J := fun p =>
    ⟨i1.1, i1, x25 p, hsize p⟩
  have h39 : ∀ p, LocIsUniformComp B.permuteVariableFact id (mulPowMulToNNRealDef n a s • b p) (j + 1) (2 * (s.fn65 n 10 (2 * n + 49 - k) : ℝ)) s.J := fun p =>
    ⟨i1.1, i1, NSIsValid.dependsOnRV_smul2 (x25 p) _, hsize p⟩
  have x27 := fun p (hp : ∀ E : Omega → ZMod ((p.1 : ℕ) ^ n), IsUniform E →
      prOf (fun ω => E ω ≠ zModDefOmega _ (toInt B.permuteVariableFact) ω) ≤ s.J⁻¹ ^ 4 / 2 →
      dist (b p) ((y₄ p).up n E) ≤ 12 * (mul2 a s ^ k * mulAddMul2 n a s * s.lam)) =>
    f8 (mulPowMulToNNRealDef n a s) (h16 p).1 hj1 (h38 p) (x18 p).1 (hpn p) hp
  choose Y x28 using fun p => f9 (W := (𝒮 p).W) s.eq24 (h39 p)
  have h40 : AlmostAll (2 * (9 * mul2 a s ^ k * mulAddMul2 n a s) + s.lamInvPow 1) fun p =>
      dist (A.pushforwardEqRes p.1 (mulPowMulToNNRealDef n a s • u)) ((𝒮 p).fn271 (mulPowMulToNNRealDef n a s • b p)) ≤
        mulPowMulToNNRealDef n a s * (7 * (mul2 a s ^ k * mulAddMul2 n a s * s.lam)) ∧
      Pred38 B.permuteVariableFact id (mulPowMulToNNRealDef n a s • b p) (j + 1) (2 * (s.fn65 n 10 (2 * n + 49 - k) : ℝ)) s.J
        (2 * mulPowMulToNNRealDef n a s * (12 * (mul2 a s ^ k * mulAddMul2 n a s * s.lam))) :=
    x26.mono le_rfl fun p hp => ⟨by
      rw [GlobalSystem.pushforwardEq_smul_eq_smul, Struct63.smul_eq_smul43, MetricCone.dist_smul_eq_mul_dist]
      exact mul_le_mul_of_nonneg_left hp.1 (mulPowMulToNNRealDef n a s).2, (x27 p hp.2.2).1⟩
  obtain ⟨x29, x30⟩ := d7 (𝒮 := 𝒮) (k := 2 * n + 49 - k) (j := j + 1) (Q := s.fn65 n 10 (2 * n + 50 - k))
    (Z := B.permuteVariableFact) (x := id) (v := mulPowMulToNNRealDef n a s • u) (b := fun p => mulPowMulToNNRealDef n a s • b p) (Y := Y) hA hadm (by omega) (by omega)
    hj1 (h36 (by omega)) (hu.smul hA _) x14 x15 h39 x28 h40
  refine ⟨Y, fun p => (x28 p).1, ?_, fun V hV h41 => ?_⟩
  swap
  · rw [show 2 * n + 50 - (k + 1) = 2 * n + 49 - k by omega] at h41
    obtain ⟨w, hw, x31⟩ := x30 V hV h41
    rw [pow_succ (mul2 a s) k]
    exact ⟨w, hw.mono h27 h28, x31.mono h30 x17⟩
  rw [pow_succ (mul2 a s) k, Nat.add_sub_add_right]
  refine (((x4.eq_gt_and x6).eq_gt_and x26).eq_gt_and x29).mono h29 fun p ⟨⟨⟨H1, H0⟩, Hc⟩, Hp⟩ => ⟨?_, ?_, fun E hE => (Hp E hE).trans x16⟩
  ·
    obtain ⟨x32, h42, x33⟩ := f5 (L := T.low p) (h16 p).1 (h16 p).2.2.1 (h16 p).2.1 h17 rfl hjn
    have x34 := (f4 (h7 p) h42 (x3 p) (x5 p) (x18 p) h18 Hc.2.1).1 H1.1 H0.1
    have r := eqvIs_eq_gt_smul h42.eqvIsEqvIsEqvIs.1 s.eq24
    have x35 := isUniform_mul2 f7 r.eqv (eqvIs_eq_gt_smul h42.eqvIsEqvIsEqvIs.2.2 _)
      (NSIsValid.eqv_smul (x18 p).1 _) x33 (isUniform_mul_eq_gt x34 (mulPowMulToNNRealDef n a s))
    have lm := f10 (h16 p).1 hj1 (h39 p) (x28 p) r (h42.le.1.smul s.eq24)
      ((x27 p Hc.2.2).2.1 _ _ r.eqv (h42.le.1.smul s.eq24) x35)
    exact isUniform12 lm (by rw [h22]; exact h33)
  ·
    obtain ⟨x36, h43, x37, x38⟩ := f6 (L := T.high p) (i := j - k) (j := j) (h16 p).1 (h16 p).2.2.1 h17
      (Nat.sub_le j k) hjn
    have h44 := H1.2.1
    rw [show j + 1 - k = j - k + 1 by omega] at h44
    have x39 := (f4 (h7 p) h43 (x3 p) (x5 p) (x18 p) h18 Hc.2.1).2 h44 H0.2.1
    have hR : (0 : ℝ≥0) < upperEndToNNRealDefToNNGe (addDivMulPow n a s) s.eq24 :=
      lt_of_lt_of_le (by rw [← NNReal.coe_pos, h22]; linarith) (h16 p).1.le.2.1
    have hcard : √(Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ (j + 1))))) ≤ fn284 s := by
      refine sqrt_le3 h18 ?_
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have hp0 : 0 ≤ Real.log ((p.1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (p.1.2.one_lt).le)
      have h45 : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj1
      exact (mul_le_mul_of_nonneg_right h45 hp0).trans (h16 p).1.entropy.1
    have h46 : ∀ E : Omega → ZMod ((p.1 : ℕ) ^ (j + 1)), IsUniform E →
        nrm (mulPowMulToNNRealDef n a s • x36 E) ≤ 2 * mulPowMulToNNRealDef n a s * s.eq24 * fn284 s := fun E hE => by
      rw [nrm_smul_eq_mul_nrm, h22]
      have h1 := nrm_le_mul_sqrt hR h43.eqvIsEqvIsEqvIs.2.2 h43.le.2.2 hE
      have h2 : (upperEndToNNRealDefToNNGe (addDivMulPow n a s) s.eq24 : ℝ) ≤ 2 * s.lam := by
        rw [← h22]; exact_mod_cast (h16 p).1.le.2.2
      have h3 : nrm (x36 E) ≤ 2 * s.lam * fn284 s :=
        h1.trans (mul_le_mul h2 hcard (Real.sqrt_nonneg _) (by linarith))
      calc (mulPowMulToNNRealDef n a s : ℝ) * nrm (x36 E) ≤ mulPowMulToNNRealDef n a s * (2 * s.lam * fn284 s) :=
            mul_le_mul_of_nonneg_left h3 (mulPowMulToNNRealDef n a s).2
        _ = _ := by ring
    have x40 := f11 (h16 p).1 hj1 (h39 p) (x28 p) (eqvIs_eq_gt_smul h43.eqvIsEqvIsEqvIs.2.2 _) h17 h46 x37
      ((x27 p Hc.2.2).2.2 x36 _ x39) Hp
    have hz : EqvIsUniformImp (aux33 (T.high p) (j - k) (j + 1)) := by
      rcases Nat.eq_zero_or_pos (j - k) with h | h
      · rw [h]
        exact ((T.high p).good (j + 1)).eqvIsEqvIsEqvIs
      · obtain ⟨i, hi⟩ : ∃ i, j - k = i + 1 := ⟨j - k - 1, by omega⟩
        rw [hi]
        exact (f6 (L := T.high p) (i := i) (j := j) (h16 p).1 (h16 p).2.2.1 h17 (by omega) hjn).choose_spec.1.eqvIsEqvIsEqvIs.1
    have h47 := isUniform_mul f7 (x28 p).1 x37 (NSIsValid.eqv_smul hz.eqv _) x40 x38
    exact isUniform12 h47 (by rw [h22]; exact h34)

end Arithmetic2.E.NSIsUniformP
