import Arithmetic.E.NSIsUniformP.EqCastSuccAdd
import Arithmetic.CoreLib.ModP.PrOfEqGtPermute

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.NSIsUniformP
open CoreLib CoreLib.ModP CoreLib.ModP.NSIsValid MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {n j Q : ℕ} [NeZero Q] {J m e : ℝ}
  {X : Omega → ZMod Q} {a : W.M.F} {y : OmegaImpZMod W j}

private theorem div_le_inv_pow (tendstoAtTop : 0 < J) (hQ : m * J ^ 5 ≤ Q) : m / Q ≤ J⁻¹ ^ 5 := by
  have h15 : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  rw [div_le_iff₀ h15, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hQ

private theorem inv_pow_add_inv (tendstoAtTop : 16 ≤ J) : J⁻¹ ^ 5 + J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
  have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) tendstoAtTop
  have : J⁻¹ ^ 5 = J⁻¹ ^ 4 * J⁻¹ := pow_succ _ _
  nlinarith [pow_nonneg h0 4]

omit [Fact p.Prime] in
private theorem zMod_pow_isUniform_and {Δ : Type} {Z : Omega → Δ} (hX : IsUniform X) (hi : Indep X Z) (tendstoAtTop : 1 ≤ J)
    (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q) :
    ∃ E : Omega → ZMod (p ^ n), IsUniform E ∧ Indep E Z ∧ prOf (fun ω => E ω ≠ zModDefOmega _ (toInt X) ω) ≤ J⁻¹ ^ 5 := by
  have hpn : (p : ℝ) ^ n * J ^ 5 ≤ Q := (mul_le_mul_of_nonneg_right hm (by positivity)).trans hQ
  have hpQ : p ^ n ≤ Q := by
    have : (p : ℝ) ^ n ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ tendstoAtTop)) hpn
    exact_mod_cast this
  obtain ⟨E, hE, x2, hpr⟩ := NSAbsPrOf.aux180 (m := p ^ n) hpQ hX hi
  refine ⟨E, hE, x2, le_trans (le_of_eq (NSLam.prOf_eq_prOf2 fun ω => ?_)) (hpr.trans ?_)⟩
  · simp [zModDefOmega, toInt]
  · push_cast
    exact div_le_inv_pow (by linarith) hpn

private theorem zMod_pow_isUniform_and_of_exists_struct {Γ : Type} {T : Omega → Γ} {S : Γ → ℤ} (hX : IsUniform X) (hT : Indep T X)
    (hS : ∀ ω, |(S (T ω) : ℝ)| ≤ m) (hjn : j ≤ n) (tendstoAtTop : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (hy : Eqv y)
    (imp2 : ∀ E : Omega → ZMod (p ^ n), IsUniform E → prOf (fun ω => E ω ≠ zModDefOmega _ (toInt X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    ∃ g, Struct55 X id J T S g ∧ ∃ E : Omega → ZMod (p ^ n), IsUniform E ∧ Indep E T ∧ dist a (y.up n E) ≤ e ∧
      dist (g • a) (y fun ω => truncMod p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) ≤ e := by
  have x3 := hT.symm
  obtain ⟨g, x4, x5⟩ := permute_eq_gt_add (f := fun ω => ((S (T ω) : ℤ) : ZMod Q)) hX x3
    (fun ω ω' h => by simp only [h])
  obtain ⟨E₀, h6, x6, h8⟩ := zMod_pow_isUniform_and hX x3 (by linarith) hm hQ
  have h9 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := inv_pow_add_inv tendstoAtTop
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  have i1 : Indep (permute g E₀) T := x5 ▸ x6.permute g
  obtain ⟨h10, x7⟩ := NSLam.isUniform_eq_gt_sub (f := fun ω => ((S (T ω) : ℤ) : ZMod (p ^ n))) (h6.permute g) i1
    (fun ω ω' h => by simp only [h])
  refine ⟨g, ⟨x5, ?_⟩, _, h10, x7, imp2 _ h10 ?_, ?_⟩
  · rw [NSLam.prOf_eq_zero4 fun ω h => h (congrFun x4 ω)]
    positivity
  · have hloc : Loc fun ω => E₀ ω ≠ zModDefOmega _ (toInt X) ω :=
      NSAbsPrOf.loc_eq_gt2 h6.1 (hX.1.aux405 fun ω ω' h => by simp [zModDefOmega, toInt, h]) fun u v => u ≠ v
    have one3 := prOf_permute_eq_prOf g hloc
    have wrap := prOf_eq_gt_ne3 (V := fun ω => S (T ω)) hX
      (NSLam.indep4 x3 fun ω ω' h => by simp only [h]) hS
    refine (NSLam.prOf_le_prOf_add_prOf (one3.trans_le h8)
      (wrap.trans (div_le_inv_pow (by linarith) hQ))
      fun ω h₁ h₂ => ?_).trans (inv_pow_add_inv tendstoAtTop)
    simp only [not_not, permute, Function.comp_apply] at h₁ h₂ ⊢
    have hx : X (g.1.symm ω) = X ω + ((S (T ω) : ℤ) : ZMod Q) := congrFun x4 ω
    simp only [zModDefOmega, toInt] at h₁ h₂ ⊢
    rw [h₁, hx]
    rw [show (((X ω + ((S (T ω) : ℤ) : ZMod Q)).val : ℕ) : ℤ) = ((X ω).val : ℤ) + S (T ω) from h₂]
    push_cast
    ring
  · have h₀ := imp2 E₀ h6 (h8.trans h9)
    have h15 : (fun ω => truncMod p j ((fun ω => permute g E₀ ω - ((S (T ω) : ℤ) : ZMod (p ^ n))) ω) +
        ((S (T ω) : ℤ) : ZMod (p ^ j))) = permute g (truncMod p j ∘ E₀) := funext fun ω => by
      simp only [truncMod_eq_castHom_pow_dvd_pow_zMod_pow hjn, map_sub, map_intCast, sub_add_cancel, permute, Function.comp_apply]
    rw [h15, ← hy g _ (h6.comp (cardDiv_truncMod_zMod_pow hjn)), _root_.dist_smul]
    exact h₀

private theorem pred_smul_mul (ρ : ℝ≥0) (hX : IsUniform X) (hjn : j ≤ n) (tendstoAtTop : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (imp2 : ∀ E : Omega → ZMod (p ^ n), IsUniform E → prOf (fun ω => E ω ≠ zModDefOmega _ (toInt X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    Pred38 X id (ρ • a) j m J (2 * ρ * e) := by
  intro Γ T S hT hS
  obtain ⟨g, hg, E, -, -, h₁, h₂⟩ := zMod_pow_isUniform_and_of_exists_struct hX hT (fun ω => (hS ω).1) hjn tendstoAtTop hm hQ hy imp2
  refine ⟨g, hg, ?_⟩
  have zero : (fun ω => truncMod p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) = truncMod p j ∘ E := funext fun ω => by
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast (hS ω).2), add_zero]
    rfl
  rw [zero] at h₂
  rw [smul_eq_smul22 W g ρ a, distSmulEq]
  have := (dist_triangle (g • a) (y.up n E) a).trans (add_le_add h₂ (dist_comm a _ ▸ h₁))
  calc (ρ : ℝ) * dist (g • a) a ≤ ρ * (e + e) := by gcongr
    _ = 2 * ρ * e := by ring

private theorem omegaImp_smul_eq_gt (ρ : ℝ≥0) (hX : IsUniform X) (hjn : j ≤ n) (tendstoAtTop : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (imp2 : ∀ E : Omega → ZMod (p ^ n), IsUniform E → prOf (fun ω => E ω ≠ zModDefOmega _ (toInt X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {q : OmegaImpZMod W j} {b : ℝ} (hq : IsUniformPairedImp b y q) :
    OmegaImpIndep X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e)) := by
  intro Γ T S hT hS hB
  obtain ⟨g, hg, E, hE, x2, h₁, h₂⟩ := zMod_pow_isUniform_and_of_exists_struct hX hT hS hjn tendstoAtTop hm hQ hy imp2
  refine ⟨g, hg, ?_⟩
  have hind : Indep (truncMod p j ∘ E) (zModDefOmega (p ^ j) (S ∘ T)) :=
    NSLam.indep7 (NSLam.indep4 x2 fun ω ω' h => by simp [zModDefOmega, h])
      fun ω ω' h => by simp [h]
  have hle := hq _ _ (NSLam.isUniform_paired3 (hE.comp (cardDiv_truncMod_zMod_pow hjn)) hB hind)
  rw [smul_eq_smul22 W g ρ a, ← smul_eq_smul, ← smul_eq_smul, distSmulEq]
  gcongr
  set B := zModDefOmega (p ^ j) (S ∘ T)
  calc dist (g • a ⊞₂ q B) (a ⊞₂ q B)
      ≤ dist (g • a ⊞₂ q B) (y (fun ω => (truncMod p j ∘ E) ω + B ω) ⊞₂ q B) +
        dist (y (fun ω => (truncMod p j ∘ E) ω + B ω) ⊞₂ q B) (y (truncMod p j ∘ E) ⊞₂ q B) +
        dist (y (truncMod p j ∘ E) ⊞₂ q B) (a ⊞₂ q B) := dist_triangle4 _ _ _ _
    _ ≤ e + b + e :=
        add_le_add (add_le_add ((dist_le_dist _ _ _).trans h₂) hle)
          ((dist_le_dist _ _ _).trans (dist_comm a _ ▸ h₁))
    _ = b + 2 * e := by ring

private theorem aux469 (h11 : OmegaImpOmega) [W.IsDense] {l θ R ρ : ℝ≥0} {t : ℝ} (hN : LeSumAdd p n l θ R t J)
    (hX : IsUniform X) (hjn : j ≤ n) (tendstoAtTop : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (imp2 : ∀ E : Omega → ZMod (p ^ n), IsUniform E → prOf (fun ω => E ω ≠ zModDefOmega _ (toInt X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {r : OmegaImpZMod W j} {c : ℝ} (hr : Eqv r) (h14 : Le r fun E => l • ofRV W E)
    (hc : IsUniformPairedImp c r fun E => ρ • y E) : Pred53 X id (ρ • a) r (c + 2 * ρ * e + 1) := by
  intro E hE h15
  obtain ⟨E₁, h10, -, x3⟩ := zMod_pow_isUniform_and hX h15.symm (by linarith) hm hQ
  obtain ⟨h, x4, hind⟩ := h11 (T := X) (Z := E) (E := E₁) h15.symm h10.1
  set E₀ := permute h E₁ with h16
  have h6 : IsUniform E₀ := h10.permute h
  have h8 : prOf (fun ω => E₀ ω ≠ zModDefOmega _ (toInt X) ω) ≤ J⁻¹ ^ 5 := by
    have hloc : Loc fun ω => E₁ ω ≠ zModDefOmega _ (toInt X) ω :=
      NSAbsPrOf.loc_eq_gt2 h10.1 (hX.1.aux405 fun ω ω' h => by simp [zModDefOmega, toInt, h]) fun u v => u ≠ v
    refine le_trans (le_of_eq ?_) ((prOf_permute_eq_prOf h hloc).trans_le x3)
    refine NSLam.prOf_eq_prOf2 fun ω => ?_
    have hx : X (h.1.symm ω) = X ω := congrFun x4 ω
    simp only [h16, permute, Function.comp_apply, zModDefOmega, toInt, hx]
  have h9 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := inv_pow_add_inv tendstoAtTop
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  set D := truncMod p j ∘ E₀
  have hD : IsUniform D := h6.comp (cardDiv_truncMod_zMod_pow hjn)
  have x2 : Indep E (paired E₀ X) := hind.symm
  have h17 := NSLam.shift (f := fun ω => (((id (X ω)).val : ZMod (p ^ j)))) hE x2
    fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [h.2]
  have h18 := NSLam.shift (f := D) hE x2 fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [D, h.1]
  have i1 : IsUniform (paired E D) :=
    NSLam.isUniform_paired3 hE hD (NSLam.indep4 x2 fun ω ω' h => by
      simp only [Prod.mk.injEq] at h; simp [D, h.1])
  have hτ : (2 : ℝ) * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) tendstoAtTop
    have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
    nlinarith [pow_le_pow_left₀ h0 h1 3]
  have h19 : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    have hp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    obtain ⟨h20, -, hJt⟩ := hN.entropy
    calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
      _ ≤ J := h20.trans hJt
  have l2 : LeOneDiv (ZMod (p ^ j)) (2 * J⁻¹ ^ 3)
      (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
    refine ⟨hτ, ?_⟩
    have : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
    gcongr
  have h22 : prOf (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω) ≤ 2 * J⁻¹ ^ 3 := by
    have pt : ∀ ω, E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω → E₀ ω ≠ zModDefOmega _ (toInt X) ω := by
      intro ω x5 heq
      refine x5 ?_
      simp only [D, Function.comp_apply, heq, zModDefOmega, toInt, truncMod_eq_castHom_pow_dvd_pow_zMod_pow hjn, map_intCast, id]
      push_cast
      rfl
    refine (NSLam.prOf_le_prOf pt).trans (h8.trans ?_)
    · have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) tendstoAtTop
      have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
      have : J⁻¹ ^ 5 = J⁻¹ ^ 3 * (J⁻¹ * J⁻¹) := by ring
      nlinarith [pow_nonneg h0 3, mul_nonneg h0 h0]
  have hF := l2.dist_le_mul5 hr h14 h17.1 h18.1 h22
  have hl : (l : ℝ) * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) ≤ 1 := by
    have := hN.field119
    have : 0 ≤ (l : ℝ) * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by positivity
    nlinarith
  have ha : dist (ρ • a) (ρ • y D) ≤ ρ * e := by
    rw [distSmulEq]
    exact mul_le_mul_of_nonneg_left (imp2 E₀ h6 (h8.trans h9)) ρ.2
  have x6 := hc E D i1
  calc dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a) (r E ⊞₂ ρ • a)
      ≤ dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
          (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D) +
        dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D)
          (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) +
        dist (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) (r E ⊞₂ ρ • y D) +
        dist (r E ⊞₂ ρ • y D) (r E ⊞₂ ρ • a) := by
        linarith [dist_triangle4 (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
          (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D)
          (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) (r E ⊞₂ ρ • y D),
          dist_triangle (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a) (r E ⊞₂ ρ • y D)
            (r E ⊞₂ ρ • a)]
    _ ≤ ρ * e + 1 + c + ρ * e :=
        add_le_add (add_le_add (add_le_add ((dist_le_dist3 _ _ _).trans ha)
          ((dist_le_dist _ _ _).trans (hF.trans hl))) x6)
          ((dist_le_dist3 _ _ _).trans (dist_comm (ρ • a) _ ▸ ha))
    _ = c + 2 * ρ * e + 1 := by ring

theorem factPrime132 (h11 : OmegaImpOmega) : FactPrimeNeZero11 := by
  intro p _ _ W _ n j Q _ l θ R ρ t J m e X a y hN hjn x3 hy x4 imp2
  have tendstoAtTop : 16 ≤ J := by obtain ⟨-, h4, tendstoAtTop⟩ := hN.entropy; nlinarith
  have hX : IsUniform X := x3.isUniform
  obtain ⟨-, hQ, -⟩ := x3.size
  exact ⟨pred_smul_mul ρ hX hjn tendstoAtTop x4 hQ hy imp2, fun r c hr h14 hc => aux469 h11 hN hX hjn tendstoAtTop x4 hQ imp2 hr h14 hc,
    fun q b hq => omegaImp_smul_eq_gt ρ hX hjn tendstoAtTop x4 hQ hy imp2 hq⟩

end Arithmetic2.E.NSIsUniformP
