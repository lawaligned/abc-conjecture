module

public import Arithmetic.CoreLib.ModP.AverageEqAverageAnd
import Arithmetic.CoreLib.ModP.WindowInd
import Arithmetic.CoreLib.RFiltration.AverageEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSImpImp2
open MetricCone

theorem prOf_le_prOf_add_prOf {A B B' : Omega → Prop} (h : ∀ ω, A ω → B ω ∨ B' ω) : prOf A ≤ prOf B + prOf B' :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | B' ω}) fun ω hω => h ω hω).trans (measureReal_union_le _ _)

theorem permute_inv_permute_eq {Γ : Type} (g : Ren) (Z : Omega → Γ) : permute g⁻¹ (permute g Z) = Z := by
  funext ω
  change Z (g.1.symm (g.1 ω)) = Z ω
  rw [Equiv.symm_apply_apply]

theorem isUniform_paired_addMul {m : ℕ} [NeZero m] {E₁ E₂ : Omega → ZMod m} (h : IsUniform (paired E₁ E₂)) (c : ℤ) : IsUniform (addMul E₁ E₂ c) := by
  obtain ⟨h₁, -, hi⟩ := isUniform_paired_iff_isUniform.1 h
  exact (Indep.eq_gt h₁ hi fun z => Equiv.addRight ((c : ZMod m) * z)).1

theorem isUniform_permute_inv {s : Sc} {m : ℕ} [NeZero m] {E : Omega → ZMod m} {V : Omega → ℤ} {g : Ren} (h : IsUniformEqGtAnd s E (permute g V))
    (hV : Loc V) : IsUniformEqGtAnd s (permute g⁻¹ E) V := by
  simpa only [permute_inv_permute_eq] using h.permute (hV.permute g) g⁻¹

theorem isUniform_addMul_permute_and {s : Sc} (tendstoAtTop : 4 ≤ s.J) {m : ℕ} [NeZero m] {E₁ E₂ : Omega → ZMod m} {X Y : Omega → ℤ} {g : Ren} {v : ℤ}
    (hE : IsUniform (paired E₁ E₂)) (h : prOf (fun ω => E₁ ω ≠ zModDefOmega _ X ω ∨ E₂ ω ≠ zModDefOmega _ Y ω) ≤ 3 * s.J⁻¹ ^ 5)
    (hg : prOf (fun ω => permute g (paired X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) :
    IsUniformEqGtAnd s (addMul E₁ E₂ v) (permute g X) ∧ IsUniformEqGtAnd s E₂ (permute g Y) := by
  have h6 : 0 < s.J := by linarith
  have four : 3 * s.J⁻¹ ^ 5 + s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 :=
    calc 3 * s.J⁻¹ ^ 5 + s.J⁻¹ ^ 5 = 4 * s.J⁻¹ * s.J⁻¹ ^ 4 := by ring
      _ ≤ s.J * s.J⁻¹ * s.J⁻¹ ^ 4 := by gcongr
      _ = s.J⁻¹ ^ 4 := by rw [mul_inv_cancel₀ h6.ne', one_mul]
  have key : ∀ B : Omega → Prop, (∀ ω, E₁ ω = zModDefOmega m X ω → E₂ ω = zModDefOmega m Y ω → permute g X ω = X ω + v * Y ω →
      permute g Y ω = Y ω → ¬ B ω) → prOf B ≤ s.J⁻¹ ^ 4 := fun B hB => by
    refine (prOf_le_prOf_add_prOf fun ω hω => ?_).trans ((add_le_add h hg).trans four)
    by_contra h8
    simp only [not_or, not_not, Prod.ext_iff] at h8
    exact hB ω h8.1.1 h8.1.2 h8.2.1 h8.2.2 hω
  refine ⟨⟨isUniform_paired_addMul hE v, key _ fun ω h₁ h₂ h₃ _ => ?_⟩, (isUniform_paired_iff_isUniform.1 hE).2.1, key _ fun ω _ h₂ _ h₄ => ?_⟩
  · simp only [addMul, zModDefOmega, h₁, h₂, h₃, not_not]
    push_cast
    rfl
  · simp only [zModDefOmega, h₂, h₄, not_not]

theorem zero_le48 {C₀ : ℕ} {J ε : ℝ} {Q : PrimeWindow C₀ J → Prop} (h : AlmostAll ε Q) (hn : 0 < fn98 C₀ J) : 0 ≤ ε := by
  obtain ⟨b, hb, -⟩ := h
  exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hb) (by exact_mod_cast hn)

theorem nrm_le_nrm_add_nrm {X : Type*} [MetricSpace X] [MetricCone X] [Convexity X] (x y : X) : nrm (x ⊞₂ y) ≤ nrm x + nrm y := by
  simpa only [zero_eq, nrm] using dist_dist2 x y 0 0

theorem abs_nrm_sub_nrm {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) : |nrm x - nrm y| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem dist_average_eq_abs_average_abs {L : Type*} [ValLattice L] (hm : totalOf L = 1) (y : RFiltration L) : dist y.average2 y = |y.average| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), RFiltration.dist_pow_eq_dist_average_pow_add hm, RFiltration.average_eq_average2 hm, RFiltration.average_eq_zero5 hm]
  simp

structure zero2 (η l : ℝ) : Prop where
  pos : 0 < η
  small : η < 1 / 4
  divLeLogRatio : η / 2 ≤ logRatio η
  logRatio_le : logRatio η ≤ η
  expLogRatioLe : Real.exp (logRatio η) ≤ 1 + η
  divLe : l / 2 ≤ lo η l
  lo_le : lo η l ≤ l
  len : upperEnd η l - lo η l ≤ (1 + η) * lo η l * logRatio η

theorem window {η l : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 0 ≤ l) : zero2 η l := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨h₁, h₂, h₃⟩ := Struct39.logRatio_le (p := 7) (η := η) (l := 2) ⟨le_rfl, h0, h4, le_rfl, by norm_num⟩
  have hlo : l / 2 ≤ lo η l := by unfold lo; nlinarith
  refine ⟨h0, h4, h₁, h₂, h₃, hlo, by unfold lo; nlinarith, ?_⟩
  have hw : 0 ≤ logRatio η := by linarith
  have hhi : upperEnd η l = lo η l * Real.exp (logRatio η) := by
    have : 0 < 1 - η / 4 := by linarith
    have h₀ := h0.le
    rw [logRatio, Real.exp_log (by positivity), upperEnd, lo, mul_assoc, mul_div_cancel₀ _ this.ne']
  have h6 : Real.exp (logRatio η) - 1 ≤ Real.exp (logRatio η) * logRatio η := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-logRatio η)) (Real.exp_pos (logRatio η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith
  calc upperEnd η l - lo η l = lo η l * (Real.exp (logRatio η) - 1) := by rw [hhi]; ring
    _ ≤ lo η l * ((1 + η) * logRatio η) := by
        gcongr
        · linarith
        · exact h6.trans (by gcongr)
    _ = _ := by ring

theorem zero_invPow_lam : ∀ᶠ s : Sc in abs5, zero2 s.invPow s.lam := by
  filter_upwards [le254 3, le_lam 0] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine window (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith

theorem inv_div_le_sqrt : ∀ᶠ s : Sc in abs5, s.t⁻¹ / 2 ≤ √(logRatio s.invPow) ∧ √(logRatio s.invPow) ≤ s.t⁻¹ := by
  filter_upwards [zero_invPow_lam, le254 1] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.invPow = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.logRatio_le⟩⟩
  have := h.divLeLogRatio
  rw [e] at this ⊢
  nlinarith

theorem zero_le_one_add_div_sqrt_mul : ∀ᶠ s : Sc in abs5, 0 ≤ (1 + 3 / √s.t) * lo s.invPow s.lam * logRatio s.invPow ∧
    (1 + 3 / √s.t) * lo s.invPow s.lam * logRatio s.invPow ≤ s.lam := by
  filter_upwards [zero_invPow_lam, le254 1, le_lam 0] with s h ht hl
  have h₁ : 1 ≤ √s.t := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √s.t ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo s.invPow s.lam := by linarith [h.divLe]
  have h₄ : 0 ≤ logRatio s.invPow := by linarith [h.divLeLogRatio, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.invPow s.lam * logRatio s.invPow ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.logRatio_le, h.small]
    _ = s.lam := by ring

section addOne2
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModPSystem p} {n j : ℕ} {lam η α : ℝ} (T : TowerConstants2 W n lam η)

theorem addOne_one_eq_add (j : ℕ) : T.addOne2 j 1 = T.G (j + 1) := by
  funext E
  simp [TowerConstants2.addOne2, field6]

theorem eqvIs_addOne (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : EqvIsUniformImp (T.addOne2 j α) := T.field142 j hj α hα
theorem addOne_ofRV (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : Le (T.addOne2 j α) (ofRV W) := T.ltMemIcc j hj α hα

theorem nrm_addOne_le_sqrt (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ logRatio η) {E} (hE : IsUniform E) :
    nrm (T.addOne2 j α E) ≤ √(n * logRatio η) := by
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le ((T.one15 j hj α hα E hE).2.1.trans (by gcongr))

theorem nrm_le_mul (hj : j ≤ n) (hw : 0 ≤ logRatio η) {E} (hE : IsUniform E) : nrm (T.G j E) ≤ √(n * logRatio η) :=
  Real.le_sqrt_of_sq_le ((T.leIsUniformImpNrmPow j hj E hE).1.trans_le (by gcongr))

theorem dist_addOne_add_one (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {E} (hE : IsUniform E) :
    dist (T.addOne2 j α E) (T.G (j + 1) E) = (1 - α) * √(logRatio η) := by
  have h := congrArg (√·) (T.one15 j hj α hα E hE).2.2
  have h₁ : 0 ≤ 1 - α := sub_nonneg.2 hα.2
  simpa only [TowerConstants2.addOne2, Real.sqrt_sq dist_nonneg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h₁] using h
end addOne2

end CoreLib.ModP.NSImpImp2
