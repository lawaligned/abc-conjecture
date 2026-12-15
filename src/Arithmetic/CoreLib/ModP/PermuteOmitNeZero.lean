module

public import Arithmetic.CoreLib.ModP.FactorsThruAddMul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSIsValid
open MetricCone NSLam

structure Struct23 (s : Sc) (m q q' : ℕ) [NeZero m] [NeZero q] [NeZero q'] : Prop where
  two : 2 ≤ q
  le14 : 2 ≤ q'
  fn218 : ∀ X : Omega → ZMod q, IsUniform X → ∃ E : Omega → ZMod m, IsUniform E ∧ prOf (fun ω => E ω ≠ zModDefOmega m (toInt X) ω) ≤ 2 * s.J⁻¹ ^ 5
  omegaImpZModIsUniformImp : ∀ Y : Omega → ZMod q', IsUniform Y → ∃ E : Omega → ZMod m, IsUniform E ∧ prOf (fun ω => E ω ≠ zModDefOmega m (toInt Y) ω) ≤ 2 * s.J⁻¹ ^ 5
  wrap : (6 * q' : ℝ) / q ≤ s.J⁻¹ ^ 5
  share : 8 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4

theorem factorsThru_toInt {q : ℕ} (X : Omega → ZMod q) : FactorsThru (toInt X) X := by tac4

section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
abbrev permuteOmitNeZero (v : ℕ) : Omega → ZMod q := permute (B.g v) B.X
omit [NeZero q] [NeZero q'] in
theorem factorsThru_permuteOmit {Δ : Type} {Z : Omega → Δ} (hX : FactorsThru B.X Z) (hY : FactorsThru B.Y Z) (v : ℕ) : FactorsThru (permuteOmitNeZero B v) Z :=
  fun ω ω' e => by simp only [permuteOmitNeZero, B.permuteCoordOfFieldEqCoordOf, fn210, toInt, hX ω ω' e, hY ω ω' e]
omit [NeZero q] [NeZero q'] in
theorem factorsThru_paired_permuteOmit (v : ℕ) : FactorsThru (paired B.X B.Y) (paired B.Y (permuteOmitNeZero B v)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  simp only [permuteOmitNeZero, B.permuteCoordOfFieldEqCoordOf, fn210, toInt, e₁, add_left_inj] at e₂
  exact Prod.ext e₂ e₁
omit [NeZero q] [NeZero q'] in
theorem dependsOnRV_paired_smul {X : Type} [MulAction Ren X] {z : X} (hz : DependsOnRV (paired B.X B.Y) z) (v : ℕ) :
    DependsOnRV (paired B.X B.Y) (B.g v • z) := (hz.smul (B.g v)).mono
  (factorsThru_paired4 (factorsThru_permuteOmit B (factorsThru_paired3 _ _) (factorsThru_paired _ _) v) 
    (factorsThru2 (fun ω ω' e => (congrFun (B.permuteCoordOfField v) ω).trans (e.trans (congrFun (B.permuteCoordOfField v) ω').symm)) (factorsThru_paired _ _)))
omit [NeZero q] [NeZero q'] in
theorem permute_permuteOmit_eq_gt {g : Ren} {X₀ : Omega → ZMod q} (hX : permute g B.X = fun ω => B.X ω + X₀ ω) (hY : permute g B.Y = B.Y)
    (v : ℕ) : permute g (permuteOmitNeZero B v) = fun ω => permuteOmitNeZero B v ω + X₀ ω := funext fun ω => by
  have e₁ : B.X (g.1.symm ω) = B.X ω + X₀ ω := congrFun hX ω
  have e₂ : B.Y (g.1.symm ω) = B.Y ω := congrFun hY ω
  rw [permuteOmitNeZero, B.permuteCoordOfFieldEqCoordOf]
  simp only [permute, Function.comp_apply, fn210, toInt, e₁, e₂]
  ring

variable (h : Struct23 s m q q')
include h
theorem Struct23.isUniform_paired_permuteOmit (v : ℕ) : IsUniform (paired (permuteOmitNeZero B v) B.Y) := by
  have := (B.isUniform h.two h.le14).permute (B.g v)
  rwa [show permute (B.g v) (paired B.X B.Y) = paired (permuteOmitNeZero B v) (permute (B.g v) B.Y) from rfl, B.permuteCoordOfField] at this
theorem Struct23.zero_le48 : 0 ≤ s.J⁻¹ ^ 5 := le_trans (by positivity) h.wrap
theorem Struct23.prOf_eq_gt_ne3 {v : ℕ} (fn94 : v ≤ 6) :
    prOf (fun ω => toInt (permuteOmitNeZero B v) ω ≠ toInt B.X ω + v * toInt B.Y ω) ≤ s.J⁻¹ ^ 5 := by
  obtain ⟨x2, -, i⟩ := isUniform_paired_iff_isUniform.1 (B.isUniform h.two h.le14)
  rw [permuteOmitNeZero, B.permuteCoordOfFieldEqCoordOf]
  refine (CoreLib.ModP.prOf_eq_gt_ne3 x2 (indep4 i (by tac4)) (m := 6 * q') fun ω => ?_).trans h.wrap
  rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
  exact mul_le_mul (by exact_mod_cast fn94) (abs_toInt_abs_le2 _ ω) (abs_nonneg _) (by norm_num)
theorem Struct23.prOf_eq_gt_addMul_ne_zMod_toInt {E₁ E₂ : Omega → ZMod m} {a b : ℝ} (h₁ : prOf (fun ω => E₁ ω ≠ zModDefOmega m (toInt B.X) ω) ≤ a)
    (h₂ : prOf (fun ω => E₂ ω ≠ zModDefOmega m (toInt B.Y) ω) ≤ b) {v : ℕ} (fn94 : v ≤ 6) :
    prOf (fun ω => addMul E₁ E₂ v ω ≠ zModDefOmega m (toInt (permuteOmitNeZero B v)) ω) ≤ a + b + s.J⁻¹ ^ 5 :=
  prOf_le_prOf_add_prOf (prOf_eq_gt_or h₁ h₂) (h.prOf_eq_gt_ne3 B fn94) fun ω e e' => by
    simp only [not_or, not_not, zModDefOmega] at e e' ⊢
    simp [addMul, e.1, e.2, e']
theorem Struct23.prOf_eq_gt_addMul {E E₂ : Omega → ZMod m} {a b : ℝ} (h₁ : prOf (fun ω => E ω ≠ zModDefOmega m (toInt (permuteOmitNeZero B 6)) ω) ≤ a)
    (h₂ : prOf (fun ω => E₂ ω ≠ zModDefOmega m (toInt B.Y) ω) ≤ b) :
    prOf (fun ω => addMul E E₂ (-6) ω ≠ zModDefOmega m (toInt B.X) ω) ≤ a + b + s.J⁻¹ ^ 5 :=
  prOf_le_prOf_add_prOf (prOf_eq_gt_or h₁ h₂) (h.prOf_eq_gt_ne3 B le_rfl) fun ω e e' => by
    simp only [not_or, not_not, zModDefOmega] at e e' ⊢
    simp [addMul, e.1, e.2, e']
theorem Struct23.isUniform_permute_inv_toInt2 {E : Omega → ZMod m} {v : ℕ} (hE : IsUniformEqGtAnd s E (toInt (permuteOmitNeZero B v))) : IsUniformEqGtAnd s (permute (B.g v)⁻¹ E) (toInt B.X) := by
  have := hE.permute ((isUniform_paired_iff_isUniform.1 (h.isUniform_paired_permuteOmit B v)).1.1.aux405 (factorsThru_toInt _)) (B.g v)⁻¹
  rwa [show permute (B.g v)⁻¹ (toInt (permuteOmitNeZero B v)) = toInt (permute (B.g v)⁻¹ (permuteOmitNeZero B v)) from rfl, permute_inv_permute_eq2] at this
theorem Struct23.loc_toInt3 : Loc (toInt B.Y) := (B.isUniform h.two h.le14).1.aux405 (by tac4)
theorem Struct23.isUniform_permute_inv_toInt {E : Omega → ZMod m} (hE : IsUniformEqGtAnd s E (toInt B.Y)) (v : ℕ) : IsUniformEqGtAnd s (permute (B.g v)⁻¹ E) (toInt B.Y) := by
  have := hE.permute (h.loc_toInt3 B) (B.g v)⁻¹
  rwa [show permute (B.g v)⁻¹ (toInt B.Y) = toInt (permute (B.g v)⁻¹ B.Y) from rfl,
    show permute (B.g v)⁻¹ B.Y = B.Y from (congrArg _ (B.permuteCoordOfField v).symm).trans (permute_inv_permute_eq2 _ _)] at this
end Box

theorem zeroDef_le (v : Fin 3) : zeroDefGe v ≤ 6 := by revert v; decide
theorem prOf_eq_gt_ne_le_mul_inv {s : Sc} {m : ℕ} [NeZero m] {E E' : Omega → ZMod m} {V : Omega → ℤ} (h : IsUniformEqGtAnd s E V) (h' : IsUniformEqGtAnd s E' V) :
    prOf (fun ω => E ω ≠ E' ω) ≤ 2 * s.J⁻¹ ^ 4 :=
  two_mul (s.J⁻¹ ^ 4) ▸ prOf_le_prOf_add_prOf h.2 h'.2 fun _ e e' => not_not.2 ((not_not.1 e).trans (not_not.1 e').symm)
theorem isUniform_permute {s : Sc} {m : ℕ} [NeZero m] {E : Omega → ZMod m} {V : Omega → ℤ} (h : IsUniformEqGtAnd s E V) {Δ : Type}
    {Z : Omega → Δ} (eqGt5 : Loc Z) (hV : FactorsThru V Z) {g : Ren} (hg : permute g Z = Z) : IsUniformEqGtAnd s (permute g E) V :=
  permute_eq3 hg hV ▸ h.permute (eqGt5.aux405 hV) g

theorem le_one18 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in abs5, ∀ p : PrimeWindow C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [le269 7] with s tendstoAtTop p
  exact_mod_cast (tendstoAtTop.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem isValid_one_pow_lam (n C₀ : ℕ) : ∀ᶠ s : Sc in abs5, ∀ p : PrimeWindow C₀ s.J,
    IsValid ((p.1 : ℕ) ^ n) s.lam s.invPow (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [aux494, lam_pow_mul_sqrt_of_abs_zero 1, le254 (n * (C₀ + 1)), mul_pow_le_lam 1 2, le_lam 80, le269 2] with
    s ⟨ht, x2, x3⟩ field119 hn hl h80 tendstoAtTop p
  have h6 : 0 < s.J := by linarith
  have h8 : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have h9 : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) :=
          Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  have entropy : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * s.t) := by gcongr
      _ ≤ s.t ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨h8.le, by unfold Sc.invPow; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, entropy⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith [show Real.log s.J = s.t from rfl]))
      (inv_le_one_of_one_le₀ (by linarith [show Real.log s.J = s.t from rfl]))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := field119 _ _ (by positivity) share (entropy.trans (by linarith))
    rw [Sc.lamInvPow, pow_one, pow_one, ← le_div_iff₀' h8] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
theorem pow_of_abs (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in abs5, ∀ (p : PrimeWindow C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    Struct23 s ((p.1 : ℕ) ^ n) (s.fn65 n C₀ k') (s.fn65 n C₀ k) := by
  filter_upwards [pred_toInt_of_abs_neZero n (C₀ := C₀) (by omega), le_logDef_and_logDef_le_add_mul n (C₀ := C₀) (by omega), le269 18] with
    s fn218 ⟨_, _, base⟩ tendstoAtTop p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.eqEq16 n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.eqEq16 n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have pow_le10 : ∀ i, 1 ≤ i → s.eqEq16 n C₀ ≤ s.fn65 n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.le187 _ _ _, s.le187 _ _ _, fun X hX => (fn218 _ X (pow_le10 k' (by omega)) hX).2 p,
    fun Y hY => (fn218 _ Y (pow_le10 k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.fn65 n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.fn65, Sc.fn65]
    push_cast
    have pow : (1 : ℝ) ≤ s.eqEq16 n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.eqEq16 n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.eqEq16 n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.eqEq16 n C₀ : ℝ) ^ k * s.eqEq16 n C₀ := by gcongr
      _ ≤ (s.eqEq16 n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)

end CoreLib.ModP.NSIsValid
