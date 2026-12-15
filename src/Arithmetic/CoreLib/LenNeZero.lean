module

public import Arithmetic.CoreLib.ZeroLtImpExistsMem.ExistsFintypeCardPowMul
public import Arithmetic.CoreLib.ImpZeroImp.PullbackInlEqAndStructLeSum
import Arithmetic.CoreLib.MonoImpLe.AbsFalseNe
import Arithmetic.CoreLib.MonoImpLe.ExistsZeroExpMulPowerOf

@[expose] public section

open Finset Filter Topology

namespace CoreLib

open MonoImpLe NSAbsLe2

set_option linter.unusedSectionVars false

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

noncomputable def fn41 (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ρ : ℝ) :
    (Λ → Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) → ℚ :=
  boxProd (X := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) fun e => allEq {e.1.1, e.1.2}

variable {E : Finset (Λ × Λ)} {len : Λ × Λ → ℝ} {ρ : ℝ}

private theorem nonempty_fin_exp (x : ℝ) : Nonempty (Fin ⌈Real.exp x⌉₊) :=
  ⟨⟨0, Nat.ceil_pos.2 (Real.exp_pos x)⟩⟩

private theorem le_log_exp (x : ℝ) : x ≤ Real.log ⌈Real.exp x⌉₊ :=
  (Real.le_log_iff_exp_le ((Real.exp_pos x).trans_le (Nat.le_ceil _))).2 (Nat.le_ceil _)

private theorem exp_le_exp_add {x : ℝ} (hx : 0 ≤ x) : (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) := by
  have h1 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have h2 := Real.one_le_exp hx
  have h3 := Real.add_one_le_exp 1
  rw [Real.exp_add]
  nlinarith

private theorem log_exp_le_add {x : ℝ} (hx : 0 ≤ x) : Real.log ⌈Real.exp x⌉₊ ≤ x + 1 :=
  (Real.log_le_iff_le_exp ((Real.exp_pos x).trans_le (Nat.le_ceil _))).2 (exp_le_exp_add hx)

private theorem len_eq_gt_eq [Nonempty Λ] (e : E) (t : Fin ⌈Real.exp (ρ / len e)⌉₊) :
    fn41 E len ρ (fun _ => ⟨e, t⟩) = 1 :=
  (boxProd_eq_gt_eq2 (W := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) _ e fun _ => t).trans (by simp [allEq])

theorem integral_len : Integral (fn41 E len ρ) := Integral.boxProd fun _ => integral_allEq_eq _

theorem len_ne_zero (hE : E.Nonempty) : fn41 E len ρ ≠ 0 := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨t⟩ := nonempty_fin_exp (ρ / len e)
  have : Nonempty Λ := ⟨e.1⟩
  exact Function.ne_iff.2 ⟨_, (len_eq_gt_eq ⟨e, he⟩ t).trans_ne one_ne_zero⟩

theorem abs_len_abs_le (z) : |(fn41 E len ρ z : ℝ)| ≤ 1 := by
  by_cases hz : fn41 E len ρ z = 0
  · simp [hz]
  obtain ⟨e, x, rfl⟩ := eq_gt2 hz
  have : Nonempty Λ := ⟨e.1.1⟩
  rw [fn41, boxProd_eq_gt_eq2, allEq]
  split_ifs <;> simp

theorem log_card_fin_exp (hρ : 0 ≤ ρ) {l : ℝ} (hl : 0 < l) (h : ∀ e ∈ E, l ≤ len e) :
    Real.log (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊)) ≤ Real.log #E + ρ / l + 1 := by
  have hx : 0 ≤ ρ / l := div_nonneg hρ hl.le
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp only [Fintype.card_eq_zero, card_empty, Nat.cast_zero, Real.log_zero]
    linarith
  have h6 : (0 : ℝ) < #E := Nat.cast_pos.2 hE.card_pos
  have hcard : (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) : ℝ) ≤ #E * Real.exp (ρ / l + 1) := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (Real.exp (ρ / l + 1)) fun e _ => ?_).trans_eq (by simp)
    have hle := h e e.2
    refine (exp_le_exp_add (div_nonneg hρ (hl.le.trans hle))).trans ?_
    gcongr
  obtain ⟨e, he⟩ := hE
  obtain ⟨t⟩ := nonempty_fin_exp (ρ / len e)
  have : Nonempty (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) := ⟨⟨⟨e, he⟩, t⟩⟩
  refine (Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hcard).trans_eq ?_
  rw [Real.log_mul h6.ne' (Real.exp_pos _).ne', Real.log_exp, add_assoc]

theorem ImpZeroImp.aux112 (F : ImpZeroImp Λ) (hlen : ∀ e ∈ E, 0 < len e) : ∃ s : ℝ, 0 ≤ s ∧
    (∀ e ∈ E, F.d e.1 e.2 ≤ s * len e) ∧ ∀ ρ, 0 ≤ ρ → ρ * s ≤ F.val (defSumLogStruct (fn41 E len ρ) id) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨0, le_rfl, by simp, fun ρ _ => by simpa using F.zero_le29 _⟩
  obtain ⟨e, he, hmax⟩ := E.exists_max_image (fun e => F.d e.1 e.2 / len e) hE
  refine ⟨F.d e.1 e.2 / len e, div_nonneg (F.zero_le22 _ _) (hlen e he).le,
    fun e' x2 => (div_le_iff₀ (hlen e' x2)).1 (hmax e' x2), fun ρ _ => le_trans ?_ (F.defSum_le_defSum_boxProd _ id ⟨e, he⟩)⟩
  rw [F.allEq_eq, Fintype.card_fin, mul_div_left_comm]
  exact mul_le_mul_of_nonneg_left (le_log_exp _) (F.zero_le22 _ _)

theorem ImpZeroImp.defSum_len_le_add (F : ImpZeroImp Λ) (hρ : 0 ≤ ρ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e) :
    F.val (defSumLogStruct (fn41 E len ρ) id) ≤ ρ + L + F.g (id : Λ → Λ) * Real.log #E := by
  rw [← Fintype.card_coe E]
  refine F.le_add9 _ id (add_nonneg hρ hL) fun e => ?_
  obtain ⟨h0, hL, hd⟩ := h e e.2
  rw [F.allEq_eq, Fintype.card_fin]
  calc _ ≤ len e * (ρ / len e + 1) :=
        mul_le_mul hd (log_exp_le_add (div_nonneg hρ h0.le)) (Real.log_natCast_nonneg _) h0.le
    _ = ρ + len e := by field_simp
    _ ≤ ρ + L := by linarith

theorem existsImp_falseEq_powerOf_len {W : Type} [Fintype W] [DecidableEq W] (en : W → Bool → Λ) (A : W → Type)
    [∀ w, Fintype (A w)] [∀ w, DecidableEq (A w)] [∀ w, Nonempty (A w)] (l : W → ℝ) (hE : E.Nonempty) (hρ : 0 < ρ)
    (hlen : ∀ e ∈ E, 0 < len e) (hl : ∀ w, 0 ≤ l w)
    (h : ∀ w, en w false = en w true ∨ (en w false, en w true) ∈ E ∧ len (en w false, en w true) ≤ l w) {m : ℕ}
    (hm : ∑ w, l w * Real.log (Fintype.card (A w)) + ρ * #E ≤ ρ * m) :
    ExistsImpEqGtDef (falseEqTrue2 en A) (powerOf m (fn41 E len ρ)) := by
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨t₀⟩ := nonempty_fin_exp (ρ / len e₀)
  have : Nonempty Λ := ⟨e₀.1⟩
  let N : E → ℝ := fun e => ∑ w ∈ absFalseNe en e, Real.log (Fintype.card (A w))
  have hN : ∀ e, 0 ≤ N e := fun e => sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  let k : E → ℕ := fun e => ⌈len e * N e / ρ⌉₊
  have h6 := existsImp_falseEq_aux_eq A en E k (fun e => ⌈Real.exp (ρ / len e)⌉₊) (fun w => (h w).imp_right And.left)
    fun e => prod_mem_card_le A _ (by
      have h1 : len e * N e / ρ ≤ k e := Nat.le_ceil _
      rw [div_le_iff₀ hρ] at h1
      rw [← mul_div_assoc, le_div_iff₀' (hlen e e.2)]
      exact h1)
  have hsum : ∑ e : E, len e * N e ≤ ∑ w, l w * Real.log (Fintype.card (A w)) := by
    refine le_trans (sum_le_sum fun e _ => ?_)
      (sum_mem_absFalse_le en E fun w => mul_nonneg (hl w) (Real.log_natCast_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
    obtain ⟨-, x2, hwe⟩ := mem_filter.1 hw
    exact hwe ▸ ((h w).resolve_left x2).2
  have hk : (∑ e, k e : ℝ) ≤ m := by
    have h1 : (∑ e, k e : ℝ) ≤ ∑ e : E, (len e * N e / ρ + 1) := sum_le_sum fun e _ =>
      (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (hlen e e.2).le (hN e)) hρ.le)).le
    rw [sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_coe, nsmul_one] at h1
    refine h1.trans (le_of_mul_le_mul_left ?_ hρ)
    rw [mul_add, mul_div_cancel₀ _ hρ.ne']
    linarith
  have arg18 : ∀ e : E, ExistsImpEqGtDef (allEq {e.1.1, e.1.2}) (fn41 E len ρ) :=
    ExistsImpEqGtDef.existsImp_boxProd (W := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) fun e => allEq {e.1.1, e.1.2}
  refine (h6.trans (ExistsImpEqGtDef.aux3 fun i => arg18 i.1)).trans (existsImp_aux_eq_gt _ (len_eq_gt_eq ⟨e₀, he₀⟩ t₀) ?_)
  simp only [Fintype.card_sigma, Fintype.card_fin]
  exact_mod_cast hk

theorem imp_le_exp_mul [Nonempty Λ] {ι : Type} [Fintype ι] {W Y₁ Y₂ : Λ → Type} [∀ v, Fintype (W v)]
    [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] (B : ι → (∀ v, W v) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ)
    (T₂ : (∀ v, Y₂ v) → ℚ) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (a c : ι → ℕ)
    (h : ∀ i (F : ImpZeroImp Λ), F.val (defSumLogStruct (B i) id) ≤ a i * F.val (defSumLogStruct T₁ id) + c i * F.val (defSumLogStruct T₂ id))
    {η : ℝ} (hη : 0 < η) : ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ (ω : Fin j → ι) (α β : ℕ), ∑ i, a (ω i) ≤ α →
      ∑ i, c (ω i) ≤ β → ∃ (J : ℕ) (R : Fin J → (∀ v, Fin j → W v) → ℚ), (J : ℝ) ≤ Real.exp (η * j) ∧
        aux3 (X := fun _ => W) (fun i => B (ω i)) = ∑ t, R t ∧ ∀ t,
          ExistsZeroLtAndLe (Real.exp (r * (j + α + β))) (R t) (tensorProd (powerOf α T₁) (powerOf β T₂)) ∧
          ∀ x, |(R t x : ℝ)| ≤ Real.exp (r * (j + α + β)) := by
  classical
  have h6 : 0 < η / 2 := half_pos hη
  have h0 : ∀ i, tensorProd (powerOf (a i) T₁) (powerOf (c i) T₂) ≠ 0 := fun i => tensorProd_ne_zero (powerOf_ne_zero h₁.2 _) (powerOf_ne_zero h₂.2 _)
  have h8 : ∀ i, ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, ExistsFinImpLeAnd (K * Real.exp (η / 2 * n)) (H ^ n) (powerOf n (B i))
      (powerOf n (tensorProd (powerOf (a i) T₁) (powerOf (c i) T₂))) := fun i => by
    have x2 := ExistsImpEq.aux197 (S := B i) (h0 i) (fun F => by
      rw [F.mul _ _ _ (powerOf_ne_zero h₁.2 _) (powerOf_ne_zero h₂.2 _), F.pow, F.pow]
      exact h i F) h6
    obtain ⟨m, hm, J, tendstoAtTop, hres⟩ := ((eventually_gt_atTop 0).and x2).exists
    exact ExistsFinImpLeAnd.zero_lt_and_one (h0 i) h6.le hm tendstoAtTop hres
  choose K H hK hH h8 using h8
  have h9 : ∀ i, 0 ≤ H i := fun i => zero_le_one.trans (hH i)
  have h10 : 0 ≤ ∑ i, H i := sum_nonneg fun i _ => h9 i
  have hl₁ := zero_le17 T₁
  have hl₂ := zero_le17 T₂
  refine ⟨∑ i, H i + fn72 T₁ + fn72 T₂, ?_⟩
  have h11 : Tendsto (fun j : ℕ => Real.exp (η / 2 * j)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop h6)
  filter_upwards [h11.eventually_ge_atTop (∏ i, K i)] with j hj ω α β hα hβ
  refine (ExistsFinImpLeAnd.fn105 h₁ h₂ (H := ∑ i, H i) (fun i n => (h8 i n).mono le_rfl
    (pow_le_pow_left₀ (h9 i) (single_le_sum (fun i _ => h9 i) (mem_univ i)) n)) ω hα hβ).mono ?_ ?_
  · refine (mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]
  · refine (mul_le_mul_of_nonneg_right (pow_le_exp_mul h10 j) (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have hα0 : (0 : ℝ) ≤ α := α.cast_nonneg
    have h14 : (0 : ℝ) ≤ β := β.cast_nonneg
    nlinarith [mul_nonneg h10 hα0, mul_nonneg h10 h14, mul_nonneg hl₁ hj0, mul_nonneg hl₁ h14, mul_nonneg hl₂ hj0,
      mul_nonneg hl₂ hα0]

end CoreLib
