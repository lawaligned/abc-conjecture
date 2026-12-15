import Arithmetic.ExplicitBounds.NSAddCardAdd.Bounded2AndNatDegree
import Arithmetic.V.FieldCharImpAlgOfSize.SumInfinitePlaceMultMulEqFinrankMul
import Arithmetic.ExplicitBounds.LogPlusMulLeLogPlus

noncomputable section
namespace ExplicitBounds2.NSAddCardAdd

open Arithmetic2 Arithmetic2.V
open NumberField Module _root_.AbcStatement2 Height Arithmetic2.V.FieldCharImpAlgOfSize
open Fintype (card)
open Arithmetic2.V.FieldCharImpAlgOfSize.NSEqOne Arithmetic2.V.FieldCharImpAlgOfSize.NSExpSubLe Arithmetic2.V.FieldCharImpAlgOfSize.NSExpDivLe
  Arithmetic2.V.FieldCharImpAlgOfSize.NSNeZeroAnd
open NSDominates.FieldCharImpAlgOfSize (FieldNumberFieldIdeal FieldNumberFieldFintypeImpExists)

private theorem le_and_le_and_le_and_le {d k p c A r3 H N r4 r5 r6 x2 cg x3 x4 cF : ℝ}
    (h19 : 0 ≤ d) (h6 : 0 ≤ k) (hp0 : 0 ≤ p) (hc0 : 0 ≤ c) (h8 : 0 ≤ A) (h9 : 1 ≤ H)
    (h10 : d ≤ H) (h20 : k ≤ H) (h22 : p ≤ H) (h24 : c ≤ H) (h11 : A ≤ H) (h14 : |r3| ≤ H)
    (hN : 1000 * H ^ 5 ≤ N) (h15 : r4 = d * c + d * k * c + 2 * d)
    (h16 : r5 = 6 * d + 4 * A * d + 2 * d * c + 2 * p)
    (h17 : r6 = d * p * c + p + r5 + A * r4 + d * c) (hcU : x2 = r6 + 2 * d)
    (hcg : cg = d * r6 + |r3|) (h18 : x3 = 2 * d ^ 2 + 2 * d + cg + (1 + p))
    (hcM : x4 = 2 * d ^ 2) (hcF : cF = 2 * d ^ 2 * (3 + 2 * A + A * p) + d) :
    r4 ≤ N ∧ r5 ≤ N ∧ x2 ≤ N ∧ cg ≤ N ∧ x3 ≤ N ∧ x4 ≤ N ∧ cF ≤ N := by
  subst h15 h16 h17 hcU hcg h18 hcM hcF
  have : H ≤ H ^ 5 := le_self_pow₀ h9 (by norm_num)
  have : H ^ 2 ≤ H ^ 5 := pow_le_pow_right₀ h9 (by norm_num)
  have : H ^ 3 ≤ H ^ 5 := pow_le_pow_right₀ h9 (by norm_num)
  have : H ^ 4 ≤ H ^ 5 := pow_le_pow_right₀ h9 (by norm_num)
  have hν : d * c + d * k * c + 2 * d ≤ H * H + H * H * H + 2 * H := by gcongr
  have hν' : 6 * d + 4 * A * d + 2 * d * c + 2 * p ≤ 6 * H + 4 * H * H + 2 * H * H + 2 * H := by
    gcongr
  have d4 : d * p * c + p + (6 * d + 4 * A * d + 2 * d * c + 2 * p) +
      A * (d * c + d * k * c + 2 * d) + d * c ≤ H * H * H + H +
      (6 * H + 4 * H * H + 2 * H * H + 2 * H) + H * (H * H + H * H * H + 2 * H) + H * H := by
    gcongr
  have x5 := mul_le_mul h10 d4 (by positivity) (by positivity)
  have hF : d ^ 2 * (3 + 2 * A + A * p) ≤ H ^ 2 * (3 + 2 * H + H * H) := by gcongr
  have h25 : d ^ 2 ≤ H ^ 2 := by gcongr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private theorem div_sub_sum_mul {F φ : Type} [Field F] [Fintype φ] (v : InfinitePlace F)
    (a b : F) (c r : φ → F) {α β γ : ℝ} (ha : v a ≤ Real.exp α) (hb : Real.exp β ≤ v b)
    (hc : ∀ f, v (c f) ≤ Real.exp γ) (hr : ∀ f, v (r f) ≤ 1) :
    v (a / b - ∑ f, c f * r f) ≤ Real.exp (α - β) + card φ * Real.exp γ := by
  have h19 : 0 < v b := (Real.exp_pos β).trans_le hb
  have hab : v (a / b) ≤ Real.exp (α - β) := by
    rw [map_div₀, Real.exp_sub, div_le_div_iff₀ h19 (Real.exp_pos β)]
    exact mul_le_mul ha hb (Real.exp_pos β).le (Real.exp_pos α).le
  have hs : ∀ f, v (c f * r f) ≤ Real.exp γ := fun f => by
    rw [map_mul]; exact (mul_le_of_le_one_right (apply_nonneg _ _) (hr f)).trans (hc f)
  calc v (a / b - ∑ f, c f * r f) ≤ v (a / b) + ∑ f, v (c f * r f) := by
        rw [sub_eq_add_neg]
        refine (v.1.add_le _ _).trans (add_le_add le_rfl ?_)
        rw [AbsoluteValue.map_neg]; exact v.1.sum_le _ _
    _ ≤ Real.exp (α - β) + card φ * Real.exp γ := by
        gcongr
        calc ∑ f, v (c f * r f) ≤ ∑ _f : φ, Real.exp γ := Finset.sum_le_sum fun f _ => hs f
          _ = card φ * Real.exp γ := by simp

set_option maxHeartbeats 400000 in
theorem ne_zero_and_logMax (hP : FieldNumberFieldIdeal) (hCD : FieldNumberFieldFintypeImpExists)
    {ζ φ : Type} [Fintype ζ] [Fintype φ] (d A N : ℕ) (C r3 H : ℝ)
    (h19 : ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : 𝓞 F) (m : ℤ),
      m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ NSFactPrimeField.logMaxOne y ≤ Arithmetic2.logPlus m + r3 * NSFactPrimeField.oneAddLog4 F)
    (h9 : 1 ≤ H) (h10 : (d : ℝ) ≤ H) (h20 : (card ζ : ℝ) ≤ H) (h22 : (card φ : ℝ) ≤ H)
    (h11 : (A : ℝ) ≤ H) (h24 : C ≤ H) (h14 : |r3| ≤ H) (hN : 1000 * H ^ 5 ≤ N) :
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    NSFactPrimeField.oneAddLog4 F ≤ J → (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) →
    (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ NSFactPrimeField.logMaxOne (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f i ∧ NSFactPrimeField.logMaxOne (w f s i) ≤ ν) ∧
      (∀ f, NSFactPrimeField.logMaxOne (y f) ≤ ν' ∧ NSFactPrimeField.logMaxOne (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧
      NSFactPrimeField.logMaxOne U ≤ N * J ∧ M ≠ 0 ∧ NSFactPrimeField.logMaxOne M ≤ N * NSFactPrimeField.oneAddLog4 F ∧ NSFactPrimeField.logMaxOne μ ≤ N * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + subSumInfinitePlace β a b ≤ Arithmetic2.logPlus (Algebra.norm ℤ U) + N * NSFactPrimeField.oneAddLog4 F := by
  classical
  obtain ⟨k, hk⟩ : ∃ x : ℝ, x = Fintype.card ζ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ x : ℝ, x = Fintype.card φ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  obtain ⟨r4, h15⟩ : ∃ x : ℝ, x = d * c + d * k * c + 2 * d := ⟨_, rfl⟩
  obtain ⟨r5, h16⟩ : ∃ x : ℝ, x = 6 * d + 4 * A * d + 2 * d * c + 2 * p := ⟨_, rfl⟩
  obtain ⟨r6, h17⟩ : ∃ x : ℝ, x = d * p * c + p + r5 + A * r4 + d * c := ⟨_, rfl⟩
  obtain ⟨x2, hcU⟩ : ∃ x : ℝ, x = r6 + 2 * d := ⟨_, rfl⟩
  obtain ⟨cg, hcg⟩ : ∃ x : ℝ, x = d * r6 + |r3| := ⟨_, rfl⟩
  obtain ⟨x3, h18⟩ : ∃ x : ℝ, x = 2 * d ^ 2 + 2 * d + cg + (1 + p) := ⟨_, rfl⟩
  obtain ⟨x4, hcM⟩ : ∃ x : ℝ, x = 2 * d ^ 2 := ⟨_, rfl⟩
  obtain ⟨cF, hcF⟩ : ∃ x : ℝ, x = 2 * d ^ 2 * (3 + 2 * A + A * p) + d := ⟨_, rfl⟩
  have h25 : 0 ≤ H := by linarith
  obtain ⟨x5, x6, x7, x8, x9, hNM, hNF⟩ := le_and_le_and_le_and_le (Nat.cast_nonneg d)
    (by rw [hk]; positivity) (by rw [hp]; positivity) (by rw [hc]; exact le_max_right _ _)
    (Nat.cast_nonneg A) h9 h10 (hk ▸ h20) (hp ▸ h22) (by rw [hc]; exact max_le h24 h25) h11 h14
    hN h15 h16 h17 hcU hcg h18 hcM hcF
  clear h9 h20 h22 h11 h24 h14 hN h25
  intro F _ _ hd J z β a b tendstoAtTop hz hβ hzb hza
  subst hd
  have h26 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h27 : (0 : ℝ) < finrank ℚ F := by linarith
  have h28 : 1 ≤ NSFactPrimeField.oneAddLog4 F := one_le_oneAdd3 F
  have hJ1 : 1 ≤ J := h28.trans tendstoAtTop
  have h29 : 0 ≤ J := by linarith
  have hc0 : 0 ≤ c := by rw [hc]; exact le_max_right _ _
  have h30 : C ≤ c := by rw [hc]; exact le_max_left _ _
  have h6 : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have : Nonempty φ := ⟨a v₀⟩
  have hp1 : 1 ≤ p := by rw [hp]; exact_mod_cast Fintype.card_pos
  have h8 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = 2 * finrank ℚ F * NSFactPrimeField.oneAddLog4 F := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x : ℝ, x = finrank ℚ F * c * J := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = B + finrank ℚ F * k * c * J := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = 2 * δ + 2 * A * δ + 2 * B + Real.log (2 * Fintype.card φ) :=
    ⟨_, rfl⟩
  have h33 : 0 ≤ δ := by rw [hδ]; exact mul_nonneg (by positivity) (by linarith)
  have h34 : δ ≤ 2 * finrank ℚ F * J := by
    rw [hδ]; exact mul_le_mul_of_nonneg_left tendstoAtTop (by positivity)
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (mul_nonneg (by positivity) hc0) h29
  have h35 : 0 ≤ T - B := by rw [hT]; ring_nf; positivity
  have h36 : 0 ≤ Real.log (2 * Fintype.card φ) := Real.log_nonneg (by rw [← hp]; linarith)
  have h37 : Real.log (2 * Fintype.card φ) ≤ 2 * p * J := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * Fintype.card φ by rw [← hp]; linarith)
    rw [← hp] at h ⊢
    have := mul_le_mul_of_nonneg_left hJ1 (by linarith : (0 : ℝ) ≤ 2 * p)
    linarith
  have h38 : 0 ≤ Y := by rw [hY]; positivity
  have h39 : ∀ x : F, ht x ≤ c * J →
      ∀ v : InfinitePlace F, v x ≤ Real.exp B ∧ v x⁻¹ ≤ Real.exp B :=
    fun x hx v => by
      have h1 : (finrank ℚ F : ℝ) * ht x ≤ B := by
        rw [hB, mul_assoc]; exact mul_le_mul_of_nonneg_left hx (by positivity)
      exact ⟨(le_exp_finrank_mul v x).trans (Real.exp_le_exp.mpr h1),
        (inv_le_exp_finrank v x).trans (Real.exp_le_exp.mpr h1)⟩
  have h40 : ∀ f, ht (β f) ≤ c * J := fun f => (hβ f).2.trans (mul_le_mul_of_nonneg_right h30 h29)
  have h41 : ∀ f i, ht (z f i) ≤ c * J := fun f i =>
    (hz f i).trans (mul_le_mul_of_nonneg_right h30 h29)
  have h42 : ∀ (v : InfinitePlace F) f, v (β f) ≤ Real.exp B := fun v f => (h39 _ (h40 f) v).1
  have h43 : ∀ (v : InfinitePlace F) f, v (β f)⁻¹ ≤ Real.exp B := fun v f => (h39 _ (h40 f) v).2
  have h44 : ∀ (v : InfinitePlace F) f i, v (z f i) ≤ Real.exp B := fun v f i =>
    (h39 _ (h41 f i) v).1
  have h45 : ∀ f, ∑ i, ht (z f i) ≤ k * (c * J) := fun f => by
    calc ∑ i, ht (z f i) ≤ ∑ _i : ζ, c * J := Finset.sum_le_sum fun i _ => h41 f i
      _ = k * (c * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
  obtain ⟨E, x10, h46, h47, x11⟩ := hCD F φ (fun f => (β f)⁻¹)
  have hEF : (E : F) ≠ 0 := by exact_mod_cast h46.ne'
  have h48 : ∀ x : F, ht x⁻¹ = ht x := fun x => by unfold ht; rw [logHeight₁_inv]
  have h49 : Real.log E ≤ finrank ℚ F * (p * (c * J)) := by
    refine h47.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∑ f, ht (β f)⁻¹ ≤ ∑ _f : φ, c * J :=
          Finset.sum_le_sum fun f _ => by rw [h48]; exact h40 f
      _ = p * (c * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
  have h50 : 0 ≤ Real.log E := Real.log_nonneg (by exact_mod_cast h46)
  choose I hI0 x12 hIm using fun f => none_eq_and_some hCD (z f)
  have h51 : ∀ f, Real.log (Ideal.absNorm (I f)) ≤ finrank ℚ F * (finrank ℚ F * k * c * J) :=
    fun f => by
      calc _ ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z f i) := x12 f
        _ ≤ (finrank ℚ F : ℝ) ^ 2 * (k * (c * J)) :=
            mul_le_mul_of_nonneg_left (h45 f) (by positivity)
        _ = _ := by ring
  have h52 : ∀ f, Real.log (Ideal.absNorm (I f)) / finrank ℚ F ≤ T - B := fun f => by
    rw [div_le_iff₀ h27, hT]; linarith [h51 f]
  choose n' x13 h53 x14 using fun f => ne_zero_and_infinitePlace_exp_sub_mul hP (I f) (hI0 f)
    (fun _ => Real.log (Ideal.absNorm (I f)) / finrank ℚ F)
    (le_of_eq (by rw [sum_infinitePlace_mult_mul_eq_finrank_mul]; field_simp))
  choose m hm0 hm hmN using fun f => hIm f (n' f) (x13 f)
  choose n hnI x15 hnb using fun f => ne_zero_and_infinitePlace_exp_sub_mul hP (I f) (hI0 f)
    (fun v => if a v = f then T else T - B) (by
      calc Real.log (Ideal.absNorm (I f)) ≤ finrank ℚ F * (finrank ℚ F * k * c * J) := h51 f
        _ = ∑ v : InfinitePlace F, (v.mult : ℝ) * (T - B) := by rw [sum_infinitePlace_mult_mul_eq_finrank_mul, hT]; ring
        _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (if a v = f then T else T - B) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by split_ifs <;> linarith)
            (Nat.cast_nonneg _))
  choose mt x16 hmt x17 using fun f => hIm f (n f) (hnI f)
  choose y hyI hy0 hyb using fun f => ne_zero_and_infinitePlace_exp_sub_mul hP (⊤ : Ideal (𝓞 F)) top_ne_bot
    (fun v => if a v = f then Y else 0) (by
      rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
      exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith))
  have h54 : ∀ v : InfinitePlace F, Real.exp (T - δ) ≤ v (n (a v) : F) := fun v => by
    have h := (hnb (a v) v).1; rw [← hδ] at h; simpa using h
  have h55 : ∀ (v : InfinitePlace F) f, v (n f : F) ≤ Real.exp (T + δ) := fun v f => by
    have h := (hnb f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    split_ifs <;> linarith
  have h56 : ∀ (v : InfinitePlace F) f, a v ≠ f → v (n f : F) ≤ Real.exp (T - B + δ) :=
      fun v f hf => by
    have h := (hnb f v).2; rw [← hδ] at h; simpa [hf] using h
  have h57 : ∀ v : InfinitePlace F, Real.exp (Y - δ) ≤ v (y (a v) : F) := fun v => by
    have h := (hyb (a v) v).1; rw [← hδ] at h; simpa using h
  have h58 : ∀ (v : InfinitePlace F) f, v (y f : F) ≤ Real.exp (Y + δ) := fun v f => by
    have h := (hyb f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    split_ifs <;> linarith
  have h59 : ∀ (v : InfinitePlace F) f, f ≠ a v → v (y f : F) ≤ Real.exp δ := fun v f hf => by
    have h := (hyb f v).2; rw [← hδ] at h; simpa [Ne.symm hf] using h
  have h60 : ∀ (v : InfinitePlace F) f, v (n' f : F) ≤ Real.exp (T - B + δ) := fun v f => by
    have h := (x14 f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    linarith [h52 f]
  obtain ⟨Θ, hΘ⟩ : ∃ x : F, x = ∑ f, (y f : F) * (n f : F) ^ A / β f := ⟨_, rfl⟩
  have h61 : ∀ v : InfinitePlace F, 0 < v Θ ∧
      Y - δ + A * (T - δ) - Real.log 2 ≤ Real.log (v Θ) + Real.log (v (β (a v))) := fun v => by
    rw [hΘ]
    exact zero_lt_sum_mul A (fun f => (y f : F)) (fun f => (n f : F)) β v (a v) Y T δ B
      (fun f => (hβ f).1)
      (h57 v) (h54 v) (fun f hf => h59 v f hf) (h55 v) (fun f => h42 v f)
      (fun f => h43 v f) hY
  have h62 : Θ ≠ 0 := fun h => by
    have h1 := (h61 v₀).1; rw [h, map_zero] at h1; exact lt_irrefl _ h1
  have hp0 : (0 : ℝ) < p := by linarith
  have h63 : ∀ v : InfinitePlace F,
      v Θ ≤ Real.exp (Real.log p + (Y + δ) + A * (T + δ) + B) := fun v => by
    rw [hΘ]
    calc v (∑ f, (y f : F) * (n f : F) ^ A / β f) ≤ ∑ f, v ((y f : F) * (n f : F) ^ A / β f) :=
          v.1.sum_le _ _
      _ ≤ ∑ _f : φ, Real.exp (Y + δ) * Real.exp (T + δ) ^ A * Real.exp B :=
          Finset.sum_le_sum fun f _ => by
          rw [map_div₀, map_mul, map_pow, div_eq_mul_inv, ← map_inv₀]
          exact mul_le_mul (mul_le_mul (h58 v f) (pow_le_pow_left₀ (apply_nonneg _ _) (h55 v f) A)
            (pow_nonneg (apply_nonneg _ _) _) (Real.exp_pos _).le) (h43 v f) (apply_nonneg _ _)
            (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hp]
          simp only [Real.exp_add, Real.exp_log hp0, Real.exp_nat_mul]
          ring
  have h64 : ∀ v : InfinitePlace F,
      Real.exp (Y - δ + A * (T - δ) - Real.log 2 - B) ≤ v Θ := fun v => by
    have h := (h61 v).2
    have h2 : Real.log (v (β (a v))) ≤ B := by
      rw [Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr (hβ (a v)).1)]; exact h42 v (a v)
    rw [← Real.exp_log (h61 v).1]
    exact Real.exp_le_exp.mpr (by linarith)
  have h65 : ∀ f, (x10 f : F) = E * (β f)⁻¹ := fun f => (x11 f).1
  obtain ⟨L₀, h66⟩ : ∃ x : 𝓞 F, x = ∑ f, y f * n f ^ A * x10 f := ⟨_, rfl⟩
  have h67 : (L₀ : F) = E * Θ := by
    rw [h66, hΘ, Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    linear_combination (y f : F) * (n f : F) ^ A * h65 f
  obtain ⟨x18, h68⟩ : ∃ x : φ → 𝓞 F, x = fun f => n' f ^ A * x10 f := ⟨_, rfl⟩
  have h69 : ∀ f, (x18 f : F) = E * (n' f : F) ^ A / β f := fun f => by
    rw [h68]; push_cast
    linear_combination (n' f : F) ^ A * h65 f
  have h70 : (L₀ : F) ≠ 0 := by rw [h67]; exact mul_ne_zero hEF h62
  have h71 : L₀ ≠ 0 := fun h => h70 (by rw [h]; simp)
  obtain ⟨eq62, h72, h73, x19⟩ := zero_lt_and_mul_of_exists_ideal L₀ x18 h71
  have h74 : (1 : ℝ) ≤ Ideal.absNorm eq62 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact h72)
  obtain ⟨x20, htU⟩ : ∃ x : ℝ, x = Real.log (Ideal.absNorm eq62) / finrank ℚ F := ⟨_, rfl⟩
  have h75 : (finrank ℚ F : ℝ) * x20 = Real.log (Ideal.absNorm eq62) := by rw [htU]; field_simp
  have h76 : 0 ≤ x20 := by rw [htU]; exact div_nonneg (Real.log_nonneg h74) h27.le
  obtain ⟨U, x21, h77, x22⟩ := ne_zero_and_infinitePlace_exp_sub_mul hP eq62 h72 (fun _ => x20)
    (le_of_eq (by rw [sum_infinitePlace_mult_mul_eq_finrank_mul, h75]))
  obtain ⟨M, g, μ, h78, hMN, hrel⟩ := x19 U x21 h77
  have h79 : ∀ v : InfinitePlace F, v (U : F) ≤ Real.exp (x20 + δ) := fun v => by
    have h := (x22 v).2; rw [← hδ] at h; exact h
  have h81 : ∀ v : InfinitePlace F, Real.exp (x20 - δ) ≤ v (U : F) := fun v => by
    have h := (x22 v).1; rw [← hδ] at h; exact h
  have h82 : (U : F) ≠ 0 := by exact_mod_cast h77
  have h83 : ∀ v : InfinitePlace F, 0 < v (U : F) := fun v => InfinitePlace.pos_iff.mpr h82
  have h84 := logPlus_norm_eq_sum_infinitePlace_mult_mul h77
  have h85 : Real.log (Ideal.absNorm eq62) - finrank ℚ F * δ ≤ Arithmetic2.logPlus (Algebra.norm ℤ U) := by
    rw [h84]
    calc Real.log (Ideal.absNorm eq62) - finrank ℚ F * δ =
          ∑ v : InfinitePlace F, (v.mult : ℝ) * (x20 - δ) := by
          rw [sum_infinitePlace_mult_mul_eq_finrank_mul, mul_sub, h75]
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          ((Real.le_log_iff_exp_le (h83 v)).mpr (h81 v)) (Nat.cast_nonneg _)
  have h86 : Arithmetic2.logPlus (Algebra.norm ℤ U) ≤ Real.log (Ideal.absNorm eq62) + finrank ℚ F * δ := by
    rw [h84]
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (x20 + δ) := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (h83 v)).mpr (h79 v))
            (Nat.cast_nonneg _)
      _ = _ := by rw [sum_infinitePlace_mult_mul_eq_finrank_mul, mul_add, h75]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast h78
  have h87 : ∀ q : ℕ, 0 < q → Arithmetic2.logPlus (q : ℤ) = Real.log q := fun q hq => by
    unfold Arithmetic2.logPlus
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hq)]
  have h88 : Real.log M ≤ finrank ℚ F * δ := by
    have h1 : Real.log M + Real.log (Ideal.absNorm eq62) = Arithmetic2.logPlus (Algebra.norm ℤ U) := by
      rw [← Real.log_mul (by linarith) (by linarith), ← log_absNorm_span_eq h77]
      congr 1; exact_mod_cast hMN
    linarith
  have h89 : NSFactPrimeField.logMaxOne (M : 𝓞 F) = Real.log M := by
    rw [← Int.cast_natCast, logMax_eq_logPlus, h87 M h78]
  obtain ⟨m', hm'⟩ : ∃ x : ℤ, x = (Ideal.absNorm (Ideal.span {L₀}) : ℤ) := ⟨_, rfl⟩
  have h90 : Ideal.absNorm (Ideal.span {L₀}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact h71
  have h91 : m' ≠ 0 := by rw [hm']; exact_mod_cast h90
  choose g' x23 x24 using fun f => h19 F rfl (g f) m' h91
  choose field13 x25 using x23
  obtain ⟨x26, x27⟩ : L₀ ∣ (m' : 𝓞 F) := by
    rw [hm', Int.cast_natCast]; exact Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)
  obtain ⟨μ', hμ'⟩ : ∃ x : 𝓞 F, x = μ + x26 * ∑ f, field13 f * x18 f := ⟨_, rfl⟩
  have h92 : (M : 𝓞 F) * L₀ = U * (∑ f, g' f * x18 f + μ' * L₀) := by
    have hsum : ∑ f, g f * x18 f = ∑ f, g' f * x18 f + (m' : 𝓞 F) * ∑ f, field13 f * x18 f := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      linear_combination x18 f * x25 f
    rw [hμ']
    linear_combination hrel + U * hsum + U * (∑ f, field13 f * x18 f) * x27
  have h93 : (M : F) * L₀ = U * (∑ f, (g' f : F) * x18 f + μ' * L₀) := by exact_mod_cast h92
  have h94 : Real.log p ≤ p * J := by
    have h := Real.log_le_sub_one_of_pos hp0
    have := mul_le_mul_of_nonneg_left hJ1 hp0.le
    linarith
  have h95 : 0 ≤ T + δ := by linarith
  have h96 : 0 ≤ Y + δ := by linarith
  have h97 : (A : ℝ) * δ ≤ A * (2 * finrank ℚ F * J) := mul_le_mul_of_nonneg_left h34 h8
  have h98 : T + δ ≤ r4 * J := by rw [h15, hT, hB]; linarith [h34]
  have h99 : Y + δ ≤ r5 * J := by rw [h16, hY, hB]; linarith [h34, h97, h37]
  obtain ⟨x28, h100⟩ :
      ∃ x : ℝ, x = Real.log E + (Real.log p + (Y + δ) + A * (T + δ) + B) := ⟨_, rfl⟩
  have h101 : x28 ≤ r6 * J := by
    have h1 : (A : ℝ) * (T + δ) ≤ A * (r4 * J) := mul_le_mul_of_nonneg_left h98 h8
    rw [h100, h17]; linarith [h49, h94, h99, h1, hB]
  have h102 : 0 ≤ x28 := by
    have := mul_nonneg h8 h95; rw [h100]; linarith [Real.log_nonneg hp1]
  have h103 : ∀ v : InfinitePlace F, v (E : F) ≤ Real.exp (Real.log E) := fun v => by
    have h := le_exp_logMax2 v ((E : ℤ) : 𝓞 F)
    rw [logMax_eq_logPlus, h87 E h46] at h
    simpa using h
  have h104 : NSFactPrimeField.logMaxOne L₀ ≤ x28 := logMax_le7 L₀ h102 fun v => by
    rw [h67, map_mul, h100, Real.exp_add]
    exact mul_le_mul (h103 v) (h63 v) (apply_nonneg _ _) (Real.exp_pos _).le
  have h105 : Real.log (Ideal.absNorm (Ideal.span {L₀})) ≤ finrank ℚ F * x28 := by
    rw [log_absNorm_span_eq h71]
    exact (logPlus_norm_le_finrank_mul_logMax L₀).trans (mul_le_mul_of_nonneg_left h104 h27.le)
  have h106 : x20 ≤ x28 := by
    have h1 : Ideal.absNorm eq62 ≤ Ideal.absNorm (Ideal.span {L₀}) :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero h90)
        ⟨Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ x18)),
          by rw [← h73, mul_comm]⟩
    have h2 : Real.log (Ideal.absNorm eq62) ≤ Real.log (Ideal.absNorm (Ideal.span {L₀})) :=
      Real.log_le_log (by linarith) (by exact_mod_cast h1)
    rw [htU, div_le_iff₀ h27]; linarith
  have h107 : NSFactPrimeField.logMaxOne U ≤ x2 * J := by
    have h := logMax_le7 U (by linarith : 0 ≤ x28 + δ) fun v =>
      (h79 v).trans (Real.exp_le_exp.mpr (by linarith))
    rw [hcU]; linarith [h101, h34]
  have h108 : Arithmetic2.logPlus m' = Real.log (Ideal.absNorm (Ideal.span {L₀})) := by
    rw [hm']; exact h87 _ (Nat.pos_of_ne_zero h90)
  have h109 : ∀ f, NSFactPrimeField.logMaxOne (g' f) ≤ cg * J := fun f => by
    have h1 := x24 f
    have h2 : r3 * NSFactPrimeField.oneAddLog4 F ≤ |r3| * J :=
      (mul_le_mul_of_nonneg_right (le_abs_self r3) (by linarith)).trans
      (mul_le_mul_of_nonneg_left tendstoAtTop (abs_nonneg _))
    have h3 : (finrank ℚ F : ℝ) * x28 ≤ finrank ℚ F * (r6 * J) :=
      mul_le_mul_of_nonneg_left h101 h27.le
    rw [h108] at h1; rw [hcg]; linarith [h105]
  have h110 : 0 ≤ cg * J := (zero_le_logMax4 (g' (a v₀))).trans (h109 (a v₀))
  have h111 : ∀ (v : InfinitePlace F) f, v ((x18 f : F) / L₀) ≤ 1 := fun v f => by
    have x29 := (hβ f).1
    rw [h69, h67]
    have e : E * (n' f : F) ^ A / β f / (E * Θ) = (n' f : F) ^ A * (β f)⁻¹ * Θ⁻¹ := by field_simp
    rw [e, map_mul, map_mul, map_pow, map_inv₀, map_inv₀]
    have h1 : v (n' f : F) ^ A ≤ Real.exp (A * (T - B + δ)) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (apply_nonneg _ _) (h60 v f) A
    have h2 : (v (β f))⁻¹ ≤ Real.exp B := by rw [← map_inv₀]; exact h43 v f
    have h3 : (v Θ)⁻¹ ≤ Real.exp (-(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
      rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (h64 v)
    have h4 : A * (T - B + δ) + B + -(Y - δ + A * (T - δ) - Real.log 2 - B) ≤ 0 := by
      have h112 : Real.log 2 ≤ Real.log (2 * Fintype.card φ) :=
        Real.log_le_log two_pos (by rw [← hp]; linarith)
      have hAB : 0 ≤ (A : ℝ) * B := mul_nonneg h8 hB0
      rw [hY]; linarith
    calc v (n' f : F) ^ A * (v (β f))⁻¹ * (v Θ)⁻¹ ≤
          Real.exp (A * (T - B + δ)) * Real.exp B *
            Real.exp (-(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
          gcongr
      _ = Real.exp (A * (T - B + δ) + B + -(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr h4
  have h113 : (μ' : F) = (M : F) / U - ∑ f, (g' f : F) * ((x18 f : F) / L₀) := by
    have e : ∑ f, (g' f : F) * ((x18 f : F) / L₀) = (∑ f, (g' f : F) * x18 f) / L₀ := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun f _ => (mul_div_assoc _ _ _).symm
    rw [e]; field_simp; linear_combination -h93
  have h114 : ∀ v : InfinitePlace F, v (M : F) ≤ Real.exp (finrank ℚ F * δ) := fun v => by
    have h := le_exp_logMax2 v (M : 𝓞 F)
    rw [h89] at h
    have h' : v (M : F) ≤ Real.exp (Real.log M) := by simpa using h
    exact h'.trans (Real.exp_le_exp.mpr h88)
  have h115 : (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J + (1 + p) * J =
      x3 * J := by
    rw [h18]; ring
  have h116 : ∀ v : InfinitePlace F, v (μ' : F) ≤ Real.exp (x3 * J) := fun v => by
    obtain ⟨Q, hQ⟩ : ∃ x : ℝ, x = (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := ⟨_, rfl⟩
    have h117 : 0 ≤ Q := by rw [hQ]; positivity
    have h118 : (finrank ℚ F : ℝ) * δ - (x20 - δ) ≤ Q := by
      have := mul_le_mul_of_nonneg_left h34 h27.le; rw [hQ]; linarith
    have hp' : 1 + p ≤ Real.exp ((1 + p) * J) :=
      (by linarith [Real.add_one_le_exp p] : 1 + p ≤ Real.exp p).trans (Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left hJ1 (by linarith : (0 : ℝ) ≤ 1 + p); linarith))
    have e1 : Real.exp (finrank ℚ F * δ - (x20 - δ)) ≤ Real.exp (Q + cg * J) :=
      Real.exp_le_exp.mpr (by linarith)
    have e2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : cg * J ≤ Q + cg * J))
      hp0.le
    calc v (μ' : F) ≤ Real.exp (finrank ℚ F * δ - (x20 - δ)) + p * Real.exp (cg * J) := by
          rw [h113, hp]
          exact div_sub_sum_mul v _ _ _ _ (h114 v) (h81 v)
            (fun f => (le_exp_logMax2 v (g' f)).trans (Real.exp_le_exp.mpr (h109 f))) (h111 v)
      _ ≤ (1 + p) * Real.exp (Q + cg * J) := by linarith
      _ ≤ Real.exp ((1 + p) * J) * Real.exp (Q + cg * J) :=
          mul_le_mul_of_nonneg_right hp' (Real.exp_pos _).le
      _ = Real.exp (x3 * J) := by rw [← Real.exp_add, ← h115, hQ]; congr 1; ring
  have h119 : 0 ≤ x3 * J := by
    rw [← h115]
    have : 0 ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by positivity
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + p) h29
    linarith
  have h121 : ∀ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      finrank ℚ F * δ := fun f => by
    have h122 : (n' f : F) ≠ 0 := by exact_mod_cast h53 f
    have h123 : Ideal.absNorm (Ideal.span {n' f}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact h53 f
    have h124 : Ideal.absNorm (Ideal.span (Set.range (m f))) ≠ 0 := fun h =>
      h123 (by rw [← hmN f, h, zero_mul])
    have h125 : Ideal.absNorm (I f) ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI0 f
    have h1 : Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) +
        Real.log (Ideal.absNorm (I f)) =
        Arithmetic2.logPlus (Algebra.norm ℤ (n' f)) := by
      rw [← Real.log_mul (by exact_mod_cast h124) (by exact_mod_cast h125),
        ← log_absNorm_span_eq (h53 f)]
      congr 1; exact_mod_cast hmN f
    have h2 : Arithmetic2.logPlus (Algebra.norm ℤ (n' f)) ≤
        Real.log (Ideal.absNorm (I f)) + finrank ℚ F * δ := by
      rw [logPlus_norm_eq_sum_infinitePlace_mult_mul (h53 f)]
      calc _ ≤ ∑ v : InfinitePlace F,
            (v.mult : ℝ) * (Real.log (Ideal.absNorm (I f)) / finrank ℚ F + δ) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
              ((Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr h122)).mpr
                (by have h := (x14 f v).2; rw [← hδ] at h; exact h)) (Nat.cast_nonneg _)
        _ = _ := by rw [sum_infinitePlace_mult_mul_eq_finrank_mul, mul_add]; congr 1; field_simp
    linarith
  have hfin := sum_infinitePlace_mult_mul_log_add_log A z β a b hzb (fun f => (hβ f).1) Θ E h62 hEF n' h53 m hm0 hm
    L₀ x18 h67 h69 eq62 h73
  have hinf : (finrank ℚ F : ℝ) * (Y - δ + A * (T - δ) - Real.log 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v Θ) + Real.log (v (β (a v)))) := by
    rw [← sum_infinitePlace_mult_mul_eq_finrank_mul]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h61 v).2 (Nat.cast_nonneg _)
  have x30 : (A : ℝ) * ∑ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      A * (p * (finrank ℚ F * δ)) := by
    apply mul_le_mul_of_nonneg_left _ h8
    calc _ ≤ ∑ _f : φ, (finrank ℚ F : ℝ) * δ := Finset.sum_le_sum fun f _ => h121 f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
  have x31 : 3 * (finrank ℚ F : ℝ) * δ + 2 * A * finrank ℚ F * δ + A * (p * (finrank ℚ F * δ)) +
      finrank ℚ F * Real.log 2 ≤ N * NSFactPrimeField.oneAddLog4 F := by
    have h1 : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F * NSFactPrimeField.oneAddLog4 F :=
      mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos two_pos).trans (by linarith))
        h27.le
    have h2 : cF * NSFactPrimeField.oneAddLog4 F ≤ N * NSFactPrimeField.oneAddLog4 F := mul_le_mul_of_nonneg_right hNF (by linarith)
    rw [hcF] at h2; rw [hδ]; linarith [h1, h2]
  refine ⟨fun f s => cond s (n f) (n' f), fun f s i => cond s (mt f (some i)) (m f (some i)),
    y, g', U,
    (M : 𝓞 F), μ', T + δ, Y + δ, ?_, ?_, h98.trans (mul_le_mul_of_nonneg_right x5 h29),
    h99.trans (mul_le_mul_of_nonneg_right x6 h29), h77,
    h107.trans (mul_le_mul_of_nonneg_right x7 h29),
    ?_, ?_, (logMax_le7 μ' h119 h116).trans (mul_le_mul_of_nonneg_right x9 h29),
    ?_, ?_, ?_⟩
  · intro f s
    cases s <;> simp only [Bool.cond_false, Bool.cond_true]
    · refine ⟨h53 f, ?_, fun i => ⟨hm f i, ?_⟩⟩
      · exact logMax_le7 _ h95 fun v =>
          (h60 v f).trans (Real.exp_le_exp.mpr (by linarith))
      · exact logMax_le7 _ h95 fun v => by
          rw [hm f i, map_mul]
          calc v (n' f : F) * v (z f i) ≤ Real.exp (T - B + δ) * Real.exp B :=
                mul_le_mul (h60 v f) (h44 v f i) (apply_nonneg _ _) (Real.exp_pos _).le
            _ = Real.exp (T + δ) := by rw [← Real.exp_add]; congr 1; ring
    · refine ⟨x15 f, ?_, fun i => ⟨hmt f i, ?_⟩⟩
      · exact logMax_le7 _ h95 fun v => h55 v f
      · exact logMax_le7 _ h95 fun v => by
          rw [hmt f i, map_mul]
          by_cases hav : a v = f
          · calc v (n f : F) * v (z f i) ≤ Real.exp (T + δ) * 1 :=
                  mul_le_mul (h55 v f) (by rw [← hav]; exact hza v i) (apply_nonneg _ _)
                    (Real.exp_pos _).le
              _ = _ := mul_one _
          · calc v (n f : F) * v (z f i) ≤ Real.exp (T - B + δ) * Real.exp B :=
                  mul_le_mul (h56 v f hav) (h44 v f i) (apply_nonneg _ _) (Real.exp_pos _).le
              _ = Real.exp (T + δ) := by rw [← Real.exp_add]; congr 1; ring
  · intro f
    exact ⟨logMax_le7 _ h96 fun v => h58 v f,
      (h109 f).trans (mul_le_mul_of_nonneg_right x8 h29)⟩
  · exact_mod_cast h78.ne'
  · rw [h89]
    calc Real.log M ≤ finrank ℚ F * δ := h88
      _ = x4 * NSFactPrimeField.oneAddLog4 F := by rw [hcM, hδ]; ring
      _ ≤ N * NSFactPrimeField.oneAddLog4 F := mul_le_mul_of_nonneg_right hNM (by linarith)
  · simp only [Bool.cond_true]; rw [← hΘ]; exact h62
  · simp only [Bool.cond_true, Bool.cond_false]
    rw [← hΘ]
    have h := h93
    rw [h67] at h
    simp only [h69] at h
    have hs : ∑ f, (g' f : F) * (E * (n' f : F) ^ A / β f) =
        E * ∑ f, (g' f : F) * (n' f : F) ^ A / β f := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
    rw [hs] at h
    push_cast
    apply mul_left_cancel₀ hEF
    linear_combination h
  · linarith [hfin, hinf, x30, h85, x31]

end ExplicitBounds2.NSAddCardAdd
