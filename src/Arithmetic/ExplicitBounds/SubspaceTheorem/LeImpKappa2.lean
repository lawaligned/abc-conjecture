import Arithmetic.ExplicitBounds.SubspaceTheorem.NeZeroLogPlus
import Arithmetic.ExplicitBounds.SubspaceTheorem.FieldNumber17

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
open Arithmetic2 Arithmetic2.Roth2 Arithmetic2.Roth2.Subspace2
open _root_.NumberField Arithmetic2


section Field
variable {F : Type} [Field F] [NumberField F]

theorem prod_mem_le_prod_mem {ι : Type*} (s : Finset ι) (f : ι → F) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))

theorem det_le_factorial_mul_pow2 {m : ℕ} (M : Matrix (Fin m) (Fin m) F) (E : ℝ)
    (hE : ∀ i j, house (M i j) ≤ E) :
    house M.det ≤ m.factorial * E ^ m := by
  rw [Matrix.det_apply']
  calc house (∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin m), house (((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i) :=
        house_sum_le_sum_house _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), E ^ m := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hε : house ((Equiv.Perm.sign σ : ℤ) : F) = 1 := by
          rw [house_intCast]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        calc house (((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i)
            ≤ house ((Equiv.Perm.sign σ : ℤ) : F) * house (∏ i, M (σ i) i) := house_mul_le _ _
          _ ≤ ∏ i, house (M (σ i) i) := by rw [hε, one_mul]; exact prod_mem_le_prod_mem _ _
          _ ≤ ∏ _i : Fin m, E := Finset.prod_le_prod₀ (fun i _ => house_nonneg _) fun i _ => hE _ _
          _ = E ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = m.factorial * E ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem eq_gt5 {N : ℕ} (y : Fin (N - 1) → Fin N → 𝓞 F) (j : Fin N) :
    ((fn28 y j : 𝓞 F) : F) = fn28 (fun b i => ((y b i : 𝓞 F) : F)) j := by
  simp only [fn28, RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow, map_neg, map_one,
      RingHom.map_det]
  rfl

theorem le_sub_one_factorial_mul_pow_sub {N : ℕ} (y : Fin (N - 1) → Fin N → F) (E : ℝ) (hE : ∀ b i, house (y b i) ≤ E)
    (j : Fin N) : house (fn28 y j) ≤ (N - 1).factorial * E ^ (N - 1) := by
  have h1 : house ((-1 : F) ^ (j : ℕ)) = 1 := by
    have : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
    rw [house_pow, this, one_pow]
  unfold fn28
  calc house ((-1 : F) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (oneLtOne j i)))
      ≤ house ((-1 : F) ^ (j : ℕ)) *
          house (Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (oneLtOne j i))) :=
              house_mul_le _ _
    _ = house (Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (oneLtOne j i))) := by
      rw [h1, one_mul]
    _ ≤ _ := det_le_factorial_mul_pow2 _ E fun b i => hE b _

end Field

theorem leImp_kappa27 (hMN : FieldLeImp) (f3 : FieldNumberFieldLe2) (hP : FieldNumberFieldFinrank32) :
    LeImpField11 kappa27 := by
  intro N q d t u hN F _ _ hd B y hy J x2 tendstoAtTop ξ hξ x3 h6
  obtain ⟨h8, -, -, -, hint, -, x4, -⟩ := fieldNumber30
  have hcoe : ∀ j, ((fn28 y j : 𝓞 F) : F) = fn28 (fun b i => ((y b i : 𝓞 F) : F)) j := eq_gt5 y
  obtain ⟨μ, hμ, h9⟩ := hMN N F hN (fun b i => ((y b i : 𝓞 F) : F)) hy ξ hξ x3
  obtain ⟨X, hX⟩ : ∃ X : Fin N → F, X = fn28 (fun b i => ((y b i : 𝓞 F) : F)) := ⟨_, rfl⟩
  rw [← hX] at h9
  have h10 : ∀ j, ((fn28 y j : 𝓞 F) : F) = X j := fun j => by rw [hcoe, hX]
  have h11 : X = μ • ξ := funext fun j => by simp [h9 j]
  have h14 : X ≠ 0 := by rw [h11]; exact smul_ne_zero hμ hξ
  have h15 : affineHeight2 X = affineHeight2 ξ := by rw [h11]; exact h8 F N ξ μ hμ
  obtain ⟨j₁, j₂, hj, hX1, h16⟩ := f3 N F hN X h14
  have h17 : fn28 y j₁ ≠ 0 := fun h => hX1 (by simpa [h] using (h10 j₁).symm)
  obtain ⟨a, cc, g, s₀, t₀, M₀, x5, x6, x7, h18, hr1, x8, x9, hcc, h19, hg, hnorm⟩ :=
    hP d F hd (fn28 y j₁) (fn28 y j₂) h17
  have h20 : (![((fn28 y j₁ : 𝓞 F) : F), ((fn28 y j₂ : 𝓞 F) : F)] : Fin 2 → F) = ![X j₁, X j₂] := by
    rw [h10, h10]
  obtain ⟨H, hH⟩ : ∃ H, H = affineHeight2 (![X j₁, X j₂] : Fin 2 → F) := ⟨_, rfl⟩
  rw [h20, ← hH] at h19 hnorm
  rw [← hH] at h16
  obtain ⟨S, hS⟩ : ∃ S, S = kappa3MulOne F d := ⟨_, rfl⟩
  rw [← hS] at h19 hnorm hg h18
  have h22 : 0 < d := by rw [← hd]; exact Module.finrank_pos
  have h24 : (1 : ℝ) ≤ d := by exact_mod_cast h22
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := (x4 F 0 0 (fun _ _ => 0) ∅).1
  have arg45 : 0 ≤ Real.log (maxOneISup B) := Real.log_nonneg (le_max_left _ _)
  have h25 : 1 ≤ oneAddLog B := by unfold oneAddLog; linarith
  have hA : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
  have hU : (1 : ℝ) ≤ (u : ℝ) + 1 := by have : (0 : ℝ) ≤ u := Nat.cast_nonneg u; linarith
  have hS0 : 0 ≤ S := by
    rw [hS]; unfold kappa3MulOne; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h26 : S ≤ 16 * ((d : ℝ) + 1) ^ 2 * oneAddLog B := by
    rw [hS]; unfold kappa3MulOne kappa3 oneAddLog; push_cast
    have h0 : (0 : ℝ) ≤ 16 * ((d : ℝ) + 1) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left
      (show 1 + Real.log |(discr F : ℝ)| ≤ 1 + Real.log |(discr F : ℝ)| + Real.log
          (maxOneISup B) by linarith) h0
    linarith
  have hc : ((kappa27 N q d t u : ℕ) : ℝ) =
      2 * (N.factorial : ℝ) + 64 * (((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N) := by
    unfold kappa27; push_cast; ring
  rw [hc] at tendstoAtTop
  obtain ⟨P, hP'⟩ : ∃ P : ℝ, P = ((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N := ⟨_, rfl⟩
  rw [← hP'] at tendstoAtTop
  have hfac : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have h27 : ((d : ℝ) + 1) ^ 2 ≤ P := by
    rw [hP']
    have h1 : ((d : ℝ) + 1) ^ 2 * 1 ≤ ((d : ℝ) + 1) ^ 2 * (((d : ℝ) + 1) * (((u : ℝ) + 1) * N)) :=
      mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hA
        (one_le_mul_of_one_le_of_one_le hU (by linarith))) (by positivity)
    calc ((d : ℝ) + 1) ^ 2 = ((d : ℝ) + 1) ^ 2 * 1 := (mul_one _).symm
      _ ≤ _ := h1
      _ = _ := by ring
  have hP0 : 0 ≤ P := le_trans (by positivity) h27
  have h28 : 0 < J := by
    have h1 := mul_le_mul (show (2 : ℝ) ≤ 2 * N.factorial + 64 * P by linarith) h25 (by norm_num)
        (by linarith)
    linarith
  have hm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have h29 : (d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ P := by
    rw [hP']
    have h1 : (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) ^ 3 :=
      calc (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    have h2 : ((u : ℝ) + 1) * ((N : ℝ) - 1) ≤ ((u : ℝ) + 1) * N :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc _ ≤ ((d : ℝ) + 1) ^ 3 * (((u : ℝ) + 1) * N) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have h30 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ J := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤
        4 * d * (16 * ((d : ℝ) + 1) ^ 2 * oneAddLog B) * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      gcongr
    have h2 : 4 * (d : ℝ) * (16 * ((d : ℝ) + 1) ^ 2 * oneAddLog B) * (((u : ℝ) + 1) * ((N : ℝ) - 1)) =
        64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) * oneAddLog B := by ring
    have h3 : 64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) * oneAddLog B ≤
        64 * P * oneAddLog B := by gcongr
    have h4 : 0 ≤ 2 * (N.factorial : ℝ) * oneAddLog B := by positivity
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (1 + 1 / (8 * (N : ℝ))) * J := ⟨_, rfl⟩
  have h33 : 0 ≤ Y := by rw [hY]; exact mul_nonneg (by positivity) h28.le
  obtain ⟨x10, h34⟩ : ∃ x10 : ℝ, x10 = Real.log ((N - 1).factorial : ℝ) + ((N - 1 : ℕ) : ℝ) * Y :=
      ⟨_, rfl⟩
  have h35 : (1 : ℝ) ≤ ((N - 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have h36 : 0 ≤ x10 := by
    rw [h34]; exact add_nonneg (Real.log_nonneg h35) (mul_nonneg (Nat.cast_nonneg _) h33)
  have h37 : ∀ b i, house (((y b i : 𝓞 F) : F)) ≤ Real.exp Y := fun b i => by
    have h1 := x2 b i
    rw [← hY] at h1
    unfold NSFactPrimeField.logMaxOne at h1
    calc house (((y b i : 𝓞 F) : F)) ≤ max 1 (house (((y b i : 𝓞 F) : F))) := le_max_right _ _
      _ = Real.exp (Real.log (max 1 (house (((y b i : 𝓞 F) : F))))) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
      _ ≤ Real.exp Y := Real.exp_le_exp.2 h1
  have h38 : ∀ j, house (X j) ≤ Real.exp x10 := fun j => by
    rw [hX]
    refine (le_sub_one_factorial_mul_pow_sub _ _ h37 j).trans (le_of_eq ?_)
    rw [h34, Real.exp_add, Real.exp_log (by linarith), ← Real.exp_nat_mul]
  have hlh : ∀ j, NSFactPrimeField.logMaxOne (fn28 y j) ≤ x10 := fun j => by
    unfold NSFactPrimeField.logMaxOne
    rw [h10]
    calc Real.log (max 1 (house (X j))) ≤ Real.log (max 1 (Real.exp x10)) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (h38 j))
      _ = x10 := by rw [max_eq_right (Real.one_le_exp h36), Real.log_exp]
  have h39 : H ≤ x10 := by
    rw [hH]
    refine hint F 2 _ x10 (fun h => hX1 (by simpa using congrFun h 0)) ?_ ?_
    · intro k
      fin_cases k
      · show IsIntegral ℤ (X j₁)
        exact h10 j₁ ▸ RingOfIntegers.isIntegral_coe (fn28 y j₁)
      · show IsIntegral ℤ (X j₂)
        exact h10 j₂ ▸ RingOfIntegers.isIntegral_coe (fn28 y j₂)
    · intro k
      fin_cases k
      · exact h38 j₁
      · exact h38 j₂
  have E2 : x10 + S ≤ N * J := by
    have h1 : Real.log ((N - 1).factorial : ℝ) ≤ N.factorial := by
      have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h35)
      have h2 : ((N - 1).factorial : ℝ) ≤ N.factorial := by
        exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
      linarith
    have h2 : ((N - 1 : ℕ) : ℝ) * Y ≤ ((N : ℝ) - 7 / 8) * J := by
      rw [hY, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have h3 : ((N : ℝ) - 1) * (1 + 1 / (8 * (N : ℝ))) ≤ (N : ℝ) - 7 / 8 := by
        have h4 : ((N : ℝ) - 1) / (8 * N) ≤ 1 / 8 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have h5 : ((N : ℝ) - 1) * (1 + 1 / (8 * (N : ℝ))) =
            (N : ℝ) - 1 + ((N : ℝ) - 1) / (8 * N) := by
          rw [mul_add, mul_one, mul_one_div]
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 h28.le
    have h3 : (N.factorial : ℝ) + 16 * ((d : ℝ) + 1) ^ 2 * oneAddLog B ≤ 7 / 8 * J := by
      have h4 : (N.factorial : ℝ) ≤ N.factorial * oneAddLog B :=
          le_mul_of_one_le_right (by positivity) h25
      have h5 : 16 * ((d : ℝ) + 1) ^ 2 * oneAddLog B ≤ 16 * P * oneAddLog B := by gcongr
      have h40 : 0 ≤ (N.factorial : ℝ) * oneAddLog B := by positivity
      have h7 : 0 ≤ P * oneAddLog B := mul_nonneg hP0 (by linarith)
      linarith
    rw [h34]
    linarith
  have h41 : J < ((u : ℝ) + 1) * ((N : ℝ) - 1) * H := by
    rw [h15.symm] at h6
    have h1 : J / ((u : ℝ) + 1) < ((N : ℝ) - 1) * H := lt_of_lt_of_le h6 h16
    rw [div_lt_iff₀ (by linarith)] at h1
    linarith
  have h42 : 4 * d * S ≤ H := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) <
        H * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      linarith
    exact le_of_lt (lt_of_mul_lt_mul_right h1 (by positivity))
  have h43 : S ≤ H / (4 * d) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hwb : (N : ℝ) + 1 ≤ mulKappa11Mul N q d t := by
    have : N + 1 ≤ mulKappa11Mul N q d t := by unfold mulKappa11Mul; omega
    exact_mod_cast this
  have h44 : H / J * J = H := div_mul_cancel₀ H h28.ne'
  have hsize : ∀ x ∈ [a, cc, s₀, t₀], NSFactPrimeField.logMaxOne x ≤ (1 + 1 / (4 * (d : ℝ))) * (H / J) * J :=
      fun x hx => by
    rw [mul_assoc, h44]
    have h1 := h19 x hx
    have h2 : (1 + 1 / (4 * (d : ℝ))) * H = H + H / (4 * d) := by ring
    linarith
  have h45 : ∀ x ∈ [a, cc, s₀, t₀], NSFactPrimeField.logMaxOne x ≤ (mulKappa11Mul N q d t : ℝ) * J := fun x hx => by
    have h1 := h19 x hx
    have h2 := mul_le_mul_of_nonneg_right hwb h28.le
    linarith
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hr1
    exact mul_ne_zero (Int.cast_ne_zero.2 x7) h17 hr1
  refine ⟨j₁, j₂, x5, M₀, a, cc, g, s₀, t₀, H / J, ?_⟩
  exact
    { ne6 := hj
      le25 := x6
      neZero5 := x7
      logPlusLe := by
        rw [hc, ← hP']
        have h1 : 16 * ((d : ℝ) + 1) ^ 2 * oneAddLog B ≤ 16 * P * oneAddLog B := by gcongr
        have h2 : 0 ≤ (N.factorial : ℝ) * oneAddLog B := by positivity
        have h3 : 0 ≤ P * oneAddLog B := mul_nonneg hP0 (by linarith)
        linarith
      mulEqMul2 := hr1
      mulAddMulEqMul := x8
      mulAddMulEq := x9
      neZero6 := hg0
      neZero2 := hcc
      h_pos := by
        rw [show ((u : ℝ) + 1) * ((N : ℝ) - 1) * (H / J) =
            ((u : ℝ) + 1) * ((N : ℝ) - 1) * H / J by ring,
          one_lt_div h28]
        exact h41
      h_le := by rw [div_le_iff₀ h28]; linarith
      logMaxLeOneAddOne3 := hsize a (by simp)
      logMaxLeOneAddOne := hsize cc (by simp)
      logMaxLeMul := by
        have := max_le (hlh j₁) (hlh j₂)
        linarith
      logMaxLeMul3 := h45 s₀ (by simp)
      logMaxLeMul4 := h45 t₀ (by simp)
      norm := by
        rw [mul_assoc, h44]
        have := mul_le_mul_of_nonneg_right h24 hS0
        linarith }

end ExplicitBounds2.SubspaceTheorem2.NSLeCoeffEq
