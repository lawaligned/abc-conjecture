import Arithmetic.ExplicitBounds.NSMulDefLe.UnitFinAbbrev

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSMulDefLe
open CoreLib MvPolynomial

private theorem logPlus_mul_le_logPlus_add_logPlus (a b : ℤ) : Arithmetic2.logPlus (a * b) ≤ Arithmetic2.logPlus a + Arithmetic2.logPlus b := by
  unfold Arithmetic2.logPlus
  have ha : (0 : ℝ) < max 1 |(a : ℝ)| := lt_max_of_lt_left one_pos
  have hb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_max_of_lt_left one_pos
  rw [← Real.log_mul ha.ne' hb.ne']
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le ?_ ?_)
  · nlinarith [le_max_left 1 |(a : ℝ)|, le_max_left 1 |(b : ℝ)|]
  · push_cast
    rw [abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ha.le

private theorem logPlus_prod_mem_le_sum_mem_logPlus {α : Type} (t : Finset α) (x : α → ℤ) :
    Arithmetic2.logPlus (∏ i ∈ t, x i) ≤ ∑ i ∈ t, Arithmetic2.logPlus (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Arithmetic2.logPlus]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (logPlus_mul_le_logPlus_add_logPlus _ _).trans (by linarith)

private theorem supEq_le_mul {ι : Type} {w : ι → ℕ} {B : ℕ} (U : MvPolynomial ι ℤ)
    (hw : ∀ i, w i ≤ B) :
    supEqGtWeightDef w U ≤ U.totalDegree * B := by
  refine Finset.sup_le fun a ha => ?_
  calc Finsupp.weight w a ≤ (a.sum fun _ e => e) * B := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hw i)
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

private theorem mulAdd_eq_mul_add {n k : ℕ} :
    (mulAddOneMulPow n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [mulAddOneMulPow]

private theorem mulDef_le_add_one_mul_pow {ι : Type} {n k : ℕ} {τ : ι → ℝ} {l : ι} (h : τ l ≤ 1 / 4) :
    mulDefSupEq n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [mulDefSupEq, Nat.ceil_le, mulAdd_eq_mul_add]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

private theorem zero_lt_oneDiv_and {k : ℕ} (hk : 1 ≤ k) :
    0 < oneDivMulPowDef k ∧ oneDivMulPowDef k ≤ 1 / 40 := by
  have h8 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hk)
  exact ⟨by unfold oneDivMulPowDef; positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

private theorem zero_lt_one_div_mulAdd_and_one {n k : ℕ} (hk : 1 ≤ k) :
    0 < 1 / (mulAddOneMulPow n k : ℝ) ∧ 1 / (mulAddOneMulPow n k : ℝ) ≤ 1 / 4 := by
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [mulAdd_eq_mul_add]
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩

private theorem zero_le_oneDiv_and {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) :
    0 ≤ oneDivMulAdd n k ∧
      ((n : ℝ) + 1) * (k : ℝ) ^ 2 * oneDivMulAdd n k ≤ 3 / (40 * (k : ℝ)) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have h8 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * oneDivMulAdd n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold oneDivMulAdd oneDivMulPowDef mulDefMulDef
    rw [mulAdd_eq_mul_add]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨?_, ?_⟩
  · unfold oneDivMulAdd
    have := (zero_lt_oneDiv_and hk).1
    have := (zero_lt_one_div_mulAdd_and_one (n := n) hk).1
    positivity
  · rw [e, show (3 : ℝ) / (40 * k) = (3 / 10) / (4 * k) by ring]
    gcongr
    linarith

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem card_unitFin_le_mulPow (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) :
    Fintype.card (UnitFinAbbrev ι φ s) ≤ mulPowDef k ∧
      Fintype.card (FinSectionVariable κ φ s) ≤ mulPowDef k ∧
      Fintype.card φ ≤ mulPowDef k ∧ n ≤ mulPowDef k ∧ s ≤ mulPowDef k ∧ k < mulPowDef k ∧
      1 ≤ k := by
  have hk : 1 ≤ k := by omega
  have h8 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12 : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have h6 : s * Fintype.card φ ≤ k ^ 2 := sq k ▸ Nat.mul_le_mul hs hφ
  simp only [mulPowDef, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith

theorem zero_le_absInl_eq (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {n2 : ℕ} {J : ℝ} {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ}
    {γ : ℕ → ℝ} {M : ℤ} (tendstoAtTop : 0 < J) (hC : Arithmetic2.ConstantTuple.LogPlusLeMul s k n2 J z ρ u g τ γ) (hM : M
        ≠ 0)
    (h8 : Arithmetic2.logPlus M ≤ k * J) :
    (∀ l, 0 ≤ absInlEq19 (s := s) n k τ u l ∧ absInlEq19 (s := s) n k τ u l ≤ 1 / 4) ∧
    (∀ j < s, (∀ f, g j f ≤ mulPowDef k ∧ 0 < eval z (u j f) ∧
        eval z (u j f) ∣ mulProdFin s z u M ∧ Arithmetic2.logPlus (eval z (u j f)) ≤ (mulDefMulDef k * J) / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ addOneDiv k γ j ∧
      addOneDiv k γ j + 1 / (mulPowDef k : ℝ) ≤
        ∑ f, g j f * (Arithmetic2.logPlus (eval z (u j f)) / (mulDefMulDef k * J))) ∧
    mulProdFin s z u M ≠ 0 ∧
      Arithmetic2.logPlus (mulProdFin s z u M) ≤ (mulPowDef k : ℝ) * (mulDefMulDef k * J) := by
  obtain ⟨hz, -, hu⟩ := hC
  have hk : 1 ≤ k := by omega
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have h9 : (mulDefMulDef k : ℝ) = 4 * k := by simp [mulDefMulDef]
  have h10 : (mulPowDef k : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [mulPowDef]
  obtain ⟨h11, hT⟩ := zero_le_oneDiv_and hk hnk
  obtain ⟨he0, he1⟩ := zero_lt_oneDiv_and hk
  obtain ⟨hr0, hr1⟩ := zero_lt_one_div_mulAdd_and_one (n := n) hk
  have h14 : 3 / (40 * (k : ℝ)) ≤ 3 / 40 := by gcongr; linarith
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have h15 : ∀ l, (mulDefSupEq n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := fun l => by
    exact_mod_cast mulDef_le_add_one_mul_pow (hz l).2
  refine ⟨fun l => ?_, fun j hj => ?_, ?_, ?_⟩
  · rcases l with l | _ | ⟨⟨j, f⟩, a⟩
    · change 0 ≤ (mulDefSupEq n k τ l : ℝ) * oneDivMulAdd n k ∧
        (mulDefSupEq n k τ l : ℝ) * oneDivMulAdd n k ≤ 1 / 4
      exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right (h15 l) h11]⟩
    · change 0 ≤ oneDivMulAdd n k ∧ oneDivMulAdd n k ≤ 1 / 4
      exact ⟨h11, by nlinarith [mul_le_mul_of_nonneg_right hN1 h11]⟩
    · fin_cases a
      · change 0 ≤ 1 / (4 * (mulDefMulDef k : ℝ)) ∧ 1 / (4 * (mulDefMulDef k : ℝ)) ≤ 1 / 4
        rw [h9]
        exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
      · change 0 ≤ (supEqGtWeightDef (mulDefSupEq n k τ) (u j f) : ℝ) * oneDivMulAdd n k ∧
          (supEqGtWeightDef (mulDefSupEq n k τ) (u j f) : ℝ) * oneDivMulAdd n k ≤ 1 / 4
        have hE : (supEqGtWeightDef (mulDefSupEq n k τ) (u j f) : ℝ) ≤
            k * (((n : ℝ) + 1) * (k : ℝ) ^ 2) := by
          have := (supEq_le_mul (u j f) fun l => mulDef_le_add_one_mul_pow (hz l).2).trans
            (Nat.mul_le_mul_right ((n + 1) * k ^ 2) ((hu j j.isLt).1 f).1.1)
          exact_mod_cast this
        have : (k : ℝ) * (3 / (40 * k)) = 3 / 40 := by field_simp
        refine ⟨by positivity, ?_⟩
        nlinarith [mul_le_mul_of_nonneg_right hE h11, mul_le_mul_of_nonneg_left hT hK0.le]
      · change 0 ≤ (1 / 4 + oneDivMulPowDef k) / (mulDefMulDef k : ℝ) ∧
          (1 / 4 + oneDivMulPowDef k) / (mulDefMulDef k : ℝ) ≤ 1 / 4
        rw [h9, div_le_iff₀ (by linarith)]
        exact ⟨by positivity, by linarith⟩
      · change 0 ≤ (1 / (mulAddOneMulPow n k : ℝ) + 2 * oneDivMulPowDef k) / (mulDefMulDef k : ℝ) ∧
          (1 / (mulAddOneMulPow n k : ℝ) + 2 * oneDivMulPowDef k) / (mulDefMulDef k : ℝ) ≤ 1 / 4
        rw [h9, div_le_iff₀ (by linarith)]
        exact ⟨by positivity, by linarith⟩
  · obtain ⟨hf, x2, h16, hγ⟩ := hu j hj
    refine ⟨fun f => ⟨?_, (hf f).2.2.1, ?_, ?_⟩, x2, ?_, ?_⟩
    · have := Nat.le_self_pow (by norm_num : 8 ≠ 0) k
      have := (hf f).2.1
      unfold mulPowDef
      omega
    · have h1 : eval z (u j f) ∣ ∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f') :=
        Finset.dvd_prod_of_mem (fun f' => eval z (u j f')) (Finset.mem_univ f)
      exact dvd_mul_of_dvd_right (h1.trans (Finset.dvd_prod_of_mem
        (fun j' : Fin s => ∏ f', eval z (u j' f')) (Finset.mem_univ _))) M
    · rw [h9]
      nlinarith [(hf f).2.2.2, mul_le_mul_of_nonneg_right hK tendstoAtTop.le]
    · exact div_nonneg (add_nonneg h16 (by positivity)) (Nat.cast_nonneg _)
    · have hsum : ∑ f, (g j f : ℝ) * (Arithmetic2.logPlus (eval z (u j f)) / (mulDefMulDef k * J)) =
          (∑ f, (g j f : ℝ) * (Arithmetic2.logPlus (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [h9]
        ring
      have h17 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (2 * k) / (4 * k) := by
        rw [div_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [pow_le_pow_right₀ hK (by norm_num : 2 ≤ 8)]
      rw [hsum, addOneDiv, h9, h10]
      calc (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (1000 * (k : ℝ) ^ 8)
          ≤ (γ j + 1 / k) / (4 * k) := by
            rw [show (γ j + 1 / k) / (4 * k) = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) +
              1 / (2 * k) / (4 * k) by ring]
            linarith
        _ ≤ _ := by gcongr
  · exact mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ =>
      Finset.prod_ne_zero_iff.mpr fun f _ => ((hu j j.isLt).1 f).2.2.1.ne')
  · have h18 : Arithmetic2.logPlus (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ (s * Fintype.card φ : ℕ) * (J / 4) :=
      calc Arithmetic2.logPlus (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ ∑ j : Fin s, ∑ f, Arithmetic2.logPlus (eval z (u j
          f)) :=
            (logPlus_prod_mem_le_sum_mem_logPlus _ _).trans (Finset.sum_le_sum fun j _ => logPlus_prod_mem_le_sum_mem_logPlus _ _)
        _ ≤ ∑ _j : Fin s, ∑ _f : φ, J / 4 :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun f _ => ((hu j j.isLt).1 f).2.2.2
        _ = (s * Fintype.card φ : ℕ) * (J / 4) := by simp [mul_assoc]
    have h6 : ((s * Fintype.card φ : ℕ) : ℝ) ≤ (k : ℝ) ^ 9 := by
      have : s * Fintype.card φ ≤ k ^ 9 :=
        (Nat.mul_le_mul hs hφ).trans (sq k ▸ Nat.pow_le_pow_right hk (by norm_num))
      exact_mod_cast this
    have h19 : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_self_pow₀ hK (by norm_num)
    rw [mulProdFin, h10, h9]
    nlinarith [logPlus_mul_le_logPlus_add_logPlus M (∏ j : Fin s, ∏ f, eval z (u j f)),
      mul_le_mul_of_nonneg_right h19 tendstoAtTop.le,
      mul_le_mul_of_nonneg_right h6 (by linarith : (0 : ℝ) ≤ J / 4)]

end ExplicitBounds2.NSMulDefLe
