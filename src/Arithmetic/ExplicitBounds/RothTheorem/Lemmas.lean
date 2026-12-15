import Arithmetic.ExplicitBounds.RothTheorem.EvalEvalDefAbsZeroAdd
import Arithmetic.ExplicitBounds.RothTheorem.Lemmas4
import Arithmetic.ExplicitBounds.NSAbsLeCoefficient.LogPlusMulLeLogPlus

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2 CoreLib CoreLib.JetTheory.Jet MvPolynomial Liouville

theorem leImp16 : LeImpOneLe := by
  intro n d k K h e t₀ J₀ Q κ _ hG hN hC F hF h6 x y hx hy hxy hxH h8 hm hT
  by_contra hcon
  push_neg at hcon
  have hG' := hG
  obtain ⟨_, hh, h9, _, _, hhk, h10, hdk, hκ, _, _⟩ := hG'
  have h11 : 1 ≤ k := by omega
  have h14 : d ≤ k := by omega
  have h15 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have h16 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h17 : (0 : ℝ) < k := by linarith
  have h18 : ((K : ℝ) + e) ≤ k := by exact_mod_cast h10
  have h19 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast h9
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact h6 (by simp [evalDefMvPolynomial])
  have h20 : 1 ≤ fn205 F := NSAbsLeCoefficient.one_le6 hF0
  have h22 : 0 ≤ Real.log (fn205 F) := Real.log_nonneg h20
  obtain ⟨H, h24⟩ : ∃ H : ℝ, H = min (x : ℝ) (y : ℝ) := ⟨_, rfl⟩
  rw [← h24] at hT hcon
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have h25 : H ≤ x := h24 ▸ min_le_left _ _
  have h26 : H ≤ y := h24 ▸ min_le_right _ _
  have h27 : 1 ≤ H := h24 ▸ le_min hx1 hy1
  have h28 : 0 < H := by linarith
  have h29 : (x : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (x : ℝ) ≤ ((d : ℝ) + 2) * y := by exact_mod_cast hxH
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h24, h2]
      nlinarith
    · rw [h24, h2]
      exact h1
  have h30 : (y : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (y : ℝ) ≤ ((d : ℝ) + 2) * x := by exact_mod_cast h8
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h24, h2]
      exact h1
    · rw [h24, h2]
      nlinarith
  obtain ⟨mulAddPowMulMulLogSub, h33⟩ : ∃ mulAddPowMulMulLogSub : ℝ, mulAddPowMulMulLogSub = Real.log H := ⟨_, rfl⟩
  rw [← h33] at hT hcon
  unfold addOneMul3 at hT
  push_cast at hT
  have hA1 : (1 : ℝ) ≤ 1 + Real.log (fn205 F) := by linarith
  have h34 : ((k : ℝ) + 1) ^ 2 ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (J₀ : ℝ) + Q + 1 := by
      have h1 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      linarith
    exact le_mul_of_one_le_left (sq_nonneg _) this
  have h35 : (J₀ : ℝ) + Q + 1 ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    exact le_mul_of_one_le_right (by positivity) this
  have h36 : (0 : ℝ) ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by positivity
  have hCA : ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 ≤ mulAddPowMulMulLogSub := by
    have := mul_le_mul_of_nonneg_left hA1 h36
    linarith
  have hJ₀ : (J₀ : ℝ) ≤ mulAddPowMulMulLogSub := by
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have hQl : (Q : ℝ) * Real.log (fn205 F) ≤ mulAddPowMulMulLogSub := by
    have h1 : (Q : ℝ) * Real.log (fn205 F) ≤ ((J₀ : ℝ) + Q + 1) * (1 + Real.log (fn205 F)) := by
      have h0 : (0 : ℝ) ≤ ((J₀ : ℝ) + 1) * (1 + Real.log (fn205 F)) :=
        mul_nonneg (by positivity) (by linarith)
      have hq : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      have e : ((J₀ : ℝ) + Q + 1) * (1 + Real.log (fn205 F)) =
          Q * Real.log (fn205 F) + (((J₀ : ℝ) + 1) * (1 + Real.log (fn205 F)) + Q) := by ring
      rw [e]
      linarith
    have h2 : ((J₀ : ℝ) + Q + 1) * (1 + Real.log (fn205 F)) ≤
        ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 * (1 + Real.log (fn205 F)) :=
      mul_le_mul_of_nonneg_right h35 (by linarith)
    linarith
  have h37 : (k : ℝ) * (1 + Real.log (fn205 F)) ≤ mulAddPowMulMulLogSub := by
    have h1 : (k : ℝ) ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by linarith [sq_nonneg (k : ℝ)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Real.log (fn205 F))
    linarith
  have h38 : (k : ℝ) * k ≤ mulAddPowMulMulLogSub := by linarith
  have h39 : 1 ≤ mulAddPowMulMulLogSub := by
    have : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have h40 : 0 < mulAddPowMulMulLogSub := by linarith
  have hdl : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * mulAddPowMulMulLogSub := le_mul_of_one_le_right (by linarith) h39
  have h41 : 0 ≤ (d : ℝ) * mulAddPowMulMulLogSub := mul_nonneg h16 h40.le
  have h42 : 0 ≤ κ * mulAddPowMulMulLogSub := mul_nonneg hκ h40.le
  have h43 : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have h44 : ∀ v : ℤ, 1 ≤ (v : ℝ) → (v : ℝ) ≤ ((d : ℝ) + 2) * H → logPlus v ≤ Real.log ((d : ℝ) + 2) +
      mulAddPowMulMulLogSub := by
    intro v hv1 h45
    have h46 : (0 : ℝ) < v := by linarith
    have h47 : v ≠ 0 := by exact_mod_cast h46.ne'
    have h48 : ((d : ℝ) + 2) ≠ 0 := by positivity
    rw [NSAbsLeCoefficient.Liouville.logPlus_eq_log_abs h47, abs_of_pos h46, h33, ← Real.log_mul h48
        h28.ne']
    exact Real.log_le_log h46 h45
  have h49 : ∀ v : ℤ, H ≤ (v : ℝ) → mulAddPowMulMulLogSub ≤ logPlus v := by
    intro v fn94
    have h46 : (0 : ℝ) < v := by linarith
    have h47 : v ≠ 0 := by exact_mod_cast h46.ne'
    rw [NSAbsLeCoefficient.Liouville.logPlus_eq_log_abs h47, abs_of_pos h46, h33]
    exact Real.log_le_log h28 fn94
  have x2 := h44 x hx1 h29
  have x3 := h44 y hy1 h30
  have x4 := h49 x h25
  have x5 := h49 y h26
  have h50 : ((K : ℝ) + e) * Real.log ((d : ℝ) + 2) ≤ mulAddPowMulMulLogSub := by
    have h1 : Real.log ((d : ℝ) + 2) ≤ k := by linarith
    have h2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
    have h3 : ((K : ℝ) + e) * Real.log ((d : ℝ) + 2) ≤ k * Real.log ((d : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right h18 h2
    have h4 : (k : ℝ) * Real.log ((d : ℝ) + 2) ≤ k * k := mul_le_mul_of_nonneg_left h1 h17.le
    linarith
  have hlm : logPlus (evalDefMvPolynomial F x y) = Real.log |(evalDefMvPolynomial F x y : ℝ)| :=
      NSAbsLeCoefficient.Liouville.logPlus_eq_log_abs hm
  have h51 : 0 ≤ logPlus (evalDefMvPolynomial F x y) := Real.log_nonneg (le_max_left _ _)
  rw [← hlm] at hcon
  obtain ⟨J, h52⟩ : ∃ J : ℝ, J = 4 * ((d : ℝ) + 2) * mulAddPowMulMulLogSub := ⟨_, rfl⟩
  have h53 : 0 < J := by
    rw [h52]
    have : (0 : ℝ) < 4 * ((d : ℝ) + 2) := by positivity
    exact mul_pos this h40
  have h54 : J / 4 = ((d : ℝ) + 2) * mulAddPowMulMulLogSub := by rw [h52]; ring
  have h55 : mulAddPowMulMulLogSub ≤ J := by rw [h52]; linarith
  obtain ⟨lam, h56⟩ : ∃ lam : ℝ, lam = mulAddPowMulMulLogSub / J := ⟨_, rfl⟩
  obtain ⟨s, h57⟩ : ∃ s : ℝ, s = 1 / ((K : ℝ) + e) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [h57]; positivity
  have h58 : 0 ≤ lam := by
    rw [h56]
    exact div_nonneg h40.le h53.le
  obtain ⟨τ, h59⟩ : ∃ τ : Fin 3 → ℝ, τ = fun l => logPlus (evalDefDefFact F x y l) / J := ⟨_, rfl⟩
  have h60 : ∀ l, τ l * J = logPlus (evalDefDefFact F x y l) := fun l => by rw [h59, div_mul_cancel₀ _ h53.ne']
  have h61 : ∀ l, 0 ≤ τ l := fun l => by
    rw [h59]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) h53.le
  have h62 : evalDefDefFact F x y 0 = x := rfl
  have h63 : evalDefDefFact F x y 1 = y := rfl
  have hz2 : evalDefDefFact F x y 2 = evalDefMvPolynomial F x y := rfl
  have hzJ : ∀ l, logPlus (evalDefDefFact F x y l) ≤ J / 4 := by
    intro l
    rw [h54]
    fin_cases l
    · show logPlus x ≤ _
      linarith
    · show logPlus y ≤ _
      linarith
    · show logPlus (evalDefMvPolynomial F x y) ≤ _
      linarith
  have h64 : ∀ a c : ℝ, a ≤ c * mulAddPowMulMulLogSub → a / J ≤ c * lam := fun a c h => by
    rw [h56, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h h53.le
  have h65 : Real.log ((d : ℝ) + 2) ≤ s * mulAddPowMulMulLogSub := by
    rw [h57, one_div, inv_mul_eq_div, le_div_iff₀ (show (0 : ℝ) < (K : ℝ) + e by linarith)]
    linarith
  obtain ⟨D, hD0, x6, x7⟩ := hN F hF h6
  have h66 : x * y * D ≠ 0 := mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hD0
  have h67 : logPlus (x * y * D) ≤ k * J := by
    have h1 := NSAbsLeCoefficient.Liouville.logPlus_mul_le_logPlus (x * y) D
    have h2 := NSAbsLeCoefficient.Liouville.logPlus_mul_le_logPlus x y
    have h68 : (1 : ℝ) ≤ k := by exact_mod_cast h11
    have h3 : J ≤ (k : ℝ) * J := le_mul_of_one_le_left h53.le h68
    linarith
  have h69 : ∀ l, τ l = logPlus (evalDefDefFact F x y l) / J := fun l => by rw [h59]
  obtain ⟨p, hp, x8, hkp, h70⟩ := hC J (evalDefDefFact F x y) (subRenameCastSucc F) absZeroEq3 (absZeroEqGtZero K (3 * h)) τ
    (absZeroEqGtAbs (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))) (x * y * D)
    (by linarith)
    (fun l => ⟨(h60 l).ge, le_of_mul_le_mul_right (by rw [h60 l]; linarith [hzJ l]) h53⟩)
    (fun i => ⟨smallPoly_subRename hF.1 h14 h11 h20 (hQl.trans h55) i, eval_evalDef_subRename_eq F x y
        i⟩)
    (by
      intro j hj
      rcases j with _ | _ | j
      · obtain ⟨x9, h71⟩ := zero_le_mul_one_add_mul_add hG h40 x5 h52 h56 h57
        refine ⟨fun f => ⟨smallPoly_absZero h11 h53.le 0 f, ?_, ?_, ?_⟩, ?_, x9, ?_⟩
        · fin_cases f
          · show K ≤ k
            omega
          · show 0 ≤ k
            omega
        · rw [eval_evalDef_absZero_zero]
          fin_cases f
          · exact hy
          · exact one_pos
        · rw [eval_evalDef_absZero_zero]
          fin_cases f
          · exact hzJ 1
          · show logPlus 1 ≤ J / 4
            rw [NSAbsLeCoefficient.Liouville.logPlus_eq_zero (by norm_num)]
            positivity
        · intro f f' hff
          rw [eval_evalDef_absZero_zero, eval_evalDef_absZero_zero]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;> first | exact isCoprime_one_right |
              exact isCoprime_one_left
        · rw [Fin.sum_univ_two, eval_evalDef_absZero_zero, eval_evalDef_absZero_zero]
          show _ ≤ ((K : ℕ) : ℝ) * (logPlus y / J) + ((0 : ℕ) : ℝ) * (logPlus 1 / J)
          rw [Nat.cast_zero, zero_mul, add_zero]
          exact h71
      · obtain ⟨x10, h72⟩ := zero_le_mul_one hG h40 x4 x5 h52 h56 h57
        refine ⟨fun f => ⟨smallPoly_absZero h11 h53.le (0 + 1) f, ?_, ?_, ?_⟩, ?_, x10, ?_⟩
        · fin_cases f
          · show 3 * h ≤ k
            omega
          · show 3 * h ≤ k
            omega
        · rw [eval_evalDef_absZero_add]
          fin_cases f
          · exact hx
          · exact hy
        · rw [eval_evalDef_absZero_add]
          fin_cases f
          · exact hzJ 0
          · exact hzJ 1
        · intro f f' hff
          rw [eval_evalDef_absZero_add, eval_evalDef_absZero_add]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;> first | exact hxy | exact hxy.symm
        · rw [Fin.sum_univ_two, eval_evalDef_absZero_add, eval_evalDef_absZero_add]
          exact h72
      · omega)
    h66 h67
  have h73 : τ 0 ≤ (1 + s) * lam := by
    rw [h69 0]
    exact h64 _ _ (by rw [h62]; linarith)
  have h74 : τ 1 ≤ (1 + s) * lam := by
    rw [h69 1]
    exact h64 _ _ (by rw [h63]; linarith)
  have h75 : τ 2 ≤ ((d : ℝ) * (1 + s) - κ) * lam := by
    rw [h69 2]
    refine h64 _ _ ?_
    rw [hz2]
    have := mul_nonneg (mul_nonneg h16 hs0) h40.le
    linarith
  obtain ⟨P, hP, h76⟩ := x7 x y hx hy hxy hm p hp hkp x8 lam s τ h58 hs0 (h61 0) h73 (h61 1)
      h74 (h61 2) h75
  exact h76 (h70 P hP)

end ExplicitBounds2.RothTheorem2
