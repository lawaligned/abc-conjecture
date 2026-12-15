module

public import Arithmetic.CoreLib.Counting.FintypeZeroIsValidImpLeLeImp
public import Arithmetic.CoreLib.Counting.FinElimEq

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : FintypeZeroPred → AbbrevTriEq → ℕ → Prop} {D arg74 X : Type} [Fintype D] [Fintype arg74] [Fintype X]

lemma card_eq_mul_card : card (fn297 D arg74) = 2 * (card D * card D) + card arg74 := by simp

lemma card_finElim_add_card : card (finElimEq D arg74) + card (abbrevDivNotEq D arg74) = 640 * card (D × fn297 D arg74 × fn297 D arg74) ∧
    card (abbrevDivNotEq D arg74) ≤ card (finElimEq D arg74) := by
  have kinds : card (divNotOne D arg74) + (card (abbrevDivNotEq D arg74) + card (abbrevDivNotEq D arg74)) = card (D × fn297 D arg74 × fn297 D arg74) := by
    rw [← Fintype.card_of_bijective (elim_oneInl_divNot_abbrevDiv (D := D) (arg74 := arg74)), Fintype.card_sum, Fintype.card_sum]
  have sum : card (finElimEq D arg74) = card (divNotOne D arg74) * 640 + card (abbrevDivNotEq D arg74) * 1279 := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      sum_const, card_univ, smul_eq_mul]
  omega

private lemma aux131 {d : ℕ} (hd : 0 < d) :
    ∃ a σ, 2 ^ a = 2 * (d * d) + σ ∧ 2 ^ a ≤ 8 * (d * d) ∧ 2 ^ a ≤ 2 * σ := by
  have low := Nat.lt_pow_succ_log_self one_lt_two (4 * (d * d))
  have high := Nat.pow_log_le_self 2 (x := 4 * (d * d)) (by positivity)
  refine ⟨Nat.log 2 (4 * (d * d)) + 1, 2 ^ (Nat.log 2 (4 * (d * d)) + 1) - 2 * (d * d), ?_, ?_, ?_⟩ <;> omega

section Count
variable (h6 : card (fn297 D arg74) ≤ 8 * (card D * card D)) (h2 : card (fn297 D arg74) ≤ 2 * card arg74)

include h6 in
lemma mul_card_finElim_le : 40960 * card (finElimEq D arg74) ≤ (40960 * card D) ^ 5 := by
  have h := (Nat.le_add_right _ _).trans_eq (card_finElim_add_card (D := D) (arg74 := arg74)).1
  rw [Fintype.card_prod, Fintype.card_prod] at h
  calc 40960 * card (finElimEq D arg74)
      ≤ 40960 * (640 * (card D * (8 * (card D * card D) * (8 * (card D * card D))))) := by
        refine Nat.mul_le_mul_left _ (h.trans ?_)
        gcongr
    _ = 40960 ^ 2 * card D ^ 5 := by ring
    _ ≤ 40960 ^ 5 * card D ^ 5 := by gcongr; norm_num
    _ = (40960 * card D) ^ 5 := (mul_pow ..).symm

include h6 h2 in
lemma card_finElim_le_one : (card (finElimEq D arg74) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × fn297 D arg74 × fn297 D arg74) := by
  have part : card (D × fn297 D arg74 × fn297 D arg74) ≤ 16 * card (abbrevDivNotEq D arg74) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    calc card D * (card (fn297 D arg74) * card (fn297 D arg74)) ≤ card D * (8 * (card D * card D) * (2 * card arg74)) := by gcongr
      _ = 16 * card (abbrevDivNotEq D arg74) := by simp only [Fintype.card_prod]; ring
  have h14 := (Nat.cast_le (α := ℝ)).2 part
  have sum := congrArg (Nat.cast (R := ℝ)) (card_finElim_add_card (D := D) (arg74 := arg74)).1
  push_cast at h14 sum
  linarith

end Count

private lemma pred_finElim_eq_gt {n2 s : ℕ} {π : D → Equiv.Perm X} (h : Pred30 n2 s π) :
    Pred30 n2 s fun k : finElimEq D arg74 => elimEqGtCondEqGt π k.1 true * (elimEqGtCondEqGt π k.1 false)⁻¹ := by
  obtain ⟨Y, _, e, h8, comm⟩ := h
  have h14 : ∀ l : fn297 D arg74, eqGt13 π l ∈ centralizerRangeEq e := by
    rintro (l | l)
    exacts [comm _, one_mem _]
  have h15 : ∀ (q : divNotOne D arg74 ⊕ abbrevDivNotEq D arg74) b, elimEqGtCondEqGt π q b ∈ centralizerRangeEq e := by
    rintro (k | g) (_ | _)
    exacts [h14 _, mul_mem (h14 _) (comm _), comm _, comm _]
  exact ⟨Y, _, e, h8, fun k => mul_mem (h15 _ _) (inv_mem (h15 _ _))⟩

private lemma mul_le_one_add {x x' d L c : ℕ} {δ Ψ h9 Φ h10 : ℝ} (hδ : 0 ≤ δ) (hx : x' ≤ h10) (hΦ : x * d * Ψ ≤ Φ)
    (h : x' * L ^ 2 * h9 ≤ (1 + δ) * x * Ψ + c * x' ^ 2) :
    x' * (d * (L * L) : ℕ) * h9 ≤ (1 + δ) * Φ + (d * c : ℕ) * h10 ^ 2 :=
  calc x' * (d * (L * L) : ℕ) * h9 = d * (x' * L ^ 2 * h9) := by push_cast; ring
    _ ≤ d * ((1 + δ) * x * Ψ + c * x' ^ 2) := by gcongr
    _ = (1 + δ) * (x * d * Ψ) + (d * c : ℕ) * x' ^ 2 := by push_cast;       ring
    _ ≤ (1 + δ) * Φ + (d * c : ℕ) * h10 ^ 2 := by gcongr

private lemma one_add_mul_add_mul_pow_le {u B : ℕ} {δ Φ h10 : ℝ} (h11 : 0 ≤ δ) (hδ : δ ≤ 1) (h14 : 0 ≤ h10) (hX : h10 ≤ B)
    (hΦ : Φ ≤ B ^ 2) : (1 + δ) * Φ + u * h10 ^ 2 ≤ ((u + 2) * B : ℕ) ^ 2 :=
  calc (1 + δ) * Φ + u * h10 ^ 2 ≤ (1 + δ) * B ^ 2 + u * B ^ 2 := by gcongr
    _ ≤ (1 + 1 : ℝ) * B ^ 2 + u * B ^ 2 := by gcongr
    _ = (u + 2 : ℝ) * B ^ 2 := by ring
    _ ≤ (u + 2 : ℝ) ^ 2 * B ^ 2 := by
        gcongr
        exact le_self_pow₀ (by linarith [u.cast_nonneg (α := ℝ)]) two_ne_zero
    _ = ((u + 2) * B : ℕ) ^ 2 := by push_cast; ring

private lemma mul_one_add_mul_div_add_mul {x A m u c t : ℕ} {δ y Ψ Φ h10 : ℝ} (h11 : 0 ≤ δ) (hδ : 4 * δ ≤ 1) (hΨ : 0 ≤ Ψ) (hΦ : 0 ≤ Φ)
    (hx : x ≤ h10) (hy0 : 0 ≤ y) (hy : y ≤ h10) (hm : m ≤ (1 - 4 * δ) * 640 * A) (ht : u + 2 * (m * c) ≤ t)
    (h : x * A * Ψ ≤ (1 + δ) * Φ + u * h10 ^ 2) :
    x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y) ≤ (1 - δ) * Φ + t * h10 ^ 2 := by
  have hX : 0 ≤ h10 := hy0.trans hy
  have ht' : (u + 2 * (m * c) : ℝ) ≤ t := by exact_mod_cast ht
  have pos : 0 ≤ 1 - 4 * δ := by linarith
  have once : (1 - 4 * δ) * (1 + δ) ≤ 1 := by nlinarith
  have h14 : (1 - 4 * δ) * (1 + δ) * (1 + δ) ≤ 1 - δ := by nlinarith [mul_nonneg h11 (mul_nonneg h11 h11)]
  have main : x * m * ((1 + δ) * (Ψ / 640)) ≤ (1 - δ) * Φ + u * h10 ^ 2 :=
    calc x * m * ((1 + δ) * (Ψ / 640)) ≤ x * ((1 - 4 * δ) * 640 * A) * ((1 + δ) * (Ψ / 640)) := by gcongr
      _ = (1 - 4 * δ) * (1 + δ) * (x * A * Ψ) := by ring
      _ ≤ (1 - 4 * δ) * (1 + δ) * ((1 + δ) * Φ + u * h10 ^ 2) := by gcongr
      _ = (1 - 4 * δ) * (1 + δ) * (1 + δ) * Φ + (1 - 4 * δ) * (1 + δ) * (u * h10 ^ 2) := by ring
      _ ≤ (1 - δ) * Φ + 1 * (u * h10 ^ 2) := by gcongr
      _ = (1 - δ) * Φ + u * h10 ^ 2 := by ring
  calc x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y)
      = x * m * ((1 + δ) * (Ψ / 640)) + m * c * (x * x + x * y) := by ring
    _ ≤ (1 - δ) * Φ + u * h10 ^ 2 + m * c * (h10 * h10 + h10 * h10) := by gcongr
    _ = (1 - δ) * Φ + (u + 2 * (m * c)) * h10 ^ 2 := by ring
    _ ≤ (1 - δ) * Φ + t * h10 ^ 2 := by gcongr

private lemma card_mul_le_card {X' C L : Type} [Fintype X'] [Fintype C] [Nonempty C] [Fintype L]
    (hL : 2 ≤ card L) (ε : X' × (C → L) ≃ X) : card X' * 2 ≤ card X := by
  rw [← Fintype.card_congr ε, Fintype.card_prod, Fintype.card_fun]
  exact Nat.mul_le_mul_left _ (hL.trans (Nat.le_self_pow Fintype.card_ne_zero _))

lemma fintypeZero_finElim_one_sub (hh : ∀ 𝓕 p j, hyp 𝓕 p j → ExistsExistsBoolAnd 𝓕 p j) {a : ℕ} (hL : card (fn297 D arg74) = 2 ^ a)
    (hL2 : 2 ≤ card (fn297 D arg74))
    (mul2 : (card (finElimEq D arg74) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × fn297 D arg74 × fn297 D arg74)) (c : ℕ) :
    ∃ t f, FintypeZeroIsValidImpLeLeImp hyp D (finElimEq D arg74) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  have hδ : (0 : ℝ) < 40960⁻¹ := by norm_num
  have h14 : card (BoolCube a) = 2 ^ a := by simp
  obtain ⟨c₁, merge⟩ := existsFintype_add_mul_pred D (BoolCube a) (fn297 D arg74) (Fin (2 * card D + 1)) (by simp)
    (Fintype.equivOfCardEq (h14.trans hL.symm)) c hδ
  obtain ⟨c₂, cross⟩ := star D arg74 c₁ hδ
  obtain ⟨t, h₁, x2, hd, x3, x4⟩ : ∃ t, c₁ ≤ t ∧ c₁ * c₂ + c₂ ≤ t ∧ card D + 1 ≤ t ∧
      card D * c₁ + 2 * (card (finElimEq D arg74) * c₂) ≤ t ∧ 6 + c₂ * (card D * c₁ + 3) ≤ t :=
    ⟨c₁ + (c₁ * c₂ + c₂) + (card D + 1) + (card D * c₁ + 2 * (card (finElimEq D arg74) * c₂)) + (6 + c₂ * (card D * c₁ + 3)),
      by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨t, Module.finrank (ZMod 2) (Fin (2 * card D + 1) → BoolCube a),
    fun 𝒜 nR N K n2 s B h10 Φ ok hy x5 sd hΦ H => ?_⟩
  have hX := H.zero_le68
  obtain ⟨X, _, _, π, Ψ, x6, sym, state, field18⟩ := H
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ := unfold sym (sd.mul_lt_pow (by omega))
  obtain ⟨h9, x7, x8⟩ := merge 𝒜 X X' π π' ε v nR N K B Ψ lift state (sd.mul_add_one_lt h₁) (field18.trans hΦ)
  have fn230 : (card X' : ℝ) * 2 ≤ h10 :=
    le_trans (by exact_mod_cast card_mul_le_card (hL2.trans_eq (hL.trans h14.symm)) ε) x6
  have h15 : (card X' : ℝ) ≤ h10 := by linarith
  have hXB : card X' ≤ B := by exact_mod_cast h15.trans sd.nodes
  have h16 := mul_le_one_add hδ.le h15 field18 x8
  rw [← Fintype.card_prod, ← Fintype.card_prod] at h16
  have load : c₂ * (c₁ * (K + 1) + 1) ≤ t * (K + 1) := le_trans (by nlinarith) (Nat.mul_le_mul_right _ x2)
  have state₂ := cross 𝒜 X' π' nR _ _ ((card D * c₁ + 2) * B) h9 ok (by omega)
    (hh _ _ _ (hy _ (Nat.le_add_right _ _) (by omega))) x7 (load.trans_lt sd.load)
    (h16.trans (one_add_mul_add_mul_pow_le hδ.le (by norm_num) hX sd.nodes hΦ)) sd.le284
    (sd.mul_le23 (Nat.mul_le_mul (by omega) hXB) (by omega))
  have count : N + 6 * B + c₂ * ((card D * c₁ + 2) * B + card X') ≤ N + t * B :=
    calc N + 6 * B + c₂ * ((card D * c₁ + 2) * B + card X') ≤ N + 6 * B + c₂ * ((card D * c₁ + 2) * B + B) := by gcongr
      _ = N + (6 + c₂ * (card D * c₁ + 3)) * B := by ring
      _ ≤ N + t * B := by gcongr
  obtain ⟨Y, _, e, h8, comm⟩ := pred_finElim_eq_gt (arg74 := arg74) sym'
  refine ⟨X', _, ‹_›, _, _, by linarith, ⟨Y, _, e, h8.trans (Nat.le_mul_of_pos_left _ (by omega)), comm⟩,
    (state₂.fn37 (.refl _)).mono (by omega) (by gcongr; omega) count load le_rfl, ?_⟩
  have h17 : 0 ≤ Φ := le_trans (mul_nonneg (by positivity) state.zero_le29) field18
  exact mul_one_add_mul_div_add_mul hδ.le (by norm_num) x7.zero_le29 h17 h15 (by positivity) (sd.le_mul_mul (by omega)) mul2 x3 h16

lemma zero_lt_card_finElim (hh : ∀ 𝓕 p j, hyp 𝓕 p j → ExistsExistsBoolAnd 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) :
    ∃ σ, 0 < card (finElimEq D (Fin σ)) ∧ 40960 * card (finElimEq D (Fin σ)) ≤ (40960 * card D) ^ 5 ∧
      ∀ c, ∃ t f, FintypeZeroIsValidImpLeLeImp hyp D (finElimEq D (Fin σ)) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  obtain ⟨a, σ, ha, h6, h2⟩ := aux131 hD
  have hL : card (fn297 D (Fin σ)) = 2 ^ a := by rw [card_eq_mul_card, Fintype.card_fin, ha]
  have x2 := Nat.mul_pos hD hD
  have hσ : 0 < σ := by omega
  refine ⟨σ, lt_of_lt_of_le ?_ card_finElim_add_card.2, mul_card_finElim_le (hL ▸ h6), fintypeZero_finElim_one_sub hh hL (by omega)
    (card_finElim_le_one (hL ▸ h6) (by rwa [hL, Fintype.card_fin]))⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  positivity

end
end CoreLib.Counting.NSAux
