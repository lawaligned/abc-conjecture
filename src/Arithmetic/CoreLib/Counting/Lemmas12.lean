module

public import Arithmetic.CoreLib.Counting.FintypeCardStructMulZeroMul

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NSImpImp4

variable {V : Val} {Struct60 : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

def fn269 (W k : ℕ) : ℕ := W * 2 ^ (2 * k) * (k + 1)

def ImpImp6 (V : Val) (Struct60 : Frame) (T h i₀ i₁ K b μ e A E D k₀ W₀ v₁ : ℕ) : Prop :=
  ∀ i W k, i₀ ≤ i → k₀ < k → k ≤ T → W₀ ≤ W → v₁ ≤ fn269 W k → D * fn269 W k ≤ 2 ^ T →
    ∃ W', W ≤ W' ∧ fn269 W k ≤ fn269 W' (k / μ) ∧ 2 * fn269 W' (k / μ) ≤ A * fn269 W k ∧
      ∀ p : F670928AddEq, i + (p.f670928 + E) ≤ i₁ → FintypeCardLe9 Struct60 T h (i + e) p W' (2 ^ (2 * (k / μ))) (b * (k / μ)) →
        FintypeCardLe9 Struct60 T h i (p + mulZeroSection K E (D * fn269 W k)) W (2 ^ (2 * k)) (b * k)

lemma aux464 {γ L k k' : ℕ} (h11 : 0 < γ) (h6 : 0 < L) (h : L * γ ≤ 2 ^ k') (hk : k' ≤ k) :
    ∃ B G, 0 < B ∧ 0 < G ∧ L * 2 ^ k' ≤ B ∧ γ * B ≤ 2 ^ (2 * k') ∧ G * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) ∧
      4 * 2 ^ (2 * k) ≤ G * (γ * B) ∧ G * (γ * B) ≤ 8 * 2 ^ (2 * k) := by
  have e : 2 ^ (2 * (k - k') + 3) * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) := by
    rw [← pow_add, show 8 = 2 ^ 3 from rfl, ← pow_add]; congr 1; omega
  have h1 : L * 2 ^ k' ≤ 2 ^ (2 * k') / γ := by
    rw [Nat.le_div_iff_mul_le h11, two_mul, pow_add, mul_right_comm]; gcongr
  have h2 := Nat.mul_div_le (2 ^ (2 * k')) γ
  have h3 := Nat.lt_mul_div_succ (2 ^ (2 * k')) h11
  have h8 : 0 < 2 ^ (2 * k') / γ := lt_of_lt_of_le (by positivity) h1
  generalize 2 ^ (2 * k') / γ = B at *
  have h4 : 2 ^ (2 * k') ≤ 2 * (γ * B) := by nlinarith
  refine ⟨B, _, h8, by positivity, h1, h2, e, ?_, e ▸ Nat.mul_le_mul_left _ h2⟩
  have := Nat.mul_le_mul_left (2 ^ (2 * (k - k') + 3)) h4
  rw [e, mul_left_comm] at this
  omega

def mulAddMulAddOneLemma (C μ : ℕ) : ℕ := 2 * μ * addMul2 C + 1

lemma addMul_mul_add_one {μ X k k' : ℕ} (h9 : 0 < μ) (h10 : 0 < k') (h1 : μ * k' ≤ k) (h2 : k ≤ 2 * μ * k')
    (hX : (4 * addMul2 C + 2) * μ ≤ X) : addMul2 C * k + 1 ≤ mulAddMulAddOneLemma C μ * k' ∧ mulAddMulAddOneLemma C μ * k' + addMul2 C * k + 1 ≤ X * k' ∧
      mulAddMulAddOneLemma C μ * (k' + 1) ≤ 2 * (2 * addMul2 C + 1) * (k + 1) := by
  have a1 := Nat.mul_le_mul_left (addMul2 C) h2
  have a2 := Nat.mul_le_mul_left (addMul2 C) h1
  have a3 := Nat.mul_le_mul_right k' hX
  have h11 : k' ≤ μ * k' := Nat.le_mul_of_pos_left _ h9
  have h14 : mulAddMulAddOneLemma C μ * (k' + 1) ≤ mulAddMulAddOneLemma C μ * (2 * k') := Nat.mul_le_mul_left _ (by omega)
  rw [mulAddMulAddOneLemma] at *
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma heightFn (H : ValStructFrameFlatAndStruct x c c₂ C) (H' : Imp x C C') (E : FlatAndLe V Struct60 x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (h11 : c ≤ x)
    (xC : x ≤ C) (h14 : 1 ≤ c₂) {r μ l w₀ Λ κ k₀ W₀ v₁ : ℕ} (h15 : 0 < r) (h9 : 0 < μ)
    (hX : (4 * addMul2 C + 2) * μ ≤ x ^ r) (hl : Nat.log 2 T + 3 ≤ l) (hn : n ∣ w₀) (hw₀ : C' * (7 * T) ^ 5 ≤ w₀)
    (hT₀ : T ≤ w₀) (hΛ : dimOf (x ^ l * w₀ * (x ^ r * (addMul2 C * T))) ≤ Λ) (hκ : κ * μ ≤ k₀) (h16 : n ≤ κ)
    (h17 : r * C + 1 ≤ κ) (h18 : mulAddMulAddOneLemma C μ * (4 * (x ^ l * w₀) * c₂ ^ r) ≤ 2 ^ κ) (hW₁ : 2 ^ (T / 2 + C) ≤ W₀)
    (hW₂ : 2 ^ (T / 2 + C') ≤ W₀) (hv₁ : (C' + 1) * v₀ ≤ v₁) :
    ImpImp6 V Struct60 T h i₀ i₁ K (addMul2 C) μ (3 * r) (32 * (2 * addMul2 C + 1) * c ^ r) (3 * r + 3 * l)
      ((r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * (8 * mulAddMulAddOneLemma C μ * x ^ r * addMul2 C)) k₀ W₀ v₁ := by
  intro i W k hi hk x2 hW fn94 hD
  have h19 : 10 ^ 8 ≤ T := E.2.2.1
  have K1 : 1 ≤ K := E.2.2.2.2.2.1
  have x1 : 1 ≤ x := c1.trans h11
  have h20 : 1 ≤ Λ := (one_le_dimOf _).trans hΛ
  have h22 : 60 ≤ addMul2 C := Nat.le_add_left _ _
  have h24 : κ ≤ k / μ := (Nat.le_div_iff_mul_le h9).2 (by omega)
  have x3 := Nat.mul_div_le k μ
  have x4 := Nat.lt_mul_div_succ k h9
  generalize k / μ = k' at *
  have h10 : 0 < k' := by omega
  have h25 : k ≤ 2 * μ * k' := by linarith [Nat.mul_le_mul_left μ h10]
  have h26 : k' ≤ k := (Nat.le_mul_of_pos_left _ h9).trans x3
  obtain ⟨l1, field51, addOneMulAddField⟩ := addMul_mul_add_one h9 h10 x3 h25 hX
  obtain ⟨w, powMulField, mul_le_add5, x5, x6, x7⟩ := dvd_and_mul_le (C := C) (r := r) E.2.2.2.1 (h16.trans h24) (h17.trans h24)
  have h6 : 0 < mulAddMulAddOneLemma C μ := Nat.succ_pos _
  generalize mulAddMulAddOneLemma C μ = L at *
  have h27 : 0 < w₀ := by omega
  have h28 : T ≤ x ^ l * w₀ := hT₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨β, hβ⟩ : ∃ β, β = x ^ l * w₀ := ⟨_, rfl⟩
  rw [← hβ] at hΛ h18 h28
  have h29 : 0 < β := by omega
  obtain ⟨B, G, h8, x8, g1, g2, h30, h33, h34⟩ := aux464 (by positivity) h6
    (h18.trans (Nat.pow_le_pow_right two_pos h24)) h26
  obtain ⟨g, hg⟩ : ∃ g, g = c₂ ^ r * G * (2 * B) * β := ⟨_, rfl⟩
  rw [show G * (4 * β * c₂ ^ r * B) = 2 * g by rw [hg]; ring] at h33 h34
  obtain ⟨b, hb⟩ : ∃ b, b = x ^ r * w := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 8 * L * x ^ r * addMul2 C * fn269 W k := ⟨_, rfl⟩
  rw [mul_assoc (_ * Λ) _ (fn269 W k), ← hR] at hD ⊢
  have h35 : w ≤ addMul2 C * k := le_trans (by omega) (Nat.mul_le_mul_left _ h26)
  have mulPowLe2 : L * k' + addMul2 C * k + 1 ≤ b := field51.trans (hb ▸ Nat.mul_le_mul_left _ x6)
  have mulPow2 : w ≤ b := hb ▸ Nat.le_mul_of_pos_left _ (by positivity)
  have cardFinPowLePow : b ≤ x ^ r * (addMul2 C * T) := by rw [hb]; gcongr; exact h35.trans (by gcongr)
  have addMulAddFieldAdd : b + 4 * k' + (2 * k + 3) ≤ 2 * b := by have := Nat.mul_le_mul_right k h22; omega
  have mulLogAddOneMul : k + 1 ≤ L * k' := by have := Nat.mul_le_mul_right k h22; omega
  have h36 : W * L * (2 * g) * b ≤ R :=
    calc W * L * (2 * g) * b ≤ W * L * (8 * 2 ^ (2 * k)) * (x ^ r * (addMul2 C * (k + 1))) := by
          rw [hb]; gcongr; exact h35.trans (by gcongr; omega)
      _ = R := by rw [hR, fn269]; ring
  have h37 : fn269 W k ≤ W * L * (2 * g) * w :=
    calc fn269 W k = W * 2 ^ (2 * k) * (k + 1) := rfl
      _ ≤ W * (2 * g) * (L * w) := by
          gcongr
          · omega
          · exact mulLogAddOneMul.trans (Nat.mul_le_mul_left _ x6)
      _ = _ := by ring
  have e0 : c ^ r * (W * L * G) * 2 ^ (2 * k') = c ^ r * (W * L) * (8 * 2 ^ (2 * k)) := by rw [← h30]; ring
  have h38 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (addMul2 C * k') ≤ R :=
    calc _ ≤ x ^ r * (W * L) * (8 * 2 ^ (2 * k)) * (addMul2 C * (k + 1)) := by rw [e0]; gcongr; omega
      _ = R := by rw [hR, fn269]; ring
  have h39 : R ≤ Λ * R := Nat.le_mul_of_pos_left _ h20
  have ValStructFrameFlatAndStruct : W ≤ W * L := Nat.le_mul_of_pos_right _ h6
  have h40 : W ≤ W * L * G := ValStructFrameFlatAndStruct.trans (Nat.le_mul_of_pos_right _ x8)
  refine ⟨c ^ r * (W * L * G), h40.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_, ?_, fun p hp MonOneAddDiv => ?_⟩
  · calc fn269 W k = 1 * W * (1 * 2 ^ (2 * k)) * (k + 1) := by rw [fn269]; ring
      _ ≤ c ^ r * W * (8 * 2 ^ (2 * k)) * (L * (k' + 1)) := by
          gcongr
          · exact Nat.one_le_pow _ _ c1
          · norm_num
          · exact mulLogAddOneMul.trans (Nat.mul_le_mul_left _ k'.le_succ)
      _ = _ := by rw [fn269, e0]; ring
  · calc 2 * fn269 (c ^ r * (W * L * G)) k' = 16 * c ^ r * (W * 2 ^ (2 * k)) * (L * (k' + 1)) := by rw [fn269, e0]; ring
      _ ≤ 16 * c ^ r * (W * 2 ^ (2 * k)) * (2 * (2 * addMul2 C + 1) * (k + 1)) := by gcongr
      _ = _ := by rw [fn269]; ring
  have field25 : (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * R =
      (r * C + 2) * Λ * R + 2 * C' * l * Λ * R + 3 * 10 ^ 8 * (Λ * R) := by ring
  have e1 : c₂ ^ r * (W * L * G) * (2 * (2 * B * β)) = W * L * (2 * g) := by rw [hg]; ring
  have e2 : W * L * (2 * (c₂ ^ r * G * (2 * B))) * (x ^ l * (w₀ * b)) = W * L * (2 * g) * b := by rw [hg, hβ]; ring
  have h41 : x ^ l * (w₀ * b) = β * b := by rw [hβ]; ring
  have h42 : c₂ ^ r * (2 * (2 * B * β)) = 4 * β * c₂ ^ r * B := by ring
  have h43 : c₂ ^ r * G * (2 * B) ≤ g := hg ▸ Nat.le_mul_of_pos_right _ h29
  have h44 : 2 * g ≤ 2 ^ (2 * k + 3) := by rw [pow_add]; omega
  have h45 : 2 * (2 * B * β) ≤ 2 ^ (2 * k') := (Nat.le_mul_of_pos_left _ (by positivity)).trans (h42 ▸ g2)
  have v1 : (C' + 1) * v₀ ≤ W * L * (2 * g) * w := hv₁.trans (fn94.trans h37)
  have inlAbbrevFinPow : 0 < b := by omega
  have h46 : dimOf (β * b) ≤ Λ := (dimOf_le_dimOf2 (Nat.mul_le_mul_left _ cardFinPowLePow)).trans hΛ
  have v2 : v₀ ≤ (C' + 1) * v₀ := Nat.le_mul_of_pos_left _ C'.succ_pos
  have v3 : C' * v₀ ≤ (C' + 1) * v₀ := Nat.mul_le_mul_right _ C'.le_succ
  have T1 : C * R ≤ (r * C + 2) * Λ * R :=
    calc C * R = (1 * C + 0) * 1 * R := by ring
      _ ≤ _ := by gcongr <;> omega
  have h47 : C' * (2 * R) ≤ 2 * C' * l * Λ * R :=
    calc C' * (2 * R) = 2 * C' * 1 * 1 * R := by ring
      _ ≤ _ := by gcongr; omega
  have h48 : β ≤ 2 * B * β := Nat.le_mul_of_pos_left _ (by omega)
  have finOptionFin := fintypeCard_struct_add_mulZero H E c1 h11 xC h14 (U := W * L * G) (N := 2 * (2 * B * β)) (R := R) (Λ := Λ) powMulField mul_le_add5 x5 x7 hi
    (by omega) (h42 ▸ g2) (hW₁.trans (hW.trans h40)) (by omega) (e1 ▸ v2.trans v1) (by rw [e1, ← hb]; exact h36)
    h38 (by omega)
    (hb ▸ (dimOf_le_dimOf2 (Nat.le_mul_of_pos_left _ h29)).trans h46) MonOneAddDiv
  have boolOptionBoolFin := fintypeCard_struct_mulZero_mul H' E (i := i + (p.f670928 + 3 * r)) (W := W * L) (N := 2 * (c₂ ^ r * G * (2 * B)))
    (τ := 2 * k + 3) (w := w₀ * b) (R := R) (Λ := Λ) (by omega) (by omega) hl (by positivity)
    (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2 * k + 3 ≤ 3 * T by omega))) (by omega) x1
    (hn.mul_right _) (hw₀.trans (Nat.le_mul_of_pos_right _ inlAbbrevFinPow)) (hW₂.trans (hW.trans ValStructFrameFlatAndStruct))
    (by rw [e2]; exact v3.trans (v1.trans (Nat.mul_le_mul_left _ mulPow2))) (e2 ▸ h36) (by omega) (h41 ▸ h46)
  rw [h41] at boolOptionBoolFin
  rw [← hb, show c₂ ^ r * (W * L * G) = W * (L * (c₂ ^ r * G)) by ring] at finOptionFin
  have x9 := fintypeCard_struct_add_zero_add_zero (N := 2 ^ (2 * k)) (s := 2 * 10 ^ 8 * R) (a := 10 * R) (by positivity) h29 h8
    (by have : 2 * (c₂ ^ r * G * B * β) = g := by rw [hg]; ring
        omega) l1 mulPowLe2 (by omega) (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2 * k' ≤ 4 * k' by omega)))
    (by omega)
    (calc _ ≤ 10 ^ 8 * (2 * L) * W * g * (2 * b) := by rw [← hg]; gcongr; omega
      _ = 2 * 10 ^ 8 * (W * L * (2 * g) * b) := by ring
      _ ≤ _ := by gcongr)
    (calc _ ≤ 10 * L * W * g * (2 * b) := by rw [← hg]; gcongr
      _ = 10 * (W * L * (2 * g) * b) := by ring
      _ ≤ _ := by gcongr) finOptionFin boolOptionBoolFin (flat_add E.1 hi (by simp only [add_f670928_eq_f670928, mulZeroSection]; omega))
  refine FintypeCardLe9.mono x9 ?_ (flat_add E.1 hi (by simp only [add_f670928_eq_f670928, mulZeroSection]; omega)) le_rfl le_rfl le_rfl
  have h49 : Λ * R ≤ K * (Λ * R) := Nat.le_mul_of_pos_left _ K1
  simp only [F670928AddEq.Le, add_f670928_eq_f670928, add_eq_add27, add_eq_add28, add_eq_add29, add_eq_add30, mulZeroSection, field25, mul_add K, mul_left_comm K (3 * 10 ^ 8)]
  omega

end NSImpImp4
end
end CoreLib.Counting
