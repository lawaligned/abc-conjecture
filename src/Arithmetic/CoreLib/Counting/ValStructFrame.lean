module

public import Arithmetic.CoreLib.Counting.ValStructFrameStructImp
public import Arithmetic.CoreLib.Counting.ExistsFintypePowMulAddOneMulCard
import Arithmetic.CoreLib.Counting.PowLogAddOne

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def ValStructFrame (e x C C' : ℕ) : Prop := ∀ (V : Val) (Struct60 : Frame) (T h i₀ i₁ v₀ K n : ℕ), FlatAndLe V Struct60 x C T h i₀ i₁ v₀ K n →
  ∀ (i W k k₀ z lam v : ℕ), i₀ ≤ i → i + lam ≤ i₁ → k ≤ T → k ^ 2 ≤ z ^ e → C' ≤ z → (Nat.log 2 T + 2) ^ C' ≤ lam →
    C' * (n + (Nat.log 2 T + 2) ^ 2) ≤ k₀ → W * 2 ^ (2 * k) * (k + 1) ≤ v → 2 ^ (T / 2 + 2 * k + k₀) * T ^ C' ≤ v →
    C' * v₀ ≤ v → z ^ 2 * lam * v ≤ 2 ^ T →
    FintypeCardLe9 Struct60 T h i ⟨lam, z ^ 2 * lam * K * v, z ^ 2 * lam * K * v * (k₀ + 1) ^ 2, 0, z ^ 2 * lam * v⟩ W (2 ^ (2 * k)) k

open NSImpImp4 in
theorem valStruct2 {e x c c₂ C C' : ℕ} (h0 : 1 ≤ e) (h1 : 2 ≤ c) (h2 : c ^ e ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C)
    (h5 : 2 ≤ c₂) (H : ValStructFrameFlatAndStruct x c c₂ C) (H' : Imp x C C') : ∃ C'', ValStructFrame e x C C'' := by
  have h6 : c ≤ x := (Nat.le_self_pow (by omega) c).trans h2
  have h8 : 60 ≤ addMul2 C := Nat.le_add_left _ _
  obtain ⟨r, μ, x2, μ2, hX, hA⟩ := zero_lt_and_le_and_mul_le (32 * (2 * addMul2 C + 1)) (4 * addMul2 C + 2) (by omega) (by omega)
    (h1.trans h6) h2
  obtain ⟨A, eA⟩ : ∃ A, A = 32 * (2 * addMul2 C + 1) * c ^ r := ⟨_, rfl⟩
  obtain ⟨x3, eβ⟩ : ∃ g, g = 2 * x + (C' + 1) + 11 := ⟨_, rfl⟩
  obtain ⟨γ, eγ⟩ : ∃ γ, γ = r * C + 1 + (mulAddMulAddOneLemma C μ * 4 * c₂ ^ r + x3) := ⟨_, rfl⟩
  obtain ⟨D₁, h9⟩ : ∃ D₁, D₁ = 8 * mulAddMulAddOneLemma C μ * x ^ r * addMul2 C := ⟨_, rfl⟩
  obtain ⟨δ, h10⟩ : ∃ δ, δ = (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * (x3 + (x ^ r * addMul2 C + 1) + 1) ^ 3 * D₁ := ⟨_, rfl⟩
  obtain ⟨C'', x4, h11, h14, oneLemmaFintype, x5, x6⟩ : ∃ C'', γ * μ ≤ C'' ∧ A ≤ C'' ∧ δ + 4 ≤ C'' ∧ 3 * r + 6 + 2 ≤ C'' ∧
      2 * (C' + 1) ≤ C'' ∧ C ≤ C'' := ⟨γ * μ + A + (δ + 4) + (3 * r + 8) + 2 * (C' + 1) + C, by omega⟩
  refine ⟨C'', fun V Struct60 T h i₀ i₁ v₀ K n E i W k k₀ z lam v hi hi' hk hz x7 isHomogeneousSubOne2 hk₀ hv1 x8 x9 x10 => ?_⟩
  have h15 : 10 ^ 8 ≤ T := E.2.2.1
  have n0 : 0 < n := E.2.2.2.1
  have A2 : 2 ≤ A := eA ▸ le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨l, el⟩ : ∃ l, l = Nat.log 2 T + 2 := ⟨_, rfl⟩
  rw [← el] at isHomogeneousSubOne2 hk₀
  have addOneMulAddField : 3 ≤ l := by have := Nat.log_pos one_lt_two (show 2 ≤ T by omega); omega
  have hT : T ≤ 2 ^ l := (Nat.lt_pow_succ_log_self one_lt_two T).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have h16 : ∀ a, a ≤ C'' → l ^ a ≤ lam := fun a ha => (Nat.pow_le_pow_right (by omega) ha).trans isHomogeneousSubOne2
  have hβ := pow_add_one_mul_pow_le_pow (x := x) (a := C' + 1) addOneMulAddField hT E.2.2.2.2.1
  rw [← eβ] at hβ
  have powMulField : (C' + 1) * (7 * T) ^ 5 ≤ n * ((C' + 1) * (7 * T) ^ 5) := Nat.le_mul_of_pos_left _ n0
  have mul_le_add5 : T ≤ (C' + 1) * (7 * T) ^ 5 :=
    (le_trans (by omega) (Nat.le_self_pow (by omega) (7 * T))).trans (Nat.le_mul_of_pos_left _ C'.succ_pos)
  have h17 : n ∣ n * ((C' + 1) * (7 * T) ^ 5) := dvd_mul_right _ _
  generalize n * ((C' + 1) * (7 * T) ^ 5) = w₀ at *
  have hΛ : dimOf (x ^ (l + 1) * w₀ * (x ^ r * (addMul2 C * T))) ≤ (x3 + (x ^ r * addMul2 C + 1) + 1) ^ 3 * l ^ 3 := by
    refine dimOfLe (by omega) ?_
    rw [add_mul, add_one_mul, pow_add 2, pow_add 2, ← mul_assoc (x ^ r)]
    gcongr
    exact le_pow_mul2 (by omega) _
  have h18 : n + l ^ 2 ≤ γ * (n + l ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
  have h19 : γ * l ≤ γ * (n + l ^ 2) := Nat.mul_le_mul_left _ (le_add_left (Nat.le_self_pow two_ne_zero l))
  have h20 : γ ≤ γ * l := Nat.le_mul_of_pos_right _ (by omega)
  have h22 : mulAddMulAddOneLemma C μ * (4 * (x ^ (l + 1) * w₀) * c₂ ^ r) ≤ 2 ^ (γ * (n + l ^ 2)) :=
    calc _ = mulAddMulAddOneLemma C μ * 4 * c₂ ^ r * (x ^ (l + 1) * w₀) := by ring
      _ ≤ 2 ^ (mulAddMulAddOneLemma C μ * 4 * c₂ ^ r * l) * 2 ^ (x3 * l) := Nat.mul_le_mul (le_pow_mul2 (by omega) _) hβ
      _ ≤ 2 ^ (γ * l) := by rw [← pow_add, ← add_mul]; gcongr; omega
      _ ≤ _ := Nat.pow_le_pow_right two_pos h19
  have h24 : C'' ≤ k₀ := (Nat.le_mul_of_pos_right _ (by omega)).trans hk₀
  have Lv := heightFn H H' E (by omega) h6 h4 (by omega) (l := l + 1) (κ := γ * (n + l ^ 2)) (k₀ := k₀)
    (W₀ := 2 ^ (T / 2 + k₀)) x2 (by omega) hX (by omega) h17 (le_trans (by gcongr; omega) powMulField) (mul_le_add5.trans powMulField) le_rfl
    (le_trans (by rw [mul_right_comm]; gcongr) hk₀) (by omega) (by omega) h22
    (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_right two_pos (by omega)) le_rfl
  rw [← eA, ← h9] at Lv
  have x11 := one_le_dimOf (x ^ (l + 1) * w₀ * (x ^ r * (addMul2 C * T)))
  generalize dimOf (x ^ (l + 1) * w₀ * (x ^ r * (addMul2 C * T))) = Λ at *
  obtain ⟨D, field25⟩ : ∃ D, D = (r * C + 2 + 2 * C' * (l + 1) + 3 * 10 ^ 8) * Λ * D₁ := ⟨_, rfl⟩
  rw [← field25] at Lv
  have D1 : 4000 * (addMul2 C + 1) ≤ D :=
    calc 4000 * (addMul2 C + 1) ≤ (0 + 3 * 10 ^ 8) * 1 * (8 * 1 * 1 * addMul2 C) := by omega
      _ ≤ D := by
          rw [field25, h9]
          gcongr
          exacts [Nat.zero_le _, Nat.succ_pos _, Nat.one_le_pow _ _ (by omega)]
  have D2 : D ≤ lam :=
    calc D ≤ (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * l * ((x3 + (x ^ r * addMul2 C + 1) + 1) ^ 3 * l ^ 3) * D₁ := by
          rw [field25]
          gcongr
          have a1 : r * C + 2 + 3 * 10 ^ 8 ≤ (r * C + 2 + 3 * 10 ^ 8) * l := Nat.le_mul_of_pos_right _ (by omega)
          have a2 : C' * (l + 1) ≤ C' * (2 * l) := Nat.mul_le_mul_left _ (by omega)
          linarith
      _ = δ * l ^ 4 := by rw [h10]; ring
      _ ≤ l ^ δ * l ^ 4 := Nat.mul_le_mul_right _ (mul_add_one_mul_pow_add (by omega) δ)
      _ ≤ lam := by rw [← pow_add]; exact h16 _ h14
  have hj : (Nat.log μ k + 1) * (3 * r + 3 * (l + 1)) ≤ lam :=
    calc _ ≤ l * ((3 * r + 6) * l) := by
          have a1 := (Nat.log_anti_left (n := k) one_lt_two μ2).trans (Nat.log_mono_right hk)
          have a2 : r ≤ r * l := Nat.le_mul_of_pos_right _ (by omega)
          exact Nat.mul_le_mul (by omega) (by linarith)
      _ = (3 * r + 6) * l ^ 2 := by ring
      _ ≤ l ^ (3 * r + 6) * l ^ 2 := Nat.mul_le_mul_right _ (mul_add_one_mul_pow_add (by omega) _)
      _ ≤ lam := by rw [← pow_add]; exact h16 _ oneLemmaFintype
  have hg := pow_log_add_one (μ := μ) h0 (eA ▸ hA) hz (by omega) (h11.trans x7)
  have P0 : 0 < 2 ^ (2 * k) * (k + 1) := by positivity
  have h25 : W ≤ v / (2 ^ (2 * k) * (k + 1)) := (Nat.le_div_iff_mul_le P0).2 (mul_assoc W _ _ ▸ hv1)
  have h26 : 2 ^ (T / 2 + k₀) ≤ v / (2 ^ (2 * k) * (k + 1)) := by
    refine (Nat.le_div_iff_mul_le P0).2 (le_trans ?_ x8)
    rw [← mul_assoc, ← pow_add, add_right_comm]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 2 ≤ C'' by omega)))
    have := Nat.mul_le_mul_right T (show 2 ≤ T by omega)
    rw [sq]; omega
  have h27 := Nat.div_mul_le_self v (2 ^ (2 * k) * (k + 1))
  have h28 := Nat.lt_mul_div_succ v P0
  generalize v / (2 ^ (2 * k) * (k + 1)) = W' at *
  have h29 : 2 ^ (2 * k) * (k + 1) ≤ W' * (2 ^ (2 * k) * (k + 1)) :=
    Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by positivity) h26)
  rw [mul_add_one, mul_comm _ W'] at h28
  rw [← mul_assoc W'] at h27 h28 h29
  change fn269 W' k ≤ v at h27
  have h30 : v ≤ 2 * fn269 W' k := by rw [fn269]; omega
  have y : A ^ (Nat.log μ k + 1) * D * fn269 W' k ≤ z ^ 2 * lam * v := by gcongr
  have h33 : K * (A ^ (Nat.log μ k + 1) * D * fn269 W' k) ≤ z ^ 2 * lam * K * v :=
    (Nat.mul_le_mul_left K y).trans (le_of_eq (by ring))
  have B := mul_mul3 Lv E.1 E.2.2.2.2.2.1 (by omega) (by omega) A2 D1 (Nat.log μ k + 1) i W' k hi (by omega)
    (Nat.lt_pow_succ_log_self μ2 k) hk h26 (by have := Nat.mul_le_mul_right v₀ x5; linarith) (y.trans x10)
  exact FintypeCardLe9.mono B ⟨hj, h33, Nat.mul_le_mul_right _ h33, le_rfl, y⟩ (flat_add E.1 hi hi') h25 le_rfl
    (Nat.le_mul_of_pos_left _ (by omega))

end
end CoreLib.Counting
