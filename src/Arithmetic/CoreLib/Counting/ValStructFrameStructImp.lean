module

public import Arithmetic.CoreLib.Counting.ValStructFrameFlatAndStruct
public import Arithmetic.CoreLib.Counting.ExistsFintypeMulCardAddCardFinAbbrevAdd
import Arithmetic.CoreLib.Counting.Lemmas10
import Arithmetic.CoreLib.Counting.FintypeCardStructAddZero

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

def mulDimOfMul (C K L v u : ℕ) : F670928AddEq :=
  ⟨3 * L, C * K * L * v * dimOf u, C * K * L * v * dimOf u, 0, C * L * v⟩

def Imp (x C C' : ℕ) : Prop := ∀ (V : Val) (Struct60 : Frame) (T h i₀ i₁ v₀ K n : ℕ), FlatAndLe V Struct60 x C T h i₀ i₁ v₀ K n →
  ∀ (i W N k τ w L v : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 k + 1 → N ≤ 2 ^ k → C' * (τ + k + T) ^ 5 ≤ w →
    n ∣ w → W * 2 ^ k * (x ^ L * w) ≤ v → 2 ^ (T / 2 + C') * 2 ^ k * (x ^ L * w) ≤ v → C' * v₀ ≤ v →
    C' * v ≤ 2 ^ T → FintypeCardLe8 Struct60 T h i (mulDimOfMul C' K L v (x ^ L * w)) W N τ (x ^ L * w)

theorem fn134 {x c c₂ C : ℕ} (h1 : 2 ≤ c) (h2 : c ^ 8 ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C) (h5 : 2 ≤ c₂)
    (H : ValStructFrameFlatAndStruct x c c₂ C) :
    ∃ C', Imp x C C' := by
  obtain ⟨A, hA⟩ : ∃ A, A = C + 5 * 10 ^ 15 + 2004 * (2 * C + 7) ^ 2 := ⟨_, rfl⟩
  refine ⟨(8 * C + 28) ^ 5 + C * (2 * C + 12) + 2 * A + 3 * C + 48, ?_⟩
  generalize hC' : (8 * C + 28) ^ 5 + C * (2 * C + 12) + 2 * A + 3 * C + 48 = C'
  intro V Struct60 T h i₀ i₁ v₀ K n E i W N k τ w L v hi hi' hL hN hw hn hW fn94 hv₀ hT
  obtain ⟨hF, -, powLe, -, -, K0, -⟩ := id E
  have hx : 64 * c ≤ x :=
    calc 64 * c ≤ c ^ 7 * c := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left h1 7))
      _ ≤ x := by rwa [← pow_succ]
  obtain ⟨S, hS⟩ : ∃ S, S = τ + k + T := ⟨_, rfl⟩
  rw [← hS] at hw
  have le_mul_pow_mul_and : ∀ a ≤ C', a * S ≤ w := fun a ha => (Nat.mul_le_mul ha (Nat.le_self_pow (by norm_num) S)).trans hw
  have h8 : C ≤ C * S := Nat.le_mul_of_pos_right _ (by omega)
  have tags : (τ + 2 * (k + 2 * C + 5) + 2 * (k + 2 * C + 5) + 4) ^ 5 ≤ w :=
    calc _ ≤ ((8 * C + 28) * S) ^ 5 := Nat.pow_le_pow_left (by rw [add_mul, mul_assoc]; omega) 5
      _ ≤ C' * S ^ 5 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ w := hw
  have addr : C * (k + 2 * C + 5 + 6) ≤ w :=
    calc _ ≤ C * ((2 * C + 12) * S) := Nat.mul_le_mul_left _ (by rw [add_mul, mul_assoc]; omega)
      _ ≤ w := by rw [← mul_assoc]; exact le_mul_pow_mul_and _ (by omega)
  have many : 2 ^ (T / 2 + C) * 2 ^ (k + 2 * C + 5) * (x ^ L * w) ≤ v := by
    refine le_trans (Nat.mul_le_mul_right _ ?_) fn94
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨y, hy⟩ : ∃ y, y = K * v * dimOf (x ^ L * w) := ⟨_, rfl⟩
  have h6 : v ≤ y := hy ▸ (Nat.le_mul_of_pos_left _ K0).trans (Nat.le_mul_of_pos_right _ (NSDimOfLe.zero_lt_dimOf _))
  have all := NSDimOfLe.mul_mul3 (M := A * y) H E hx (by omega) (by omega) ((Nat.le_self_pow two_ne_zero c₂).trans h3)
    ((Nat.mul_le_mul_right _ (by omega)).trans hv₀) ((Nat.mul_le_mul_right _ (by omega)).trans hT)
    (B := k + 2 * C + 5) (by omega) (Nat.le_add_left _ τ) tags addr hn
    ((Nat.mul_le_mul_left _ (by omega)).trans (le_mul_pow_mul_and 48 (by omega))) many
    (hy ▸ Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul (by omega) h6) L i W N k τ hi hi' hN
    (by have := Nat.lt_pow_succ_log_self one_lt_two k; rw [hL]; omega) (by omega) (by omega) le_rfl hW
  have fn224 : (L + 1) * (A * y) ≤ C' * K * L * v * dimOf (x ^ L * w) :=
    calc (L + 1) * (A * y) ≤ 2 * L * (A * y) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * A * (L * y) := by ring
      _ ≤ C' * (L * y) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [hy]; ring
  exact NSDimOfLe.fintypeCard_struct3 all ⟨le_rfl, fn224, fn224, le_rfl, Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))⟩
    (hF.aux36 hi (by omega) hi')

def ValStructFrameStructImp (x C C' : ℕ) : Prop := ∀ (V : Val) (Struct60 : Frame) (T h i₀ i₁ v₀ K n : ℕ), FlatAndLe V Struct60 x C T h i₀ i₁ v₀ K n →
  ∀ (i N τ u v L : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 T + 1 → (τ + T) ^ C' ≤ u → N * u ≤ v →
    2 ^ (3 * T / 4 + C') * u ≤ v → C' * v₀ ≤ v → C' * v ≤ 2 ^ T →
    FintypeCardLe11 Struct60 T h i (mulDimOfMul C' K L v u + ⟨0, 0, 0, v / u * (τ + T) ^ 11, 0⟩) N τ u

theorem valStruct {x C C' : ℕ} (h1 : 2 ≤ x) (H : Imp x C C') : ∃ C'', ValStructFrameStructImp x C C'' := by
  refine ⟨10 ^ 6 * C' + 10 ^ 19 + 2 * x, ?_⟩
  generalize hC'' : 10 ^ 6 * C' + 10 ^ 19 + 2 * x = C''
  intro V Struct60 T h i₀ i₁ v₀ K n E i N τ u v L hi hi' hL hu hN fn94 hv₀ hT
  obtain ⟨hF, -, powLe, n0, x2, K0, -⟩ := id E
  have powerOf : ∀ e ≤ C'', (τ + T) ^ e ≤ u := fun e he => (Nat.pow_le_pow_right (by omega) he).trans hu
  have u0 : 0 < u := powerOf 0 (by omega)
  have h8 : v / u * u ≤ v := Nat.div_mul_le_self v u
  have h9 : v / u ≤ v := Nat.div_le_self v u
  have small : ∀ a ≤ C'', a * v ≤ 2 ^ T := fun a ha => (Nat.mul_le_mul_right _ ha).trans hT
  have le24 : ∀ e ≤ 3 * T / 4 + C'', 2 ^ e * u ≤ v := fun e he =>
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos he)).trans fn94
  obtain ⟨W, k, hk, hW, red⟩ := NSDimOfLe.fintypeCard_struct_add_zero (V := V) (Struct60 := Struct60) (h := h) (i := i) powLe
    ((Nat.le_div_iff_mul_le u0).2 hN) ((Nat.le_div_iff_mul_le u0).2 (le24 _ (by omega)))
    (by have := small 16 (by omega); omega) (powerOf 12 (by omega)) h8 (by have := small 1 (by omega); omega)
  have hL' : Nat.log 2 k + 1 ≤ L := hL ▸ Nat.succ_le_succ (Nat.log_mono_right (by omega))
  obtain ⟨w, powMulField, mul_le_add5, h10, x3⟩ := NSDimOfLe.dvd_and_le_pow (x := x) (C := C') (u := u) (by omega) (by omega) n0 x2 (hL ▸ hL')
    ((Nat.pow_le_pow_left (Nat.le_add_left T τ) _).trans (powerOf _ (by omega)))
  generalize hl : Nat.log 2 k + 1 = l at hL' mul_le_add5 h10
  have inner := H V Struct60 T h i₀ i₁ v₀ K n E i W (2 ^ k) k k w l (49152 * v) hi (by omega) hl.symm le_rfl
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)).trans x3) powMulField
    (calc W * 2 ^ k * (x ^ l * w) ≤ 24576 * (v / u) * (2 * u) := Nat.mul_le_mul hW h10
      _ = 49152 * (v / u * u) := by ring
      _ ≤ 49152 * v := by omega)
    (calc 2 ^ (T / 2 + C') * 2 ^ k * (x ^ l * w) ≤ 2 ^ (T / 2 + C') * 2 ^ k * (2 * u) := Nat.mul_le_mul_left _ h10
      _ = 2 ^ (T / 2 + C' + k + 1) * u := by ring
      _ ≤ v := le24 _ (by omega)
      _ ≤ 49152 * v := by omega)
    (((Nat.mul_le_mul_right _ (by omega)).trans hv₀).trans (by omega))
    (by rw [← mul_assoc]; exact small _ (by omega))
  have out := red _ (hF.aux36 hi (by omega) (show i + 3 * l ≤ i₁ by omega)) (NSDimOfLe.fintypeCard_struct inner le_rfl le_rfl le_rfl mul_le_add5)
  have h6 : v ≤ K * L * v * dimOf u :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos K0 (by omega))).trans (Nat.le_mul_of_pos_right _ (NSDimOfLe.zero_lt_dimOf u))
  have fn224 : C' * K * l * (49152 * v) * dimOf (x ^ l * w) + 10 ^ 19 * v ≤ C'' * K * L * v * dimOf u + 0 :=
    calc C' * K * l * (49152 * v) * dimOf (x ^ l * w) + 10 ^ 19 * v
        ≤ C' * K * L * (49152 * v) * (8 * dimOf u) + 10 ^ 19 * (K * L * v * dimOf u) := by
          gcongr; exact (NSDimOfLe.dimOf_le_dimOf2 h10).trans (NSDimOfLe.dimOf_mul_le_mul u)
      _ = (393216 * C' + 10 ^ 19) * (K * L * v * dimOf u) := by ring
      _ ≤ C'' * (K * L * v * dimOf u) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  refine NSDimOfLe.fintypeCard_struct2 out ⟨?_, fn224, fn224, le_rfl, ?_⟩ (hF.aux36 hi (by omega) hi')
  · show 3 * l + 0 ≤ 3 * L + 0
    omega
  · calc C' * l * (49152 * v) + 0 = 49152 * C' * l * v := by ring
      _ ≤ C'' * L * v := by gcongr; omega

end
end CoreLib.Counting
