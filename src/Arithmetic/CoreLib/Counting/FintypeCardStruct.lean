module

public import Arithmetic.CoreLib.Counting.ExistsFintypeMulCardAddCardFinAbbrevAdd

@[expose] public section

namespace CoreLib.Counting.NSDimOfLe
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Fintype (card)
noncomputable section

lemma zero_lt_dimOf (w : ℕ) : 0 < dimOf w := pow_pos (Nat.succ_pos _) 3

lemma dimOf_le_dimOf2 {w w' : ℕ} (e : w ≤ w') : dimOf w ≤ dimOf w' :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right e)) 3

lemma dimOf_mul_le_mul (w : ℕ) : dimOf (2 * w) ≤ 8 * dimOf w := by
  have : Nat.log 2 (2 * w) ≤ Nat.log 2 w + 1 := by
    rcases w.eq_zero_or_pos with rfl | hw
    · simp
    · rw [mul_comm, Nat.log_mul_base one_lt_two hw.ne']
  calc dimOf (2 * w) ≤ (2 * (Nat.log 2 w + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 8 * dimOf w := by rw [mul_pow, dimOf]; norm_num

lemma pow_clog_le_mul {a : ℕ} (h : 0 < a) : 2 ^ Nat.clog 2 a ≤ 2 * a := by
  rcases Nat.eq_or_lt_of_le h with e | e
  · simp [← e]
  · have := Nat.pow_pred_clog_lt_self one_lt_two e
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two e), pow_succ]; omega

variable [V : Val] {Struct60 : Frame} {T h i : ℕ} {p q : F670928AddEq} {W N τ u W' N' τ' u' k b η m : ℕ}

lemma fintypeCard_struct3 (H : FintypeCardLe8 Struct60 T h i p W N τ u) (e : p.Le q) (hF : Struct60.Flat i (i + q.f670928) h) : FintypeCardLe8 Struct60 T h i q W N τ u :=
  fun Q J finAbbrevEq Kv _ _ _ _ a b c d => (H Q J finAbbrevEq Kv a b c d).mono e hF

lemma fintypeCard_struct2 (H : FintypeCardLe11 Struct60 T h i p N τ u) (e : p.Le q) (hF : Struct60.Flat i (i + q.f670928) h) : FintypeCardLe11 Struct60 T h i q N τ u :=
  fun J finAbbrevEq Kv _ _ _ b c d => (H J finAbbrevEq Kv b c d).mono e hF

lemma fintypeCard_struct (H : FintypeCardLe8 Struct60 T h i p W N τ u) (a : W' ≤ W) (b : N' ≤ N) (c : τ' ≤ τ) (d : u' ≤ u) :
    FintypeCardLe8 Struct60 T h i p W' N' τ' u' :=
  fun Q J finAbbrevEq Kv _ _ _ _ a' b' c' d' => H Q J finAbbrevEq Kv (a'.trans a) (b'.trans b) (c'.trans c) (d'.trans d)

lemma fintypeCard_struct_zero_mul (hN : N ≤ 2 ^ k) (hb : τ + u + 2 * k + 4 ≤ b) :
    FintypeCardLe8 Struct60 T h i ⟨0, 0, W * (1002 * (N * b * (k + 1) ^ 2)), 0, 0⟩ W N τ u := by
  intro Q J finAbbrevEq Kv _ _ _ _ hQ tendstoAtTop hτ hu
  refine Box.ofData ?_ fun x => ExistsSignTypeEq.aux5 fun g => ExistsSignTypeEq.aux5 fun q => ExistsSignTypeEq.indic _
  let := Val.fn283
  have one : fn163 (1002 * (N * b * (k + 1) ^ 2)) (eqGt12 (J := J) (finAbbrevEq := finAbbrevEq) (Kv := Kv)) := mul_add_one_pow_eqGt_eq_finAbbrev tendstoAtTop hN (by omega)
  exact ExistsFintypeBoolCube.loc2 (aux523 (card_mul_eq_gt_prod fun q : Q => eq_gt_eq_gt11 one (q, ·)) (Nat.mul_le_mul_right _ hQ))

lemma fintypeCard_struct_add_zero_mul_pow_mul (hN : N ≤ 2 ^ (2 * η)) (hu : (τ + η + 1) ^ 5 ≤ u) (hm : W * 2 ^ (2 * η) * u ≤ m)
    (H : FintypeCardLe8 Struct60 T h i p (W * (2 * 2 ^ η)) (3 * 2 ^ η) η u) :
    FintypeCardLe8 Struct60 T h i (p + ⟨0, 40 * m, 2 * 10 ^ 15 * m + 40 * m, 0, 0⟩) W N τ u := by
  intro Q J finAbbrevEq Kv _ _ _ _ hQ tendstoAtTop hτ fn94
  have h5 : (card finAbbrevEq + η + 1) ^ 5 ≤ u := (Nat.pow_le_pow_left (by omega) 5).trans hu
  have h1 : card finAbbrevEq + η + 1 ≤ u := (Nat.le_self_pow (by norm_num) _).trans h5
  have h6 : card Q * 2 ^ (2 * η) * u ≤ m := le_trans (by gcongr) hm
  refine Box.use ((existsFintype_pow_mul_card2 T η Q J finAbbrevEq Kv (tendstoAtTop.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ ?_ ?_ ?_ fn94)
  · calc 10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card finAbbrevEq + η + 1) ^ 5)
        ≤ 10 ^ 15 * card Q * 2 ^ (2 * η) * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * 10 ^ 15 * (card Q * 2 ^ (2 * η) * u) := by ring
      _ ≤ 2 * 10 ^ 15 * m := Nat.mul_le_mul_left _ h6
  · calc 20 * card Q * 2 ^ (2 * η) * (card Kv + card finAbbrevEq + η + 1)
        ≤ 20 * card Q * 2 ^ (2 * η) * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 40 * (card Q * 2 ^ (2 * η) * u) := by ring
      _ ≤ 40 * m := Nat.mul_le_mul_left _ h6
  · simpa [BoolCube] using hQ
  · simp [BoolCube]
  · simp

lemma fintypeCard_struct_add_zero_mul_add_mul (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (hu : (τ + T) ^ 12 ≤ u) (hm : N' * u ≤ m)
    (hm' : m ≤ 2 ^ T) (H : FintypeCardLe8 Struct60 T h i p 3 (16 * N') T u) :
    FintypeCardLe11 Struct60 T h i (p + ⟨0, 200 * m, 200 * m + 200 * m, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  intro J finAbbrevEq Kv _ _ _ tendstoAtTop hτ fn94
  have powerOf : ∀ e ≤ 12, (card finAbbrevEq + T) ^ e ≤ u := fun e he =>
    (Nat.pow_le_pow_right (by omega) he).trans ((Nat.pow_le_pow_left (by omega) 12).trans hu)
  have fn224 : ∀ r ≤ u, 100 * N' * (card Kv + r) ≤ 200 * m := fun r hr =>
    calc 100 * N' * (card Kv + r) ≤ 100 * N' * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 200 * (N' * u) := by ring
      _ ≤ 200 * m := Nat.mul_le_mul_left _ hm
  refine Box.use ((existsFintype_mul_card_add_card_finAbbrev_add T N' J finAbbrevEq Kv hT (tendstoAtTop.trans hN) h1 ?_).mono (fn224 _ (powerOf 12 le_rfl)) ?_ ?_)
    (H _ _ _ _ (by simp) (by simp) (by simp) fn94)
  · exact (Nat.mul_le_mul_left _ (powerOf 8 (by norm_num))).trans (hm.trans hm')
  · exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
  · rw [add_assoc]; exact fn224 _ (by simpa using powerOf 1 (by norm_num))

end
end CoreLib.Counting.NSDimOfLe
