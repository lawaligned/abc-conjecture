module

public import Arithmetic.CoreLib.Counting.FintypeCardLeImpLe
public import Arithmetic.CoreLib.Counting.CardLeMulAdd
public import Arithmetic.CoreLib.Counting.MulCardAddOneEqGtIndic
import Arithmetic.CoreLib.Counting.BoxStructProdEqEq
import Arithmetic.CoreLib.Counting.EqGtIndicAnd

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

def mulDimOfMulDimOfZero (x C K v w : ℕ) : F670928AddEq := ⟨3, C * K * v * dimOf w, C * K * v * dimOf w, 0, x * v⟩

def ValStructFrameFlatAndStruct (x c c₂ C : ℕ) : Prop := ∀ (V : Val) (Struct60 : Frame) (T h i₀ i₁ v₀ K n : ℕ), FlatAndLe V Struct60 x C T h i₀ i₁ v₀ K n →
  ∀ (i W W' N k τ w : ℕ) (p : F670928AddEq), i₀ ≤ i → i + 3 ≤ i₁ → N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + 1) ≤ w → n ∣ w →
    48 * n ≤ w → 2 ^ (T / 2 + C) ≤ W → C * (W * N) ≤ 2 ^ T → T ≤ N * w → v₀ ≤ W * N * w → c * W ≤ c₂ * W' →
    FintypeCardLe8 Struct60 T h (i + 3) p W' (c₂ * N) (τ + C) w → FintypeCardLe8 Struct60 T h i (mulDimOfMulDimOfZero x C K (W * N * w) w + p) W N τ (x * w)

private lemma add_eq_add25 (a b c : ℕ) : a + (b + c) = a + c + b := by omega

theorem fn178 (e : ℕ) : ∃ x c c₂ C : ℕ, 2 ≤ c ∧ c ^ e ≤ x ∧ 2 ≤ c₂ ∧ c₂ ^ 2 ≤ 2 ^ C ∧ x ≤ C ∧ ValStructFrameFlatAndStruct x c c₂ C := by
  obtain ⟨l, relAlgDef, inrOneLemma⟩ := Pred28.eq_gt_indic_and
  obtain ⟨x, j, hj, hx⟩ := Pred28.mul_add_pow_le_pow_mul_and e l
  obtain ⟨C₁, tr⟩ := @transfer Val.fn283 (x + 1) (2 * (x + 2)) (by omega)
  obtain ⟨C₂, ins⟩ := @fintypeCard_of_exists_val Val.fn283 x C₁
  obtain ⟨E, hE⟩ : ∃ E, C₂ + 1 = E := ⟨_, rfl⟩
  obtain ⟨C, c1, c2, x2⟩ : ∃ C, (l * (j + 1) * 2 ^ j * 64) ^ 2 ≤ C ∧ 8 * (x + 2) + j + E ≤ C ∧
      400000 * (E + 2) + E * (2 * (1000 * (x + 1 + 2) ^ 2) + 6) + 5 * (l * 8 ^ j * 64) ≤ C :=
    ⟨_, le_max_left _ _, by rw [← max_le_iff]; exact le_max_right _ _⟩
  have p1 : 0 < l ^ 2 * (j + 1) ^ 5 := by positivity
  have p2 : 0 < l * (j + 1) * 2 ^ j := by positivity
  refine ⟨x, _, l * (j + 1) * 2 ^ j * 64, C, by rw [mul_assoc]; omega, hx, by omega, c1.trans Nat.lt_two_pow_self.le,
    by omega, ?_⟩
  rintro V Struct60 T h i₀ i₁ v₀ K n ⟨hF, hΔ, hT, -, -, hK, C₀, C₀', β, φ, ⟨-, hφ⟩, struct3, e1, e2, h6, x3⟩ i W W' N k τ w p
    i0 oneLe7 hN hk hw x4 x5 hW x6 h8 fn94 hc pb Q J finAbbrevEq Kv _ _ _ _ hQ tendstoAtTop x7 x8
  have h9 : E ≤ C := by omega
  have h10 : E * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ h9).trans hw
  have powMulField : τ + C₂ + 1 ≤ w := by
    rw [← hE, add_mul, mul_add] at h10; omega
  have mul_le_add5 : k + 6 ≤ w := le_trans (by omega) ((Nat.mul_le_mul_right _ (show 6 ≤ C by omega)).trans hw)
  have NS456 : 1 ≤ N := Nat.pos_of_ne_zero fun o => by rw [o] at h8; omega
  have h11 : C ≤ W := (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))).trans hW
  have h14 : W ≤ 2 ^ T :=
    (Nat.le_mul_of_pos_right _ NS456).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans x6)
  have h15 : T / 2 + C ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans h14)
  have h16 : C ≤ 2 ^ T * W * N :=
    h11.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ NS456))
  have hv' : v₀ * 2 ^ T ≤ 2 ^ T * W * N * w := (Nat.mul_le_mul_right _ fn94).trans_eq (by ring)
  have ws : w ≤ K * w * dimOf w :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (by unfold dimOf; positivity))
  have aux22 := fun i' x' a b c => hφ V Struct60.D i' w x' (struct3 i' a b) x3 x4 x5 c
  have HI := ins V Struct60.D i _ w _ (Pred28.existsBool (existsBool_mul_add_pow2 (aux22 i x i0 (by omega) (by omega)) ws)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))) fun x' a =>
      tr V Struct60.D (i + 1) _ x' w _ a (existsBool_mul_add_pow3 (aux22 (i + 1) x' (by omega) (by omega) a) a ws)
  have struct_divTo_eqEq_eq := Pred28.mulDiv_add_one_struct (K := K) (by omega) (show 1 ≤ w by omega) h16
    (e1.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hv')) e2 h6
  have step := Pred28.fn124 HI (hF.aux36 i0 (by omega) oneLe7) Q J finAbbrevEq hQ tendstoAtTop hN x7 hk (by omega) (by omega) h10
    (le_trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ h9) x6)
    (Pred28.struct64 struct_divTo_eqEq_eq (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ h9)) (Nat.mul_div_le _ _)
    (hΔ.trans hv') le_rfl fun J' _ hJ' => inrOneLemma Q J' hQ (hJ'.trans (Nat.mul_le_mul_right _ hj)) hN
      ((Nat.pow_le_pow_right two_pos (by omega)).trans hW) h14 (by omega) h8 powMulField mul_le_add5 (by omega) hc pb
  obtain ⟨mulPowLe2, mulPow2⟩ := Pred28.aux520 (U := C * K * (W * N * w) * dimOf w) x2 (by omega) ws
    (Pred28.add_one_pow_le_mul (by omega) hW (by omega) h8) (by ring)
  refine Pred28.box2 (Pred28.box_struct_prodEq_eq (by simpa using x8) step) rfl ?_ ?_ le_rfl (Nat.add_le_add_right ?_ _)
  · exact le_trans (le_of_eq (add_eq_add25 ..)) (Nat.add_le_add_right mulPowLe2 p.cm)
  · exact le_trans (le_of_eq (add_eq_add25 ..)) (Nat.add_le_add_right mulPow2 p.s)
  · exact le_of_eq (show W * (N * (x * w)) = x * (W * N * w) by ring)

end
end CoreLib.Counting
