module

public import Arithmetic.CoreLib.Counting.PermAbsMemNotMem
public import Arithmetic.CoreLib.Counting.ExistsBoolMulAddPow
public import Arithmetic.CoreLib.Counting.Lemmas9
import Arithmetic.CoreLib.Counting.ReflProdCongrDef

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
variable [Val]

abbrev boolFinMul (x : ℕ) := (Bool × Bool) ⊕ Fin (4 * x + 6)
def boolAbsOneInlTrue {J R T W : Type} [Fintype J] (y : (J × ((Bool × Bool) ⊕ R)) × ((Bool ⊕ T) ⊕ W) → F) (c : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, c)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2, c)), .inl (.inl false)) = 1}

def FintypeCardLe10 (D i : ℕ) (p : AbbrevTriEq) (x x' w s q C : ℕ) : Prop := ∀ (J finAbbrevEq : Type) [Fintype J] [Fintype finAbbrevEq] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card finAbbrevEq ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ fn205 : ((J × (Bool ⊕ finAbbrevEq) ⊕ J × Grid x' w) ⊕ (J × boolFinMul x) × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F) → GroupRing,
  fn163 (C * N * (s + w)) fn205 ∧ (∀ z, SupportedBetween i (i + 1) (fn205 z) ∧ nrm D (fn205 z) ≤ 2 ^ (C * N * (s + w))) ∧
  ∀ c : J × (Bool ⊕ finAbbrevEq) → F, one8 (fun j k => c (j, k)) →
    Exists2 D i p (2 * N) (N * (x * w)) (fun z : J × Grid x' w → F => indic (∀ a b, InlTrueEqOneAnd (fun j k => c (j, k)) a b →
      ∀ k, z (a, k) = z (b, k))) (fun z y => fn205 (Sum.elim (Sum.elim c z) y) * eqGt12 y) (fun _ y => boolAbsOneInlTrue y) ∧
    (∀ z y, fn205 (Sum.elim (Sum.elim c z) y) * eqGt12 y ≠ 0 →
      ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * boolAbsOneInlTrue y b) ∧
    (∃ ρ : J × Bool × Bool → F, ∀ z y, fn205 (Sum.elim (Sum.elim c z) y) * eqGt12 y ≠ 0 →
      ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r) ∧
    ∀ α : J × boolFinMul x → F, CutOutInWeight (fun r : J × Grid x' w => decide (c (r.1, .inl false) = 1))
      (wt (fun j => c (j, .inl true)) * (x' * w / 2 + 2 * w) + N * w / q - wt α * w / 4 +
        (x + 1) * w * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, indic (∀ j, y (j, .inl (.inl true)) = α j) * (fn205 (Sum.elim (Sum.elim c z) y) * eqGt12 y)

private def absInlEqGtInr (R : Type) : HeightTransfer.fn290 (Bool ⊕ R) ≃ (Bool × Bool) ⊕ HeightTransfer.fn290 R where
  toFun
    | .inl b => .inr (.inl b)
    | .inr (s, none) => .inr (.inr (s, none))
    | .inr (s, some (.inl b)) => .inl (s, b)
    | .inr (s, some (.inr r)) => .inr (.inr (s, some r))
  invFun
    | .inl (s, b) => .inr (s, some (.inl b))
    | .inr (.inl b) => .inl b
    | .inr (.inr (s, o)) => .inr (s, o.map .inr)
  left_inv := by rintro (b | ⟨s, _ | b | r⟩) <;> rfl
  right_inv := by rintro (⟨s, b⟩ | b | ⟨s, _ | r⟩) <;> rfl

private lemma nonempty_struct_finAbbrev_fin {finAbbrevEq : Type} [Fintype finAbbrevEq] {x k τ C w : ℕ} (h1 : card finAbbrevEq ≤ τ) (h2 : 2 * k ≤ τ)
    (h3 : 100 * (x + 1) ≤ C) (h4 : C + 99 * τ ≤ w) :
    Nonempty (HeightTransfer.Struct67 finAbbrevEq (Fin (2 * x + 1)) (Fin (4 * x + 6)) (Fin (τ + C)) k (τ + 1) (k + 1) w) := by
  have emb := fun (A B : Type) [Fintype A] [Fintype B] (h : card A ≤ card B) =>
    (Function.Embedding.nonempty_of_card_le h).some
  exact ⟨emb _ _ (by simp; omega), emb _ _ (by simp; omega), emb _ _ (by simp; omega), emb _ _ (by simp; omega),
    emb _ _ (by simp; omega),
    (absInlEqGtInr _).trans ((Equiv.refl _).sumCongr (Fintype.equivFinOfCardEq (by simp; omega))),
    emb _ _ (by simp; omega), fun _ _ => rfl⟩

private lemma card_boolFin_bool_fin {L : Type} [Fintype L] {x k τ a C w s : ℕ} (hL : card L ≤ x * w) (h2 : 2 * k ≤ τ) (a1 : 1 ≤ a)
    (hC : C = 10 ^ 5 * (x + 1) * a) (powMulField : C + 99 * τ ≤ w) :
    card (boolFinMul x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) + 50 * a * (k + 1 + card (HeightTransfer.fn286 (τ + 1 + 1) L) + 1) +
      1000 * (s + card (HeightTransfer.fn290 (Bool ⊕ Fin (2 * x + 1)) × HeightTransfer.boolOptionBoolFin (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) +
        card (HeightTransfer.boolFinBool (Bool ⊕ Fin (2 * x + 1)) k w L) + 1) ≤ C * (s + w) ∧
    card (HeightTransfer.boolFinBool (Bool ⊕ Fin (2 * x + 1)) k w L) + 4 * s ≤ C * (s + w) := by
  have C1 : 10 ^ 5 * (x + 1) ≤ C := hC ▸ Nat.le_mul_of_pos_right _ a1
  have mulPowLe2 : card (HeightTransfer.boolFinBool (Bool ⊕ Fin (2 * x + 1)) k w L) ≤ 20 * ((x + 1) * w) := by
    have := Nat.mul_le_mul_left x (by omega : 1 ≤ w)
    simp; ring_nf; omega
  have mulPow2 : card (boolFinMul x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) ≤ 10 * (x + 1) * (3 * w) := by
    rw [Fintype.card_prod]; gcongr <;> simp <;> omega
  have cardFinPowLePow : card (HeightTransfer.fn290 (Bool ⊕ Fin (2 * x + 1)) × HeightTransfer.boolOptionBoolFin (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) ≤
      10 * (x + 1) * (3 * w) := by
    rw [Fintype.card_prod]; gcongr <;> simp <;> omega
  have addMulAddFieldAdd : k + 1 + card (HeightTransfer.fn286 (τ + 1 + 1) L) + 1 ≤ 2 * ((x + 1) * w) := by
    simp; ring_nf; omega
  have fieldLePow : 1 ≤ (x + 1) * w := Nat.mul_pos x.succ_pos (by omega)
  have x2 := Nat.mul_le_mul_left (50 * a) addMulAddFieldAdd
  have x3 := Nat.mul_le_mul_right ((x + 1) * w) a1
  have x4 := Nat.mul_le_mul_right s (by omega : 1000 ≤ C)
  have h6 : C * w = 10 ^ 5 * (a * ((x + 1) * w)) := by rw [hC]; ring
  rw [mul_add C, h6]
  constructor <;> linarith

private lemma mulDiv {U n f N x x' w q : ℕ} (hq : 0 < q) (hx : x' ≤ x) (h1 : 2 * U ≤ n + 2 * f)
    (h2 : q * (x + 3) * f ≤ N) : (U * (x' * w + 3 * w) : ℝ) ≤ n * (x' * w / 2 + 2 * w) + N * w / q := by
  rify at h1 h2 hx
  have a : (f * ((x + 3) * w) : ℝ) ≤ N * w / q := by
    rw [le_div_iff₀ (by positivity)]; linarith [mul_le_mul_of_nonneg_right h2 w.cast_nonneg]
  have b := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ x' * w + 3 * w)
  have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx w.cast_nonneg) f.cast_nonneg
  linarith [(by positivity : (0 : ℝ) ≤ n * w)]

theorem transfer (x q : ℕ) (hq : 0 < q) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : AbbrevTriEq) (x' w s : ℕ), x' ≤ x →
    ExistsBoolImpBoolFin D i p x x' w s → FintypeCardLe10 D i p x x' w s q C := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q * (x + 3) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * Q * Q := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ HeightTransfer.addOneMulPowAdd M := ⟨_, rfl⟩
  have a1 : 1 ≤ a := ha ▸ Nat.one_le_two_pow
  obtain ⟨C, hC⟩ : ∃ C, C = 10 ^ 5 * (x + 1) * a := ⟨_, rfl⟩
  refine ⟨C, fun V D i p x' w s hx ⟨A, A1, A2, x2, x3, x4⟩ J finAbbrevEq _ _ N k τ h1 h2 h3 h4 h5 => ?_⟩
  have C1 : 10 ^ 5 * (x + 1) ≤ C := hC ▸ Nat.le_mul_of_pos_right _ a1
  have powMulField : C + 99 * τ ≤ w := by nlinarith
  have hk := h1.trans h2
  have hn : card J < 2 ^ (k + 1) := by have := Nat.two_pow_pos k; omega
  have hL : card (Grid x' w) ≤ x * w := by simpa using Nat.mul_le_mul_right w hx
  obtain ⟨E⟩ := nonempty_struct_finAbbrev_fin (x := x) h3 h4 (by omega) powMulField
  obtain ⟨g₀, hg₀⟩ := hM ▸ mem_of_exists_fin (J := J) Q
  let g : ℕ → Equiv.Perm J := fun r => if h : r < M then g₀ ⟨r, h⟩ else 1
  have hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < M, ∃ a ∈ A, g r a ∈ B := fun A B hA hB =>
    let ⟨r, hr⟩ := hg₀ A B hA hB
    ⟨r, r.2, by simpa [g] using hr⟩
  have host : HeightTransfer.MaskElimNe D i p ((x + 1) * w) A := ⟨fun b a θ y h => (x2 b a θ y h).1, fun b a θ y h => (x2 b a θ y h).2,
    x3, fun a => (x4 a).mono (le_of_eq (by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring))⟩
  have size : ∀ m, m ≤ C * (s + w) → card J * m ≤ C * N * (s + w) := fun m hm =>
    (Nat.mul_le_mul h1 hm).trans_eq (by ring)
  obtain ⟨s1, s2⟩ := card_boolFin_bool_fin (s := s) hL h4 a1 hC powMulField
  refine ⟨E.fn205 g M A, aux523 (HeightTransfer.card_mul_card_bool E g M A1 hk hn) (size _ (ha ▸ s1)), fun z =>
    (HeightTransfer.supportedBetween_add_one_and_nrm_le_pow E g M A2 z).imp_right fun h => h.trans (pow_le_pow_right₀ one_le_two (size _ s2)), fun c fn94 => ?_⟩
  obtain ⟨μ, hμ⟩ := HeightTransfer.inlTrue2 fn94
  refine ⟨(HeightTransfer.exists_mul_card_mul E g M hk hn host hμ).mono (by omega) (Nat.mul_le_mul h1 hL), HeightTransfer.bool_eq_gt_one_inl_true_le E g M hk hn host hμ,
    HeightTransfer.one_inl_false_eq E g M hk hn host hμ, fun α => (HeightTransfer.cutOutInWeight_eq_gt_decide E g M hk hn host hμ (by positivity) α).mono ?_⟩
  have := mulDiv hq hx (hμ.mul_none_le_eq (g := g) (D := M) E.e₄ E.e₅ (HeightTransfer.invFunPredVariable g M c (k + 1))) (w := w)
    (hQ ▸ (hμ.mul_abs_pred_true hg).trans h1)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  linarith

end
end CoreLib.Counting
