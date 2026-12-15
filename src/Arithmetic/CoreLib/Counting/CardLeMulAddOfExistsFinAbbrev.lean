module

public import Arithmetic.CoreLib.Counting.Lemmas7
public import Arithmetic.CoreLib.Counting.MulCardAddOneMulAddEq

@[expose] public section

namespace CoreLib.Counting.Struct53
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.fn283

abbrev fn291 (finAbbrevEq Kv : Type) := (Bool ⊕ finAbbrevEq) ⊕ Kv
abbrev actOn {finAbbrevEq Kv : Type} : fn291 finAbbrevEq Kv := .inl (.inl true)

section
variable {J P V finAbbrevEq Kv : Type} [Fintype J] {S : J → F} {ν : J → P}

lemma one_eq17 (h : Set.InjOn ν {i | S i = 1}) {i : J} (hi : S i = 1) (v : J → F) : one3 S ν v (ν i) = v i := by
  rw [one3, Fintype.sum_eq_single i fun j n => mul_eq_zero_of_left (indic_eq_zero fun o => n (h o.1 hi o.2)) _,
    indic_eq_one ⟨hi, rfl⟩, one_mul]

lemma one_eq_zero10 {p : P} (h : ¬ ∃ i, S i = 1 ∧ ν i = p) (v : J → F) : one3 S ν v p = 0 :=
  sum_eq_zero fun i _ => mul_eq_zero_of_left (indic_eq_zero fun o => h ⟨i, o⟩) _

lemma eqGt_eq_one3 {x : P × fn291 finAbbrevEq Kv → F} (h : ∀ i, x (i, actOn) ≠ 1) : eqGt12 x = 1 :=
  indic_eq_one ⟨fun i m => absurd m (h i), fun i _ m => absurd m.1 (h i)⟩

lemma eqGt_finAbbrev_eq_gt (x : J × fn291 finAbbrevEq Kv → F) (hS : ∀ i, S i = x (i, actOn)) (h : Set.InjOn ν {i | S i = 1}) :
    eqGt12 (fun p : P × fn291 finAbbrevEq Kv => one3 S ν (fun i => x (i, p.2)) p.1) = eqGt12 x := by
  have q : ∀ i, x (i, actOn) = 1 → ∀ c, one3 S ν (fun i => x (i, c)) (ν i) = x (i, c) :=
    fun i m c => one_eq17 h ((hS i).trans m) _
  refine (eqGt_eq_prod_eqGt (K := Unit) (fun _ => x) _ (fun _ => ν) (fun p m => ?_) fun _ i m => ⟨fun _ => q i m _,
    fun _ => q i m _, fun _ _ _ => rfl, fun j m' => ⟨fun o => h ((hS i).trans m) ((hS j).trans m') o,
    by simp only [q i m, q j m']⟩⟩).trans (Fintype.prod_unique _)
  by_contra n
  refine zero_ne_one ((one_eq_zero10 (fun ⟨i, a, b⟩ => n ⟨(), i, (hS i).symm.trans a, b⟩) _).symm.trans m)

lemma prod_eq_gt_one_eq_prod_eq [Fintype P] (h : Set.InjOn ν {i | S i = 1}) (Y : J → V → F) (Φ : (V → F) → GroupRing) (h0 : Φ 0 = 1) :
    ∏ p, Φ (fun c => one3 S ν (Y · c) p) = ∏ i, if S i = 1 then Φ (Y i) else 1 := by
  rw [← prod_filter]
  refine (prod_of_injOn ν (by simpa using h) (by simp) (fun p _ n => ?_) fun i m => ?_).symm
  · rw [← h0]
    exact congrArg Φ (funext fun c => one_eq_zero10 (by simpa using n) _)
  · exact congrArg Φ (funext fun c => (one_eq17 h (mem_filter.1 m).2 (Y · c)).symm)
end

lemma card_le_mul_add_of_exists_finAbbrev : ∃ c, ∀ (a j k κ : ℕ) (J finAbbrevEq Kv : Type) [Fintype J] [Fintype finAbbrevEq] [Fintype Kv],
    card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j →
    ∃ (J₁ : Type) (_ : Fintype J₁) (Y : (J × fn291 finAbbrevEq Kv → F) → J₁ × fn291 finAbbrevEq Kv → F), card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ x, And4 a κ (wt fun i => x (i, actOn)) → eqGt12 (Y x) = eqGt12 x) ∧
      Struct69 (c * (j + 1) ^ 2 * 2 ^ j * a * (card finAbbrevEq + card Kv + k + 1))
        fun x => Sum.elim (fun _ : Unit => indic (And4 a κ (wt fun i => x (i, actOn)))) (Y x) := by
  obtain ⟨c, H⟩ := eqEq3
  refine ⟨60 * c + 300, fun a j k κ J finAbbrevEq Kv _ _ _ tendstoAtTop hk a0 hκ => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  obtain ⟨J₁, _, ν, c1, c2, x2⟩ := H J (fn291 finAbbrevEq Kv) i (2 ^ κ * a) (κ + k) (tendstoAtTop.trans_eq (by ring))
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ hk)
  refine ⟨J₁, inferInstance, fun x p => if And4 a κ (wt fun i => x (i, actOn)) then
    one3 (fun i => x (i, actOn)) (ν fun i => x (i, actOn)) (fun i => x (i, p.2)) p.1 else 0,
    c1.trans (by rw [mul_assoc (_ * _)]; gcongr <;> omega), fun x h => ?_, ?_⟩
  · simp only [h, ite_true]
    exact eqGt_finAbbrev_eq_gt x (fun _ => rfl) (c2 _ h.le)
  have fl : Unary fun x : J × fn291 finAbbrevEq Kv ⊕ Unit ⊕ J₁ × fn291 finAbbrevEq Kv → F => x (.inr (.inl ())) := .aux45 _
  refine ((mul_card_add_one_mul_add_eq (act := fun x i => x (.inl (i, actOn))) (fun _ => .aux45 _) fl tendstoAtTop hk hκ).mul (mul_add_mul_eq_gt_eq_one fl
    (eq_gt_eq_gt11 x2 (Sum.elim (fun i => .inl (i, actOn)) fun p =>
      p.1.elim (fun i => .inl (i, p.2)) fun i => .inr (.inr (i, p.2))))
    (card_eq_gt_indic_eq (f := fun x p => x (.inr (.inr p))) (g := fun _ _ => 0) (fun _ => .aux45 _) fun _ => .const _))).mono
    ?_ fun x => ?_
  · have e : card (fn291 finAbbrevEq Kv) = 2 + card finAbbrevEq + card Kv := by simp
    rw [Fintype.card_prod, e]
    have hN : 0 < 2 ^ (κ + i) * a := by positivity
    have h6 : card J₁ ≤ c * (κ + i + 1) * (2 ^ (κ + i) * a)           := c1.trans (by gcongr; omega)
    rw [show 2 ^ i * (2 ^ κ * a) = 2 ^ (κ + i) * a by ring, mul_assoc      _ (2 ^ _) a]
    generalize 2 ^ (κ + i) * a = N at *
    obtain ⟨M, hM⟩ : ∃ M, M = (κ + i + 1) * (card finAbbrevEq + card Kv + k + 1) := ⟨_, rfl⟩
    have hM' : 2 + card finAbbrevEq + card Kv + (κ + k) + i + 1 ≤ 3 * M := by
      rw [hM]; nlinarith [Nat.zero_le ((κ + i) * (card finAbbrevEq + card Kv + k))]
    have h1 : 50 * (card J + 1) * (κ + i + k + 2) ≤ 50 * (2 * N) * (3 * M) := by gcongr <;> omega
    have h2 : c * (i + 1) * N * (2 + card finAbbrevEq + card Kv + (κ + k) + i + 1) ≤ c * (κ + i + 1) * N * (3 * M) := by
      gcongr; omega
    have h3 : card J₁ * (2 + card finAbbrevEq + card Kv) ≤ c * (κ + i + 1) * N * (3 * M) := Nat.mul_le_mul h6 (by omega)
    have h4 : N * M ≤ (κ + i + 1) * (N * M) := Nat.le_mul_of_pos_left _ (by omega)
    rw [show (60 * c + 300) * (κ + i + 1) ^ 2 * N * (card finAbbrevEq + card Kv + k + 1) =
      (60 * c + 300) * (κ + i + 1) * N * M by rw [hM]; ring]
    linarith
  · rw [indic_groupRing_eq_indic, indic_mul_indic_eq_indic_and]
    refine indic_eq_indic ?_
    simp only [funext_iff, Sum.forall, Unique.forall_iff, Sum.elim_inl, Sum.elim_inr, Prod.forall (α := J₁)]
    refine and_congr_right fun h => ?_
    rw [h, indic_eq_one_iff]
    by_cases q : And4 a κ (wt fun i => x (.inl (i, actOn)))
    · simp only [q, q.le, ite_true, true_and, not_true, false_imp_iff, and_true, true_imp_iff, one3]
    · simp only [q, ite_false, false_imp_iff, true_and, not_false_iff, true_imp_iff]

end
end CoreLib.Counting.Struct53
