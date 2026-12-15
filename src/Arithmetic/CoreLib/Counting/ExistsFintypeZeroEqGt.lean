module

public import Arithmetic.CoreLib.Counting.F670928AddEq
public import Arithmetic.CoreLib.Counting.CardLeMulAddOfExistsFinAbbrev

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

lemma field_card_add_eq_gt_indic {T s : ℕ} {ι B : Type} [Fintype B] {p : (BoolCube T → ι ⊕ B → F) → Prop} {q : (BoolCube T → ι → F) → Prop}
    (h : field30 s fun x => indic (p x)) (f : (BoolCube T → ι → F) → BoolCube T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : field30 (card B + s) fun x => indic (q x) :=
  field182 (eq_gt_elim_of_field_card h) le_rfl fun x => (Counting.NS181.sum_indic_eq_indic _ (e x)).symm

lemma existsFintype_zero_eq_gt {T s a : ℕ} {ι κ A : Type} [Fintype A] {f : (BoolCube T → ι → F) → GroupRing} {g : (BoolCube T → κ → F) → GroupRing}
    {P : (BoolCube T → ι → F) → Prop} (U : (BoolCube T → ι → F) → BoolCube T → A → F) (hA : card A ≤ a)
    (hL : ExistsFintypeUnitEq s 0 fun x : BoolCube T → ι ⊕ A → F =>
      indic (P (fun h i => x h (.inl i)) ∧ (fun h i => x h (.inr i)) = U fun h i => x h (.inl i)))
    (r : (ι ⊕ A → F) → κ → F) (hr : ∀ k, Unary (r · k)) (e : ∀ x, P x → f x = g fun h => r (Sum.elim (x h) (U x h))) :
    ExistsFintypeBoolCubeImpGroupRing s 0 a (fun x => indic (P x) * f x) g := by
  refine ⟨A, inferInstance, _, r, hA, hL, fun _ => ExistsSignTypeEq.indic _, hr, fun x => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, indic_and_eq_indic_mul_indic, mul_assoc, ← mul_sum]
  rw [sum_indic_eq_mul_eq2 (U x) fun u => g fun h => r (Sum.elim (x h) (u h))]
  by_cases h : P x
  · rw [e x h]
  · rw [indic_eq_zero h, zero_mul, zero_mul]

lemma mul_one_add_mul_add_mul_add {c d j W a t k T P q n : ℕ} (hq : q ≤ W) (hn : n ≤ c * (j + 1) * P * a) (hT : T ≤ a * (t + 1))
    (a0 : 0 < a) (P0 : 0 < P) :
    q * (1 + n * (2 + t)) + (q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) +
      d * (j + 1) ^ 4 * W * (n * (2 + t) + T + 1)) ≤
      (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) := by
  obtain ⟨u, hu⟩ : ∃ u, u = P * a * (t + k + 1) := ⟨_, rfl⟩
  have u1 : a * (t + 1) ≤ u := by
    rw [hu, mul_assoc]; exact le_trans (by gcongr; omega) (Nat.le_mul_of_pos_left _ P0)
  have u0 : 0 < a * (t + 1) := by positivity
  have h1 : n * (2 + t) ≤ 2 * c * (j + 1) * u :=
    (Nat.mul_le_mul hn (show 2 + t ≤ 2 * (t + k + 1) by omega)).trans_eq (by rw [hu]; ring)
  have h2 : u ≤ (j + 1) * u := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : n * (2 + t) + T + 1 ≤ (2 * c + 2) * ((j + 1) * u) := by linarith
  have h6 : ∀ e ≤ 4, (j + 1) ^ e ≤ (j + 1) ^ 4 := fun e h => Nat.pow_le_pow_right (by omega) h
  have h4 : q * (1 + n * (2 + t)) ≤ W * ((j + 1) ^ 4 * ((2 * c + 2) * ((j + 1) * u))) :=
    Nat.mul_le_mul hq (le_trans (by omega) (h3.trans (Nat.le_mul_of_pos_left _ (by positivity))))
  have h5 : q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) ≤ W * (c * ((j + 1) ^ 4 * ((j + 1) * u))) :=
    Nat.mul_le_mul hq (le_trans (le_of_eq (by rw [hu]; ring))
      (Nat.mul_le_mul_left c (Nat.mul_le_mul_right ((j + 1) * u) (h6 1 (by omega)))))
  have x2 := Nat.mul_le_mul_left (d * (j + 1) ^ 4 * W) h3
  rw [show (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) =
    (d + 1) * (3 * c + 2) * (W * ((j + 1) ^ 4 * ((j + 1) * u))) by rw [hu]; ring]
  have : 0 ≤ d * c * (W * ((j + 1) ^ 4 * ((j + 1) * u))) := Nat.zero_le _
  linarith

lemma fn124 : ∃ c, ∀ (T W a j k κ : ℕ) (Q J finAbbrevEq Kv : Type) [Fintype Q] [Fintype J] [Fintype finAbbrevEq] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T →
    T ≤ a * (card finAbbrevEq + card Kv + 1) →
    ∃ (Q₁ J₁ : Type) (_ : Fintype Q₁) (_ : Fintype J₁) (And3 : (BoolCube T × Q × J → F) → Prop)
      (Z : (BoolCube T → Q × J × fn291 finAbbrevEq Kv → F) → BoolCube T → Q₁ × J₁ × fn291 finAbbrevEq Kv → F),
      2 ^ κ * card Q₁ ≤ c * (j + 1) ^ 3 * W ∧ card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → And3 S) ∧
      (∀ x, And3 (fun p => x p.1 (p.2.1, p.2.2, actOn)) → prodEqGtEq (Z x) =
        ∏ g, ∏ q, if And4 a κ (wt fun i => x g (q, i, actOn)) then eqGt12 fun p => x g (q, p) else 1) ∧
      field30 (c * (j + 1) ^ 5 * 2 ^ j * W * a * (card finAbbrevEq + card Kv + k + 1))
        fun x : BoolCube T → Q × J × fn291 finAbbrevEq Kv ⊕ Q₁ × J₁ × fn291 finAbbrevEq Kv → F =>
          indic (And3 (fun p => x p.1 (.inl (p.2.1, p.2.2, actOn))) ∧
            (fun g p => x g (.inr p)) = Z fun g p => x g (.inl p)) := by
  obtain ⟨c, H⟩ := card_le_mul_add_of_exists_finAbbrev
  obtain ⟨d, D⟩ := eqOneEqGtOne
  refine ⟨(d + 1) * (3 * c + 2), fun T W a j k κ Q J finAbbrevEq Kv _ _ _ _ hQ tendstoAtTop hk a0 hκ hW hW' hT => ?_⟩
  obtain ⟨J₁, _, Y, oneLe2, y2, x2⟩ := H a j k κ J finAbbrevEq Kv tendstoAtTop hk a0 hκ
  obtain ⟨Q₁, _, abbrevDivNotEq, ν, d1, d2, d3, mulMulAddLeMulPow⟩ := D T W j κ Q (J₁ × fn291 finAbbrevEq Kv) hQ hκ hW hW'
  let fl : (BoolCube T × Q × J → F) → BoolCube T × Q → F := fun S p => indic (And4 a κ (wt fun i => S (p.1, p.2, i)))
  let fx : (BoolCube T → Q × J × fn291 finAbbrevEq Kv → F) → BoolCube T × Q → F := fun x => fl fun p => x p.1 (p.2.1, p.2.2, actOn)
  refine ⟨Q₁, J₁, inferInstance, inferInstance, fun S => abbrevDivNotEq (fl S),
    fun x g p => one3 (fx x) (ν (fx x)) (fun r => Y (fun s => x r.1 (r.2, s)) p.2) (g, p.1),
    d1.trans (by gcongr; nlinarith), oneLe2.trans (by gcongr; nlinarith), fun S h => d2 _ ?_, fun x h => ?_, ?_⟩
  · rw [mul_assoc] at h ⊢
    exact pow_mul_eq_gt a0 (by simpa [mul_comm] using hQ) S h
  · rw [prodEqGtEq, ← Fintype.prod_prod_type', ← Fintype.prod_prod_type']
    refine (prod_eq_gt_one_eq_prod_eq (d3 _ h) (fun r => Y fun s => x r.1 (r.2, s)) eqGt12 (eqGt_eq_one3 fun _ => zero_ne_one)).trans
      (prod_congr rfl fun r _ => ?_)
    by_cases q : And4 a κ (wt fun i => x r.1 (r.2, i, actOn))
    · rw [ite_eq_left q, ite_eq_left (indic_eq_one q), y2 _ q]
    · rw [ite_eq_right q, ite_eq_right fun o => q (indic_eq_one_iff.1 o)]
  refine fn186.mono (field_card_add_eq_gt_indic (B := Q × (Unit ⊕ J₁ × fn291 finAbbrevEq Kv)) (field182 (field_add_eq_gt (fn186.loc (card_mul_eq_gt fun q : Q =>
    eq_gt_eq_gt11 x2 (Sum.elim (fun s => .inl (.inl (q, s))) fun s => .inr (q, s))))
    (field_eq_gt_eq_gt (f := fun x => Sum.elim (fun q => x (.inr (q, .inl ()))) fun p =>
      p.1.elim (fun q => x (.inr (q, .inr p.2))) fun q => x (.inl (.inr (q, p.2)))) mulMulAddLeMulPow ?_)) le_rfl
      fun x => by rw [prod_indic_eq_indic, indic_mul_indic_eq_indic_and])
    (fun x g p => Sum.elim (fun _ => fx (fun g s => x g (.inl s)) (g, p.1)) (Y fun s => x g (.inl (p.1, s))) p.2)
    fun x b => ?_) ?_
  · rintro (q | ⟨q | q, p⟩) <;> exact .aux45 _
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (h g p.1) p.2, fun h g q => h ▸ rfl⟩).trans
      (and_congr_right ?_)
    rintro rfl
    exact and_congr_right' ⟨fun h => funext₂ fun g p => h g p.1 p.2, fun h g q p => congrFun₂ h g (q, p)⟩
  · have e : card (fn291 finAbbrevEq Kv) = 2 + (card finAbbrevEq + card Kv) := by simp [add_assoc]
    simp only [Fintype.card_prod, e, Fintype.card_sum (α := Unit),           Fintype.card_unit]
    exact mul_one_add_mul_add_mul_add hQ (oneLe2.trans (by gcongr)) hT a0 (Nat.two_pow_pos      j)

end
end CoreLib.Counting.Struct53
