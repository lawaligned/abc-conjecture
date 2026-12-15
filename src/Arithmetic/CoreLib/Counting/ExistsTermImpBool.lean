module

public import Arithmetic.CoreLib.Counting.FintypeZeroIsValidImp
public import Arithmetic.CoreLib.Counting.Lemmas3
import Arithmetic.CoreLib.Counting.ExistsBoolAndRowSide
import Arithmetic.CoreLib.Counting.ImpBoolMulPowDiv

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def ExistsTermExistsBool [Val] (D j : ℕ) (p : AbbrevTriEq) (l s : ℕ) : Prop := ∃ A : rowBoolImp (Term l), ExistsBoolImp D j p A ∧
  ∀ row st side, BoolCubeImpEqGtEq s (A row st side) ∧ ∀ a, SupportedBetween j (j + 1) (A row st side a) ∧ nrm D (A row st side a) ≤ 2 ^ (2 * s)
def ExistsTermImpBool [Val] (D j : ℕ) (p : AbbrevTriEq) (l s : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop := ∀ q : H, ∃ A : triImpBool (Term l) H G β ld, ImpBoolFin D j p fl (· + q) A ∧
  ∀ st v, BoolCubeImpEqGtEq s (A st v) ∧ ∀ a, SupportedBetween j (j + 1) (A st v a) ∧ nrm D (A st v a) ≤ 2 ^ (2 * s)

theorem existsTerm_mul_add_pow [Val] {D j l s : ℕ} {p : AbbrevTriEq} (h : ExistsFinAdd D j p 4 (2 ^ l) s) :
    ExistsTermExistsBool D j p l (1000 * (s + 2 ^ l)) := existsBool_and_row_side h

def AbsLeAdd {k d : ℕ} (g : Fin d → BoolCube k) (β ld K C C' b n : ℕ) (φ : (Fin (K * n) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧ ∀ (V : Val) (D j l : ℕ), V.Struct57 j φ → (C + C' + b) * n ≤ D →
    n ∣ 2 ^ l → K * n ≤ 2 ^ l → ExistsTermImpBool D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * dimOf (2 ^ l)⟩ l
      (K * 2 ^ l * dimOf (2 ^ l)) (fun i => Equiv.addRight (g i)) β ld

theorem absLe_of_exists_ge (h : ExistsGeExists) : ∃ K₀ : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀, ∃ (d : ℕ) (g : Fin d → BoolCube k) (β ld : ℕ),
    0 < d ∧ d ^ ν ≤ 2 ^ k ∧ 0 < β ∧ (ld + 1) * d ≤ K₀ * β ∧ ∃ n₀ b K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C →
      K * (C + b) ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∃ φ, AbsLeAdd g β ld K C C' b n φ := by
  obtain ⟨K₀, h⟩ := h
  refine ⟨K₀ + 1, fun ν k₀ => ?_⟩
  obtain ⟨k, hk, d, g, β, ld, hd, hν, hβ, hg, x2, n₀, b, h⟩ := h ν k₀
  obtain ⟨n₁, h₁⟩ := NSElimZeroCard.add_mul_add_mul_of_exists_one b
  have hK : 0 < NSElimZeroCard.mulAddOneAddMul (2 ^ k) d β ld := by unfold NSElimZeroCard.mulAddOneAddMul; omega
  refine ⟨k, hk, d, g, β, ld, hd, hν, by omega, by rw [add_mul, add_mul]; omega,
    n₀ + n₁ + 2 * NSElimZeroCard.mulAddOneAddMul (2 ^ k) d β ld, b, _, hK, fun C C' n hC hC' hn => ?_⟩
  have h1 : 1 ≤ C' := (Nat.mul_pos hK (by omega)).trans_le hC'
  have h2 : ∀ a ≤ n₀ + n₁ + 2 * NSElimZeroCard.mulAddOneAddMul (2 ^ k) d β ld, a * (C + C') ^ 3 ≤ n := fun a ha =>
    (Nat.mul_le_mul_right _ ha).trans hn
  obtain ⟨φ, h3, h4⟩ := NSElimZeroCard.impBool_mul_pow_div hd (by omega) hg (h C C' n hC h1 (h2 _ (by omega))) le_rfl hC hC'
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans (h2 _ (by omega))) (h₁ _ n (by omega) (h2 _ (by omega)))
  exact ⟨φ, h3, h4⟩

lemma ExistsTermExistsBool.mono [Val] {D j l s s' : ℕ} {p p' : AbbrevTriEq} (h : ExistsTermExistsBool D j p l s) (h0 : s ≤ s') (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : ExistsTermExistsBool D j p' l s' := by
  obtain ⟨A, ⟨ψ, fn103, hψ⟩, hA⟩ := h
  exact ⟨A, ⟨ψ, fun x => (fn103 x).mono h1 h2 h3 h4, hψ⟩, fun row st side => ⟨aux523 (hA row st side).1 h0, fun a =>
    ⟨((hA row st side).2 a).1, ((hA row st side).2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩⟩
lemma ExistsTermImpBool.mono [Val] {D j l s s' β ld : ℕ} {p p' : AbbrevTriEq} {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {fl : G → Equiv.Perm H} (h : ExistsTermImpBool D j p l s fl β ld) (h0 : s ≤ s') (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : ExistsTermImpBool D j p' l s' fl β ld := fun q => by
  obtain ⟨A, fn103, hA⟩ := h q
  exact ⟨A, fun x => (fn103 x).mono h1 h2 h3 h4, fun st v => ⟨aux523 (hA st v).1 h0, fun a =>
    ⟨((hA st v).2 a).1, ((hA st v).2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩⟩

end
end CoreLib.Counting.NSAux
