module

public import Arithmetic.CoreLib.Counting.AlgPowAdd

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
attribute [local instance] Val.fn283
variable {R N ι B : Type} [Fintype ι] [Fintype B] {M S c c' : ℕ} {ν : (R → F) → N}

lemma Alg.alg_pow_add_one (h : Alg M S ν) (r : ι → B → R) (f : ι → N → (B → F) → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → B → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    Alg (2 ^ (w + 1)) (S + 400 * (card ι + 1) * (2 ^ card B * M) * 2 ^ (w + 1)) fun ω =>
            ∑ j, f j (ν ω) fun b => ω (r j b) := by
  obtain ⟨I, _, μ, d, hI, hν, hμ⟩ := h
  have hf : ∀ j n t, f j n t < 2 ^ (w + 1) := fun j n t =>
    (single_le_sum (f := fun j => f j n t) (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw n fun _ => t)
  refine ⟨Fin (w + 1), inferInstance, fun ω => invFunEncodeLemma_prj _ (∑ j, f j (ν ω) fun b => ω (r j b)), encode, by simp,
    fun ω => (encode_invFun_eq_prj (hw _ _)).symm, ?_⟩
  have elimEqEqGtEq := card_mul_eq_gt fun j : ι => mul_pow_card_eq (K := B ⊕ I ⊕ Fin (w + 1))
    (g := fun (x : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F) k =>
      x (k.elim (fun b => .inl (.inl (.inl (r j b)))) fun k => k.map Sum.inr (j, ·)))
    (fun _ => Unary.aux45 _)
    fun u => indic (encode (fun i => u (.inr (.inr i))) = f j (d fun i => u (.inr (.inl i))) fun b => u (.inl b))
  have k := Struct69.use (g := fun (x : R ⊕ Fin (w + 1) → F) => μ fun i => x (.inl i)) (eq_gt_eq_gt11 hμ (Sum.map Sum.inl id))
    (card_mul_add_eq (G := ι) (v := fun x j => f j (d fun i => x (.inr i)) fun b => x (.inl (.inl (r j b))))
      (p := fun x v => encode (fun i => x (.inl (.inr i))) = ∑ j, v j) (fun _ _ => hf _ _ _) elimEqEqGtEq
      (mul_card_add_one_mul_add_one (fun _ _ => Unary.aux45 _) fun _ => Unary.aux45 _))
  refine aux524 (aux523 k ?_) fun x => indic_eq_indic ?_
  · have h1 : card I < 2 ^ card I := Nat.lt_two_pow_self
    have h2 : w + 1 < 2 ^ (w + 1) := Nat.lt_two_pow_self
    have h0 : 0 < 2 ^ card B := by positivity
    simp only [Fintype.card_sum, Fintype.card_fin, pow_add 2 (card B), pow_add 2 (card I)]
    generalize 2 ^ (w + 1) = t at *
    have hM : M ≤ 2 ^ card B * M := Nat.le_mul_of_pos_left _ h0
    have h5 : 2 ^ card B * (2 ^ card I * t) ≤ 2 ^ card B * M * t := by rw [mul_assoc]; gcongr
    generalize 2 ^ card B * (2 ^ card I * t) = u at *
    generalize 2 ^ card B * M = M' at *
    have h3 : t ≤ M' * t := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : M' ≤ M' * t := Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_assoc (400 * _)]
    generalize M' * t = q at *
    nlinarith [Nat.mul_le_mul_left (card ι) h5, Nat.mul_le_mul_left (card ι) (h2.trans_le h3)]
  · simp only [Sum.elim_inl, Sum.elim_inr, ← hν]
    exact ⟨fun h => h ▸ encode_invFun_eq_prj (hw _ _), eq_invFun⟩

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : Struct51 (Fin z) z}

lemma AlgPowAdd.algPow_mul_add_mul (h : AlgPowAdd Γ c ν) (r : ι → B → R) (p : ι → N → (B → F) → Prop) (hι : Struct50 z c' ι) :
    AlgPowAdd Γ (2 * c + 2 * c' + card B + 410) fun ω => #{j | p j (ν ω) fun b => ω (r j b)} := by
  simp only [card_filter]
  have h0 : 0 < z ^ c' := pow_le_pow11 (c := 0) zero_le
  have k : 2 ^ (Nat.log 2 (z ^ c') + 1) ≤ 2 * z ^ c' := by have := Nat.pow_log_le_self 2 h0.ne'; omega
  have k' : 2 ^ (Nat.log 2 (z ^ c') + 1) ≤ z ^ (2 + c') := k.trans (mul_le_pow_add5 (le_pow26 2) le_rfl)
  have hB : 2 ^ card B ≤ z ^ card B := Nat.pow_le_pow_left hz.out _
  refine (Alg.alg_pow_add_one h r (fun j n t => if p j n t then 1 else 0) (Nat.log 2 (z ^ c')) fun n b => ?_).mono
    (k'.trans (pow_le_pow11 (by omega))) ?_
  · rw [← card_filter]
    exact ((card_le_univ _).trans hι).trans_lt (Nat.lt_pow_succ_log_self one_lt_two _)
  · exact (add_le_add17 le_rfl ((mul_le_pow_add5 (mul_le_pow_add5 (mul_le_pow_add5 (le_pow26 400) (add_le_pow_add3 hι (pow_le_pow11 (c := 0) le_rfl))) (mul_le_pow_add5 hB le_rfl)) k').trans
      pow_le11)).trans (le286 (by omega))

lemma AlgPowAdd.algPow_card_mul_add (r : B → R) : AlgPowAdd Γ (card B * 414 + 412) fun ω b => ω (r b) := AlgPowAdd.piProd fun b => AlgPowAdd.fn70 (r b)

end
end CoreLib.Counting.NSAux
