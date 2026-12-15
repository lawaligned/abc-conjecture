module

public import Arithmetic.CoreLib.Counting.ExistsAndEqSomeIff

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
noncomputable section
attribute [local instance] Val.fn283
variable {ι : Type} {l n2 : ℕ}

lemma struct_mul_pow_add (sh : Fin l → ι) (u : BoolCube l → ι) :
    Struct69 (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) fun x p => x (u (p + fun i => x (sh i))) := by
  have mul_mul_add2 := mul_card_add_pow (ι := ι ⊕ BoolCube l) (σ := l + 1) (J := BoolCube l) (K1 := Fin l) (K2 := Unit)
    (by simp [pow_succ]; omega) (fun p i => (Unary.aux45 (Sum.inl (sh i))).map (p i + ·))
    (fun p _ => Unary.aux45 (.inr p)) fun p _ => Unary.aux45 (.inl (u p))
  refine mul_mul_add2.mono (by simp) fun x => indic_eq_indic ?_
  simp only [funext_iff, forall_const]
  rfl

lemma struct_mul_add_one (f3 : Fin n2 → ι) (c : Fin n2 → F) :
    Struct69 (5 * n2 + 1) fun x (_ : Unit) => indic ((fun i => x (f3 i)) = c) := by
  have cmp := Counting.NS181.mul_add_one_eq4 n2 (ι := ι ⊕ Unit) (a := fun x i => x (.inl (f3 i)) - c i) (b := fun _ => 0)
    (fun i => (Unary.aux45 (Sum.inl (f3 i))).map (· - c i)) (fun _ => Unary.const _) (Unary.const 1) (Unary.aux45 (.inr ()))
  refine aux524 cmp fun x => indic_eq_indic ?_
  have zero : encode (0 : Fin n2 → F) = 0 := by simp [encode_eq_sum_mul_prj]
  have gate : encode (fun i => x (.inl (f3 i)) - c i) = encode (0 : Fin n2 → F) ↔ (fun i => x (.inl (f3 i))) = c := by
    simp only [injective_encode_eq_prj.eq_iff, funext_iff, Pi.zero_apply, sub_eq_zero]
  rw [gate, zero]
  simp [funext_iff, eq_indic_iff_eq, Unique.forall_iff]

end
end CoreLib.Counting
