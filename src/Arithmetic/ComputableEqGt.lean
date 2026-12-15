import Arithmetic.ZeroLeLogarithmicRadical

section

noncomputable section
namespace Arithmetic2
open NSFactPrimeField

section Calculus
variable {α : Type} [Primcodable α] {f g : α → ℕ}
theorem computable_eq_gt_add (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg
theorem computable_eq_gt_mul (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem computable_eq_gt_pow (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computable_eq_gt (c : ℕ) : Computable fun _ : α => c := Computable.const c

end Calculus

end Arithmetic2
