import Arithmetic.E.Struct.Tower

namespace Arithmetic2.E.Struct64

def Primrec₂EqGt : Prop := Primrec₂ fun a b : ℕ => a ^ b

def PrimcodableImpComputable : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧ Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)

end Arithmetic2.E.Struct64
