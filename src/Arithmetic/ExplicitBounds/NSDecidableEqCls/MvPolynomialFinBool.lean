import Arithmetic.ExplicitBounds.NSDecidableEqCls.FieldNumberFieldIsGalois
import Arithmetic.ExplicitBounds.NSEq.LogValue

noncomputable section

namespace ExplicitBounds2.NSDecidableEqCls

abbrev Fin3 (B : Type) (s A : ℕ) := B × Fin 3 × (Fin s → Set.Icc (-(A : ℤ)) A)

variable {γ Φ B : Type} {s A : ℕ}

def Fin3.exponents (f : Fin3 B s A) (i : Fin s) : ℤ := (f.2.2 i).1

def Fin3.shift (f : Fin3 B s A) : ℕ := if f.2.1 = 0 then 0 else 1

def Fin3.oneEqZero (l c W : ℕ) (f : Fin3 B s A) : ℕ :=
  if f.2.1 = 0 then (if f.exponents = 0 then 0 else min (l + c + ∑ i, (f.exponents i).natAbs) W)
  else W

abbrev mvPolynomialFinBool (γ Φ B : Type) (s A : ℕ) :=
  NSEq.MvPolynomialPolynomialMvPolynomialImp γ (Fin s ⊕ Fin3 B s A × Bool) (Φ ⊕ Unit ⊕ Fin s)
    (Option (Fin s)) (Fin3 B s A)

end ExplicitBounds2.NSDecidableEqCls

end
