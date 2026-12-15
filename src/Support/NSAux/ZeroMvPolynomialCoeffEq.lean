module
public import Mathlib

@[expose] public section

namespace NSAux32
variable {σ R : Type*} [CommSemiring R]

theorem zero_mvPolynomial_coeff_eq (m : σ →₀ ℕ) : (0 : MvPolynomial σ R).coeff m = 0 := rfl

theorem coeff_eq_coeff (a : σ →₀ ℕ) {P Q : MvPolynomial σ R} (h : P = Q) : P.coeff a = Q.coeff a := by rw [h]

end NSAux32
